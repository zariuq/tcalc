#!/usr/bin/env python3
"""Check work-frame prefixes, retained tails, receipts and source mutations."""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path
import re
import subprocess


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--cetta", default="cetta")
    parser.add_argument("--p1run", type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    repo = here.parents[2]
    runner = (args.p1run or repo / "native/p1/build/p1run").resolve()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)

    def run(label: str, command: list[str | Path], expected: int = 0) -> str:
        result = subprocess.run(list(map(str, command)), cwd=repo, text=True, capture_output=True)
        output = result.stdout + result.stderr
        (work / (label + ".log")).write_text(output)
        assert result.returncode == expected, (label, result.returncode, output[-2500:])
        return output

    counts = {}
    controls = {}
    images = {}
    for mode in ["seed", "reset"]:
        stem = "procedure_frame_" + mode
        program = work / (stem + "_prog.txt")
        declaration = work / (stem + "_program.ml")
        run(mode + "-author", [args.cetta, "--no-results", here / "procedure_frame.metta", mode,
            program, work / (mode + "-notes"), declaration])
        assert program.read_bytes() == (here / program.name).read_bytes()
        assert declaration.read_bytes() == (here / declaration.name).read_bytes()
        lines = []
        cases = 0
        for nctl, capacity, trial in itertools.product(
                [0, 1, 14, 15, 16, 48, 65, 100, 2**32 - 1, 2**32, 2**64 - 1],
                [200, 201, 208, 512, 1024], range(5)):
            edge = [0, 1, 2**32, 2**63, 2**64 - 1]
            fresh = [edge[(trial + j) % 5] for j in range(7)]
            saved = [edge[(trial + j + 2) % 5] for j in range(7)]
            pid, clause, old_position = edge[trial], edge[(trial + 1) % 5], edge[(trial + 3) % 5]
            second = pid if mode == "seed" else clause
            fill = 0x55 if trial % 2 else 0xAA
            sentinel = int.from_bytes(bytes([fill]) * 8, "little")
            before = [pid ^ 7, clause ^ 11, old_position] + saved + [sentinel] * (capacity // 8 - 10)
            expected = before.copy()
            fired = 15 <= nctl <= 2**32 - 1 and 8 * (10 + nctl) <= capacity
            if fired:
                values = fresh if mode == "seed" else saved
                expected[:3] = [pid if mode == "seed" else before[0], clause, 0]
                expected[3:10] = values
                expected[10:25] = list(range(7)) + [0] + values
            lines += [f"case {mode}_{cases}", f"region 0 {56 if mode == 'seed' else 0}",
                f"region 1 {capacity}", f"fill 1 {fill}", "words 1 0 " + " ".join(map(str, before[:10])),
                f"arg0 {nctl}", f"arg1 {second}", f"reg 1 {clause}",
                f"budget {edge[trial]}", f"used {edge[trial] // 2}",
                f"expect {'FIRED' if fired else 'UNSUPPORTED'} {nctl if fired else 0}"]
            if mode == "seed":
                lines += ["words 0 0 " + " ".join(map(str, fresh))]
                lines += [f"want 0 {8*j} {v}" for j, v in enumerate(fresh)]
            checked = list(range(25)) + sorted({capacity // 8 - 1, 25, 26} - set(range(25)))
            checked = [i for i in checked if i < capacity // 8]
            lines += [f"want 1 {8*j} {expected[j]}" for j in checked]
            lines += ["run"]
            cases += 1
        fixtures = work / (mode + ".p1t")
        fixtures.write_text("\n".join(lines) + "\n")
        image = work / (stem + ".hol")
        output = run(mode + "-native", [runner, "--quiet", "--image", image, stem, program, fixtures])
        assert image.read_bytes() == (here / image.name).read_bytes()
        counts[mode] = {"cases": cases, "result": output.splitlines()[-1]}
        image_hex = re.findall(r'"([0-9a-f]{64,})"', image.read_text())
        assert len(image_hex) == 1
        images[mode] = {"bytes": len(bytes.fromhex(image_hex[0])),
            "sha256": hashlib.sha256(bytes.fromhex(image_hex[0])).hexdigest()}
        source = program.read_text()
        mutations = {
            "capacity_strict": ("TCmp CondUle TyU64 10 9 (OpReg 6)",
                                "TCmp CondUlt TyU64 10 9 (OpReg 6)"),
            "result_not_reset": ("(TInstr (TStore 8 1 4 (&136:int) 6))", "TSkip"),
            "signed_count": ("TCmp CondUle TyU64 10 2 (OpImm (word 4294967295))",
                             "TCmp CondSle TyU64 10 2 (OpImm (word 4294967295))"),
            "saved_argument": ("TLoad TyU64 8 1 6 4 (&24:int)", "TLoad TyU64 8 1 6 4 (&32:int)"),
        }
        if mode == "seed":
            mutations["header_argument"] = ("TStore 8 1 4 (&24:int) 6", "TStore 8 1 4 (&32:int) 6")
        else:
            mutations["saved_argument_clobber"] = ("TStore 8 1 4 (&8:int) 3", "TStore 8 1 4 (&24:int) 3")
        controls[mode] = {}
        for name, (old, new) in mutations.items():
            assert source.count(old) == 1, (mode, name)
            mutant = work / (mode + "-" + name + ".txt")
            mutant.write_text(source.replace(old, new))
            output = run(mode + "-" + name, [runner, "--quiet", mutant, fixtures], 1)
            assert "missed" in output
            controls[mode][name] = output.splitlines()[-1]

    image_bytes = {}
    assembly = []
    for symbol, image_file in [
            ("zero_words_image", repo / "native/leaves/zero_words/zero_words.hol"),
            ("procedure_frame_seed_image", here / "procedure_frame_seed.hol"),
            ("procedure_frame_reset_image", here / "procedure_frame_reset.hol")]:
        encoded = re.findall(r'"([0-9a-f]{64,})"', image_file.read_text())
        assert len(encoded) == 1
        image_bytes[symbol] = bytes.fromhex(encoded[0])
        binary = work / (symbol + ".bin")
        binary.write_bytes(image_bytes[symbol])
        assembly += [".text", ".p2align 4", ".globl " + symbol, symbol + ":",
            '.incbin "' + str(binary) + '"', ".globl " + symbol + "_end", symbol + "_end:"]
    assembly += ['.section .note.GNU-stack,"",@progbits']
    image_assembly = work / "images.S"
    image_assembly.write_text("\n".join(assembly) + "\n")
    executable = work / "frame-plans"
    run("plan-build", ["gcc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-O2",
        "-I", repo / "tisa", "-I", repo / "native/driver", "-I", repo / "native/abi/generated",
        here / "test_frame_plan.c", repo / "native/driver/driver.S", image_assembly, "-o", executable])
    symbols = run("plan-symbols", ["nm", "-S", "-n", executable])
    locations, sizes = {}, {}
    for line in symbols.splitlines():
        match = re.fullmatch(r"([0-9a-fA-F]+)\s+(?:([0-9a-fA-F]+)\s+)?[A-Za-z]\s+(\w+)", line)
        if match:
            locations[match[3]] = int(match[1], 16)
            if match[2]: sizes[match[3]] = int(match[2], 16)
    sections = run("plan-sections", ["objdump", "-h", executable])
    section = re.search(r"(?m)^\s*\d+\s+\.text\s+[0-9a-fA-F]+\s+([0-9a-fA-F]+)\s", sections)
    assert section is not None
    base = int(section[1], 16)
    linked = work / "linked-text.bin"
    run("plan-extract", ["objcopy", "--dump-section", ".text=" + str(linked), executable])
    driver = (repo / "native/driver/driver.ml").read_text().split("let drv_mc =", 1)[1]
    literal = driver.split("[", 1)[1].split("];;", 1)[0]
    image_bytes["tisa_drive"] = bytes(int(x, 16) for x in re.findall(r"\b0x([0-9a-fA-F]{2})\b", literal))
    for symbol, data in image_bytes.items():
        start = locations[symbol] - base
        length = sizes[symbol] if symbol == "tisa_drive" else locations[symbol + "_end"] - locations[symbol]
        assert len(data) == length and linked.read_bytes()[start:start + length] == data, symbol
    constructor = run("plan-native", [executable])

    watched = [here / "procedure_frame.metta", here / "procedure_frame.test.py", here / "test_frame_plan.c",
        repo / "native/abi/NativeInterface.module", repo / "native/abi/generated/native_abi.metta"]
    for mode in ["seed", "reset"]:
        watched += [here / ("procedure_frame_" + mode + suffix) for suffix in ["_prog.txt", "_program.ml", ".hol"]]
    result = {"passed": True, "modes": counts, "source_mutations_caught": controls, "images": images,
        "constructor_native": constructor.strip(), "constructor_runs": 2 * 11 * 5 * 32,
        "linked_bytes": {key: hashlib.sha256(value).hexdigest() for key, value in image_bytes.items()},
        "inputs": {str(p.relative_to(repo)): hashlib.sha256(p.read_bytes()).hexdigest() for p in watched},
        "scope": "prefix semantics and native/reference testing; full construction composes zero_words; HOL qualification is separate"}
    (work / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print("frame prefixes: " + str(sum(r["cases"] for r in counts.values())) +
          " native/reference cases; " + str(sum(map(len, controls.values()))) + " mutations caught; " +
          str(result["constructor_runs"]) + " native constructor runs")


if __name__ == "__main__":
    main()
