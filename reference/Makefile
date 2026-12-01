# Transform Calculus reference suite for Lean, OCaml, C11, and x86-64.
# BUILD is where objects and binaries go; CETTA is a CeTTa binary with lib_transform.

BUILD ?= build
CC ?= cc
OCAMLOPT ?= ocamlopt
CFLAGS ?= -std=c11 -Wall -Wextra -Werror -O2
TESTFLAGS = $(CFLAGS) -D_GNU_SOURCE
SANFLAGS = -std=c11 -D_GNU_SOURCE -Wall -Wextra -Werror -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer
CETTA ?= cetta
SEEDS ?= 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29
MICROMATH_REF ?= ../ref

UNAME_M := $(shell uname -m)
ifeq ($(UNAME_M),x86_64)
X86_SRC = x86/tcalc_x86_core.S x86/tcalc_x86_ext.S x86/tcalc_x86_ho.S x86/tcalc_x86_queries.S x86/tcalc_x86_eq.S
X86_OBJ = $(BUILD)/tcalc_x86_core.o $(BUILD)/tcalc_x86_ext.o $(BUILD)/tcalc_x86_ho.o $(BUILD)/tcalc_x86_queries.o $(BUILD)/tcalc_x86_eq.o
else
X86_SRC =
X86_OBJ =
endif

CORE_HDR = tcalc_ref.h tcalc_ref_internal.h x86/tcalc_x86_abi.h x86/tcalc_x86_ext_abi.h x86/tcalc_x86_ho_abi.h x86/tcalc_x86_queries_abi.h x86/tcalc_x86_eq_abi.h
CORE_OBJ = $(BUILD)/tcalc_ref.o $(X86_OBJ)

all: $(BUILD)/test_ref $(BUILD)/diff_transform $(BUILD)/bench $(BUILD)/tcalc_showcase

$(BUILD):
	mkdir -p $(BUILD)

$(BUILD)/tcalc_x86_core.o: x86/tcalc_x86_core.S | $(BUILD)
	$(CC) -c x86/tcalc_x86_core.S -o $@

$(BUILD)/tcalc_x86_ext.o: x86/tcalc_x86_ext.S | $(BUILD)
	$(CC) -c x86/tcalc_x86_ext.S -o $@

$(BUILD)/tcalc_x86_ho.o: x86/tcalc_x86_ho.S | $(BUILD)
	$(CC) -c x86/tcalc_x86_ho.S -o $@

$(BUILD)/tcalc_x86_queries.o: x86/tcalc_x86_queries.S | $(BUILD)
	$(CC) -c x86/tcalc_x86_queries.S -o $@

$(BUILD)/tcalc_x86_eq.o: x86/tcalc_x86_eq.S | $(BUILD)
	$(CC) -c x86/tcalc_x86_eq.S -o $@

$(BUILD)/tcalc_ref.o: tcalc_ref.c $(CORE_HDR) | $(BUILD)
	$(CC) $(CFLAGS) -c tcalc_ref.c -o $@

$(BUILD)/tcalc_engine.o: tcalc_engine.c tcalc_engine.h tcalc_ref.h tcalc_ref_internal.h | $(BUILD)
	$(CC) $(CFLAGS) -c tcalc_engine.c -o $@

$(BUILD)/tcalc_showcase: tcalc_showcase.c $(BUILD)/tcalc_engine.o $(CORE_OBJ) tcalc_engine.h tcalc_ref.h
	$(CC) $(TESTFLAGS) tcalc_showcase.c $(BUILD)/tcalc_engine.o $(CORE_OBJ) -o $@

$(BUILD)/%: %.c $(CORE_OBJ) tcalc_ref.h
	$(CC) $(TESTFLAGS) $< $(CORE_OBJ) -o $@

$(BUILD)/tcalc_spec.cmx: ocaml/tcalc_spec.ml | $(BUILD)
	$(OCAMLOPT) -w +a-4-41-42-70 -warn-error +a -c -o $@ $<

$(BUILD)/tcalc_spec: $(BUILD)/tcalc_spec.cmx
	$(OCAMLOPT) -o $@ $<

$(BUILD)/test_ref_san: tcalc_ref.c $(CORE_HDR) $(X86_SRC) test_ref.c | $(BUILD)
	$(CC) $(SANFLAGS) tcalc_ref.c $(X86_SRC) test_ref.c -o $@

$(BUILD)/tcalc_showcase_san: tcalc_ref.c tcalc_engine.c tcalc_showcase.c $(CORE_HDR) tcalc_engine.h $(X86_SRC) | $(BUILD)
	$(CC) $(SANFLAGS) tcalc_ref.c tcalc_engine.c tcalc_showcase.c $(X86_SRC) -o $@

$(BUILD)/diff_transform_san: tcalc_ref.c $(CORE_HDR) $(X86_SRC) diff_transform.c | $(BUILD)
	$(CC) $(SANFLAGS) tcalc_ref.c $(X86_SRC) diff_transform.c -o $@

test: $(BUILD)/test_ref
	TCALC_REF_BACKEND=c $(BUILD)/test_ref
	TCALC_REF_BACKEND=x86 $(BUILD)/test_ref
	TCALC_REF_BACKEND=checked $(BUILD)/test_ref
	TCALC_REF_BACKEND=vericore $(BUILD)/test_ref

ocaml: $(BUILD)/tcalc_spec
	$(BUILD)/tcalc_spec --verbose

showcase: $(BUILD)/tcalc_showcase
	$(BUILD)/tcalc_showcase --verbose

lean-spec:
	cd lean && lake build

diff3: $(BUILD)/tcalc_spec $(BUILD)/tcalc_showcase lean-spec
	python3 diff_3way.py --build-dir "$(abspath $(BUILD))"

bench-x86: $(BUILD)/tcalc_showcase
	$(BUILD)/tcalc_showcase --bench

sanitize: $(BUILD)/test_ref_san $(BUILD)/tcalc_showcase_san $(BUILD)/diff_transform_san
	TCALC_REF_BACKEND=checked $(BUILD)/test_ref_san
	$(BUILD)/tcalc_showcase_san
	$(BUILD)/diff_transform_san $(CETTA) 7 200 0 $(BUILD)

sanitize-ref: $(BUILD)/test_ref_san $(BUILD)/tcalc_showcase_san
	TCALC_REF_BACKEND=checked $(BUILD)/test_ref_san
	$(BUILD)/tcalc_showcase_san

HOL_PROOFS = \
	tcalc_x86_common.ml \
	tcalc_x86_core_link.ml \
	tcalc_x86_open_check.ml \
	tcalc_x86_u64map_find.ml \
	tcalc_x86_deref.ml \
	tcalc_x86_undo.ml \
	tcalc_x86_dag.ml \
	tcalc_x86_pairs_add.ml \
	tcalc_x86_head_bucket.ml \
	tcalc_x86_eval_arith.ml \
	tcalc_x86_resolve_fast.ml \
	tcalc_x86_acyclic.ml \
	tcalc_x86_same.ml \
	tcalc_x86_separated.ml \
	tcalc_x86_unify.ml \
	tcalc_x86_possible.ml \
	tcalc_x86_guard_count.ml \
	tcalc_x86_decide_guards.ml \
	tcalc_x86_decide_step.ml

HOL_EXT_PROOFS = \
	tcalc_x86_common.ml \
	tcalc_x86_ext_link.ml \
	tcalc_x86_ext_pairs_add.ml \
	tcalc_x86_ext_watch_push.ml \
	tcalc_x86_ext_find_residual.ml \
	tcalc_x86_ext_separated.ml \
	tcalc_x86_ext_guard_scan.ml \
	tcalc_x86_ext_decide_guards.ml \
	tcalc_x86_ext_decide_step.ml

HOL_QUERIES_PROOFS = \
	tcalc_x86_common.ml \
	tcalc_x86_queries_link.ml \
	tcalc_x86_queries_score.ml \
	tcalc_x86_queries_classify.ml \
	tcalc_x86_queries_query_eval.ml \
	tcalc_x86_queries_best_eval.ml \
	tcalc_x86_queries_agg_eval.ml

HOL_EQ_PROOFS = \
	tcalc_x86_common.ml \
	tcalc_x86_eq_link.ml \
	tcalc_x86_eq_helpers.ml \
	tcalc_x86_eq_arith_acyclic.ml \
	tcalc_x86_eq_cc.ml \
	tcalc_x86_eq_same_sep.ml \
	tcalc_x86_eq_unify_poss.ml \
	tcalc_x86_eq_guards.ml \
	tcalc_x86_eq_decide_step.ml

HOL_HO_PROOFS = \
	tcalc_x86_common.ml \
	tcalc_x86_ho_link.ml \
	tcalc_x86_ho_intern.ml \
	tcalc_x86_ho_bvar.ml \
	tcalc_x86_ho_deref_same.ml \
	tcalc_x86_ho_miller.ml \
	tcalc_x86_ho_unify.ml \
	tcalc_x86_ho_guards_decide.ml

HOL_RUN = TCALC_HOL_OBJECT="$(abspath $<)" TCALC_HOL_OUT="$(abspath $(BUILD))/proofs" ./x86/proofs/run_proof.sh

hol-proofs: $(BUILD)/tcalc_x86_core.o
	TCALC_HOL_COMPLETE=1 $(HOL_RUN) $(HOL_PROOFS)

hol-proofs-ext: $(BUILD)/tcalc_x86_ext.o
	TCALC_HOL_COMPLETE=1 TCALC_HOL_CONTRACT=ext_suite_contract.ml $(HOL_RUN) $(HOL_EXT_PROOFS)

hol-proofs-queries: $(BUILD)/tcalc_x86_queries.o
	TCALC_HOL_COMPLETE=1 TCALC_HOL_CONTRACT=queries_suite_contract.ml $(HOL_RUN) $(HOL_QUERIES_PROOFS)

hol-proofs-eq: $(BUILD)/tcalc_x86_eq.o
	TCALC_HOL_COMPLETE=1 TCALC_HOL_CONTRACT=eq_suite_contract.ml $(HOL_RUN) $(HOL_EQ_PROOFS)

hol-proofs-ho: $(BUILD)/tcalc_x86_ho.o
	TCALC_HOL_COMPLETE=1 TCALC_HOL_CONTRACT=ho_suite_contract.ml $(HOL_RUN) $(HOL_HO_PROOFS)

# Replay the dependency prefix for a local proof edit.
hol-prefix: $(BUILD)/tcalc_x86_core.o
	@set --; \
	for proof in $(HOL_PROOFS); do \
	  set -- "$$@" "$$proof"; \
	  if [ "$$proof" = "$(THROUGH)" ]; then \
	    TCALC_HOL_COMPLETE=0 $(HOL_RUN) "$$@"; exit $$?; \
	  fi; \
	done; \
	echo "Pass THROUGH=<proof file from HOL_PROOFS> to hol-prefix" >&2; exit 2

verify-all: test ocaml lean-spec showcase diff3 sanitize-ref bench-x86

verify-release: verify-all hol-proofs

diff: $(BUILD)/diff_transform
	for s in $(SEEDS); do $(BUILD)/diff_transform $(CETTA) $$s 500 0 $(BUILD) || exit 1; done
	! $(BUILD)/diff_transform $(CETTA) 1 500 1 $(BUILD) > /dev/null 2>&1
	! $(BUILD)/diff_transform $(CETTA) 1 500 2 $(BUILD) > /dev/null 2>&1

bench: $(BUILD)/bench
	for n in 200 1000 3000; do $(BUILD)/bench sieve $$n || exit 1; done
	for n in 10000 1000000; do $(BUILD)/bench store $$n 1000000 known || exit 1; done

# Micromath against its own reference kernel (MICROMATH_REF holds kernel.c and kernel.h).
$(BUILD)/micromath_kernel.o: $(MICROMATH_REF)/kernel.c | $(BUILD)
	$(CC) -std=gnu11 -O2 -w -I$(MICROMATH_REF) -c $< -o $@

$(BUILD)/micromath: micromath.c $(CORE_OBJ) $(BUILD)/micromath_kernel.o tcalc_ref.h
	$(CC) $(TESTFLAGS) -I$(MICROMATH_REF) micromath.c $(CORE_OBJ) $(BUILD)/micromath_kernel.o -o $@

micromath: $(BUILD)/micromath
	for s in 11 12 13 14 15 16 17 18 19 20; do $(BUILD)/micromath $$s 1000000 || exit 1; done
	! $(BUILD)/micromath 1 200000 1 > /dev/null 2>&1
	! $(BUILD)/micromath 1 200000 2 > /dev/null 2>&1

clean:
	rm -f $(BUILD)/tcalc_ref.o $(BUILD)/tcalc_x86_core.o $(BUILD)/tcalc_x86_ext.o $(BUILD)/tcalc_engine.o \
	      $(BUILD)/test_ref $(BUILD)/diff_transform $(BUILD)/bench $(BUILD)/tcalc_showcase \
	      $(BUILD)/tcalc_spec $(BUILD)/tcalc_spec.cmi $(BUILD)/tcalc_spec.cmx $(BUILD)/tcalc_spec.o \
	      $(BUILD)/test_ref_san $(BUILD)/tcalc_showcase_san $(BUILD)/diff_transform_san \
	      $(BUILD)/diff_transform_*.metta $(BUILD)/micromath $(BUILD)/micromath_kernel.o

.PHONY: all test ocaml lean-spec showcase diff3 bench-x86 sanitize sanitize-ref hol-proofs hol-proofs-ext hol-proofs-queries hol-proofs-eq hol-proofs-ho hol-prefix verify-all verify-release diff bench micromath clean
