/* Full work-frame construction through zero_words and the shared driver. */
#include "native_abi.h"
#include "cet_profile.h"
#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct {
    const uint64_t *plan, *plan_end;
    uint64_t *ctl;
    const uint64_t *bind, *leaves;
    uint64_t budget, used;
    const uint64_t *at;
} Drive;

_Static_assert(sizeof(Drive) == TISA_ABI_DriveWords * TISA_ABI_WordBytes, "descriptor size");
_Static_assert(offsetof(Drive, used) == TISA_ABI_DriveDescriptor_used_OFFSET, "receipt offset");
_Static_assert(offsetof(Drive, at) == TISA_ABI_DriveDescriptor_at_OFFSET, "stopping step offset");

extern uint64_t tisa_drive(Drive *descriptor);
extern const uint8_t zero_words_image[], procedure_frame_seed_image[], procedure_frame_reset_image[];

static uint64_t state = UINT64_C(0x9E3779B97F4A7C15);
static uint64_t next(void) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return state;
}

int main(void) {
    if (!cet_profile()) return 2;
    const uint64_t nctls[] = {0, 1, 14, 15, 16, 48, 65, 100,
        UINT64_C(0xFFFFFFFF), UINT64_C(0x100000000), UINT64_MAX};
    const unsigned capacities[] = {200, 201, 208, 512, 1024};
    const uint64_t edges[] = {0, 1, UINT64_C(1) << 32, UINT64_C(1) << 63, UINT64_MAX};
    const uint64_t guard = UINT64_C(0xA55AC33CF00F9669);
    uint64_t runs = 0, failures = 0;
    for (unsigned reset = 0; reset < 2; ++reset)
    for (unsigned n = 0; n < sizeof(nctls) / sizeof(*nctls); ++n)
    for (unsigned c = 0; c < sizeof(capacities) / sizeof(*capacities); ++c)
    for (unsigned trial = 0; trial < 32; ++trial) {
        uint64_t guarded[130], before[128], expected[128], arguments[7], saved[7], ctl[16], ctl_before[16];
        unsigned cap = capacities[c], words = cap / 8;
        uint64_t nctl = nctls[n], pid = next(), clause = next();
        for (unsigned j = 0; j < 130; ++j) guarded[j] = guard;
        uint64_t *frame = guarded + 1;
        for (unsigned j = 0; j < 128; ++j) frame[j] = next();
        for (unsigned j = 0; j < 7; ++j) {
            arguments[j] = trial < 5 ? edges[(trial + j) % 5] : next();
            saved[j] = frame[TISA_ABI_ProcedureActivation_arg0 + j];
        }
        memcpy(before, frame, sizeof before);
        memcpy(expected, before, sizeof expected);
        for (unsigned j = 0; j < 16; ++j) ctl[j] = next();
        ctl[0] = 0; ctl[8] = nctl; ctl[9] = reset ? clause : pid; ctl[10] = clause;
        memcpy(ctl_before, ctl, sizeof ctl);
        uint64_t plan[36] = {0};
        uint64_t *zero_step = plan, *prefix_step = plan + 18;
        for (unsigned j = 1; j <= 9; ++j) { zero_step[j] = 6; prefix_step[j] = 6; }
        zero_step[1] = 4; zero_step[17] = 7;
        prefix_step[0] = reset ? 2 : 1; prefix_step[1] = 0; prefix_step[2] = 2;
        prefix_step[10] = 8; prefix_step[11] = 9; prefix_step[12] = 10; prefix_step[17] = 7;
        uint64_t bindings[] = {(uint64_t)(uintptr_t)arguments, 56,
            (uint64_t)(uintptr_t)frame, cap,
            (uint64_t)(uintptr_t)(frame + 10), cap - 80, 0, 0};
        uint64_t leaves[] = {(uint64_t)(uintptr_t)zero_words_image,
            (uint64_t)(uintptr_t)procedure_frame_seed_image,
            (uint64_t)(uintptr_t)procedure_frame_reset_image};
        uint64_t budget = trial < 5 ? edges[trial] : next();
        uint64_t used = trial % 2 ? budget : budget / 2;
        Drive d = {plan, plan + 36, ctl, bindings, leaves, budget, used, 0};
        int zero_ok = (cap - 80) % 8 == 0;
        int prefix_ok = nctl >= 15 && nctl <= UINT64_C(0xFFFFFFFF) && 8 * (10 + nctl) <= cap;
        if (zero_ok) for (unsigned j = 10; j < words; ++j) expected[j] = 0;
        if (zero_ok && prefix_ok) {
            if (!reset) {
                expected[0] = pid;
                memcpy(expected + 3, arguments, sizeof arguments);
            }
            expected[1] = clause; expected[2] = 0;
            for (unsigned j = 0; j < 7; ++j) expected[10 + j] = j;
            expected[17] = 0;
            memcpy(expected + 18, reset ? saved : arguments, sizeof arguments);
        }
        uint64_t outcome = zero_ok && prefix_ok ? 1 : 2;
        uint64_t payload = !zero_ok ? (cap - 80) / 8 : prefix_ok ? nctl : 0;
        uint64_t result = tisa_drive(&d);
        int ok = result == outcome && d.used == used && ctl[7] == payload;
        ok = ok && d.at == plan + (!zero_ok ? 0 : prefix_ok ? 36 : 18);
        ok = ok && !memcmp(frame, expected, sizeof expected) && guarded[0] == guard && guarded[129] == guard;
        for (unsigned j = 0; j < 16; ++j) if (j != 7) ok = ok && ctl[j] == ctl_before[j];
        if (!ok && ++failures <= 4)
            fprintf(stderr, "frame plan reset %u nctl %" PRIu64 " cap %u trial %u failed\n",
                    reset, nctl, cap, trial);
        ++runs;
    }
    printf("frame plans: %" PRIu64 " native runs, %" PRIu64 " failures\n", runs, failures);
    return failures ? 1 : 0;
}
