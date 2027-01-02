#include <lean/lean.h>

// Transient checker for the pinned Lean 4.29 SDK. The input is an Array of
// Std.Tactic.BVDecide.LRAT.IntAction after Lean parses and trims the proof.
// Use the SDK String API throughout. The input arrays and terms are borrowed.
// Return none for general RAT steps and arbitrary precision integers so
// Lean can serialize them with its general-purpose formatter instead.

static inline lean_object *number(lean_object *s, uint64_t x) {
    char d[20];
    unsigned k = 0;
    do { d[k++] = '0' + x % 10; x /= 10; } while (x);
    do { s = lean_string_push(s, d[--k]); } while (k);
    return lean_string_push(s, ' ');
}

lean_obj_res fc_lrat(b_lean_obj_arg actions) {
    lean_object *s = lean_mk_string("");
    for (size_t i = 0; i < lean_array_size(actions); ++i) {
        b_lean_obj_arg a = lean_array_get_core(actions, i), hints;
        switch (lean_obj_tag(a)) {
        case 0: // addEmpty (id : Nat) (rupHints : Array Nat)
        case 1: { // addRup (id : Nat) (clause : Array Int) (rupHints : Array Nat)
            b_lean_obj_arg id = lean_ctor_get(a, 0);
            if (!lean_is_scalar(id)) goto fallback;
            s = number(s, lean_unbox(id));
            if (lean_obj_tag(a) == 1) {
                b_lean_obj_arg clause = lean_ctor_get(a, 1);
                for (size_t j = 0; j < lean_array_size(clause); ++j) {
                    b_lean_obj_arg lit = lean_array_get_core(clause, j);
                    if (!lean_is_scalar(lit)) goto fallback;
                    int64_t v = lean_scalar_to_int64(lit);
                    if (v < 0) s = lean_string_push(s, '-');
                    s = number(s, v < 0 ? -(uint64_t)v : (uint64_t)v);
                }
            }
            s = number(s, 0);
            hints = lean_ctor_get(a, lean_obj_tag(a) + 1);
            break;
        }
        case 3: // del (ids : Array Nat)
            s = number(s, 1);
            s = lean_string_push(lean_string_push(s, 'd'), ' ');
            hints = lean_ctor_get(a, 0);
            break;
        default:
            goto fallback;
        }
        for (size_t j = 0; j < lean_array_size(hints); ++j) {
            b_lean_obj_arg item = lean_array_get_core(hints, j);
            if (!lean_is_scalar(item)) goto fallback;
            s = number(s, lean_unbox(item));
        }
        s = lean_string_push(lean_string_push(s, '0'), '\n');
    }
    lean_object *res = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(res, 0, s);
    return res;
fallback:
    lean_dec(s);
    return lean_box(0);
}
