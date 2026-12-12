/-
  lang/Euc5Link — T49 (general α at ℓ = 5, step 6): **integer identities linking the trace form to pair sums**.
    PS            Σ_{i<j} (r_i − r_j)² over five integers
    t5_shift      2T(r_0 − r_4, …, r_3 − r_4) = PS(r)
    ps_scale      5r_i = b + U_i ⇒ 25·PS(r) = PS(U)
    ps_form       PS(U) = 5ΣU_i² − (ΣU_i)²
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.Euc5Form

namespace Euc5Link

open Euc5Form

def PS (r0 r1 r2 r3 r4 : Int) : Int :=
  (r0 - r1) * (r0 - r1) + (r0 - r2) * (r0 - r2) + (r0 - r3) * (r0 - r3) + (r0 - r4) * (r0 - r4) + (r1 - r2) * (r1 - r2) + (r1 - r3) * (r1 - r3) + (r1 - r4) * (r1 - r4) + (r2 - r3) * (r2 - r3) + (r2 - r4) * (r2 - r4) + (r3 - r4) * (r3 - r4)

theorem t5_shift (r0 r1 r2 r3 r4 : Int) :
    2 * T5 (r0 - r4) (r1 - r4) (r2 - r4) (r3 - r4) = PS r0 r1 r2 r3 r4 := by
  unfold T5 PS
  lib_int

theorem ps_scale (b r0 r1 r2 r3 r4 U0 U1 U2 U3 U4 : Int) (h0 : 5 * r0 = b + U0) (h1 : 5 * r1 = b + U1) (h2 : 5 * r2 = b + U2) (h3 : 5 * r3 = b + U3) (h4 : 5 * r4 = b + U4) :
    25 * PS r0 r1 r2 r3 r4 = PS U0 U1 U2 U3 U4 := by
  have e : 25 * PS r0 r1 r2 r3 r4 = ((5 * r0) - (5 * r1)) * ((5 * r0) - (5 * r1)) + ((5 * r0) - (5 * r2)) * ((5 * r0) - (5 * r2)) + ((5 * r0) - (5 * r3)) * ((5 * r0) - (5 * r3)) + ((5 * r0) - (5 * r4)) * ((5 * r0) - (5 * r4)) + ((5 * r1) - (5 * r2)) * ((5 * r1) - (5 * r2)) + ((5 * r1) - (5 * r3)) * ((5 * r1) - (5 * r3)) + ((5 * r1) - (5 * r4)) * ((5 * r1) - (5 * r4)) + ((5 * r2) - (5 * r3)) * ((5 * r2) - (5 * r3)) + ((5 * r2) - (5 * r4)) * ((5 * r2) - (5 * r4)) + ((5 * r3) - (5 * r4)) * ((5 * r3) - (5 * r4)) := by
    unfold PS
    lib_int
  rw [e, h0, h1, h2, h3, h4]
  unfold PS
  lib_int

theorem ps_form (U0 U1 U2 U3 U4 : Int) :
    PS U0 U1 U2 U3 U4 = 5 * (U0 * U0 + U1 * U1 + U2 * U2 + U3 * U3 + U4 * U4) - (U0 + U1 + U2 + U3 + U4) * (U0 + U1 + U2 + U3 + U4) := by
  unfold PS
  lib_int

end Euc5Link

#print axioms Euc5Link.PS
#print axioms Euc5Link.t5_shift
#print axioms Euc5Link.ps_scale
#print axioms Euc5Link.ps_form
