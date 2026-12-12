/-
  lib/CubeSum.lean — T46 shared library, cycle 361 (G40): if 3 ∤ q − 1 then x³ + y³ = 1 has q solutions.

    line_count    Σ_u Σ_v [u + v = 1] = q
    cube_sum      3k = 1 + m(q − 1) ⇒ Σ_x Σ_y [x³ + y³ = 1] = q        (integer)
  (SuperSing.pow_bij applied twice, inner and outer.)
  Lean 4 core only, no axioms.
-/
import lib.GaussFrobFF

namespace LibCubeSum
open DetChain LibRing LibSum LibSemi LibPoly LibLegSum

variable {R : Type} [DecidableEq R] (K : CRing R) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els)

include hd hall in
theorem line_inner (u : R) :
    sum (toSemi LibInt.intR) (fun v => indK (toSemi LibInt.intR) (decide (K.add u v = K.one))) els = 1 := by
  have e : ∀ v, indK (toSemi LibInt.intR) (decide (K.add u v = K.one)) = indK (toSemi LibInt.intR) (decide (v = K.add K.one (K.neg u))) := by
    intro v
    by_cases h : v = K.add K.one (K.neg u)
    · rw [decide_eq_true h, decide_eq_true (show K.add u v = K.one by rw [h]; lib_ring)]
    · rw [decide_eq_false h, decide_eq_false (fun e => h (by rw [← e]; lib_ring))]
  rw [sum_ext (toSemi LibInt.intR) _ _ e]
  exact LibCharOrth.onehot_of_dist LibInt.intR _ els hd (hall _)

variable (n : Nat) (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (h10 : K.one ≠ K.zero)

include hd hall hlen hfer h10 in
/-- **#{(x, y) : x³ + y³ = 1} = q** (3k = 1 + m(q − 1)). -/
theorem cube_sum (k m : Nat) (hk : 3 * k = 1 + m * (n + 1)) :
    sum (toSemi LibInt.intR) (fun x => sum (toSemi LibInt.intR)
      (fun y => indK (toSemi LibInt.intR) (decide (K.add (pw K x 3) (pw K y 3) = K.one))) els) els = Int.ofNat (n + 2) := by
  rw [sum_ext (toSemi LibInt.intR) _ (fun x => sum (toSemi LibInt.intR)
      (fun v => indK (toSemi LibInt.intR) (decide (K.add (pw K x 3) v = K.one))) els) (fun x =>
    LibSuperSing.pow_bij K h10 els hd hall n hfer LibInt.intR 3 k m hk (fun v => indK (toSemi LibInt.intR) (decide (K.add (pw K x 3) v = K.one))))]
  rw [LibSuperSing.pow_bij K h10 els hd hall n hfer LibInt.intR 3 k m hk (fun u => sum (toSemi LibInt.intR)
      (fun v => indK (toSemi LibInt.intR) (decide (K.add u v = K.one))) els)]
  rw [sum_ext (toSemi LibInt.intR) _ (fun _ => (1 : Int)) (line_inner K els hd hall), LibQuadPolyChi.sum_one_int, hlen]

end LibCubeSum

#print axioms LibCubeSum.line_inner
#print axioms LibCubeSum.cube_sum
