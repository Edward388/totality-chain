/-
  lib/ConicZ.lean — T46 shared library, cycle 325 (G9-3): exact number of points on a conic.

  Finite field data, q − 1 = n + 1 = 2h, integer χ:
    quad_chi_sum   c ≠ 0 ⇒ Σ_x χ(x² + c) = −1
    conic_Z        c ≠ 0 ⇒ #{(x, y) : y² = c − x²} = q − χ(−1)
  (Σ_x χ(x² + c) = Σ_t (1 + χ(t)) χ(t + c) = Σ χ + Σ χ(t)χ(t+c) = 0 − 1; QuadCharFF, JacobiFF, CubeShift.sum_add_c.)
  Lean 4 core only, no axioms.
-/
import lib.JacobiFF
import lib.CubeShift

namespace LibConicZ
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

theorem sadd (l : List R) (f g : R → Int) : sum (toSemi LibInt.intR) (fun x => Int.add (f x) (g x)) l
    = Int.add (sum (toSemi LibInt.intR) f l) (sum (toSemi LibInt.intR) g l) := sum_add (toSemi LibInt.intR) f g l

include hK h10 hd hall hlen hfer hq hn in
/-- **Σ_x χ(x² + c) = −1** (c ≠ 0). -/
theorem quad_chi_sum (c : R) (hc : c ≠ K.zero) :
    sum (toSemi LibInt.intR) (fun x => chi K h (K.add (K.mul x x) c)) els = -1 := by
  -- collect x² into t
  have step1 : ∀ x, chi K h (K.add (K.mul x x) c)
      = sum (toSemi LibInt.intR) (fun t => Int.mul (indI (decide (K.mul x x = t))) (chi K h (K.add t c))) els := by
    intro x
    have := pickK (toSemi LibInt.intR) els (K.mul x x) (LibCharOrth.onehot_of_dist LibInt.intR _ els hd (hall _))
      (fun t => chi K h (K.add t c))
    rw [← this]
    apply sum_ext (toSemi LibInt.intR); intro t
    show _ = Int.mul (indI (decide (K.mul x x = t))) _
    by_cases e : t = K.mul x x
    · rw [decide_eq_true e, decide_eq_true e.symm]; rfl
    · rw [decide_eq_false e, decide_eq_false (fun e' => e e'.symm)]; rfl
  rw [sum_ext (toSemi LibInt.intR) _ _ step1, sum_swap (toSemi LibInt.intR)]
  have step2 : ∀ t, sum (toSemi LibInt.intR) (fun x => Int.mul (indI (decide (K.mul x x = t))) (chi K h (K.add t c))) els
      = Int.add (chi K h (K.add t c)) (Int.mul (chi K h t) (chi K h (K.add t c))) := by
    intro t
    rw [show sum (toSemi LibInt.intR) (fun x => Int.mul (indI (decide (K.mul x x = t))) (chi K h (K.add t c))) els
      = Int.mul (sum (toSemi LibInt.intR) (fun x => indI (decide (K.mul x x = t))) els) (chi K h (K.add t c))
      from (sum_mul (toSemi LibInt.intR) _ _ _).symm]
    rw [sum_indI]
    have := sqrt_count_Z K hK h10 els hd hall n hlen hfer hq h hn t
    unfold cntSq at this
    rw [this]
    generalize chi K h t = a; generalize chi K h (K.add t c) = b
    show (1 + a) * b = b + a * b; lib_int
  rw [sum_ext (toSemi LibInt.intR) _ _ step2, sadd]
  rw [LibCubeShift.sum_add_c LibInt.intR |> fun _ => (show sum (toSemi LibInt.intR) (fun t => chi K h (K.add t c)) els = 0 from by
      have e := reindex_bij (toSemi LibInt.intR) els (fun z => LibCharOrth.onehot_of_dist LibInt.intR z els hd (hall z))
        (fun t => K.add t c) (fun t => K.add t (K.neg c)) (fun x => by lib_ring) (fun x => by lib_ring) (fun u => chi K h u)
      rw [e]; exact chi_sum K hK h10 els hd hall n hlen hfer h hn)]
  show Int.add 0 (sum (toSemi LibInt.intR) (fun t => chi K h t * chi K h (K.add t c)) els) = -1
  rw [LibJacobiFF.jac_sum K hK h10 els hd hall n hlen hfer h hn c hc]
  rfl

include hK h10 hd hall hlen hfer hq hn in
/-- **#{(x, y) : y² = c − x²} = q − χ(−1)** (c ≠ 0). -/
theorem conic_Z (c : R) (hc : c ≠ K.zero) :
    Int.ofNat (sum natS (fun x => cntSq K els (sub K c (K.mul x x))) els)
      = Int.add (Int.ofNat (n + 2)) (Int.neg (chi K h (K.neg K.one))) := by
  rw [point_count_Z K hK h10 els hd hall n hlen hfer hq h hn (fun x => sub K c (K.mul x x))]
  have hc' : K.neg c ≠ K.zero := by
    intro e
    apply hc
    have t : c = K.neg (K.neg c) := by lib_ring
    rw [t, e]; lib_ring
  have hs : sum (toSemi LibInt.intR) (fun x => chi K h (sub K c (K.mul x x))) els = Int.neg (chi K h (K.neg K.one)) := by
    rw [sum_ext (toSemi LibInt.intR) _ (fun x => chi K h (K.neg K.one) * chi K h (K.add (K.mul x x) (K.neg c))) (fun x => by
      rw [← chi_mul K hK h10 els hd hall n hlen hfer h hn,
        show K.mul (K.neg K.one) (K.add (K.mul x x) (K.neg c)) = sub K c (K.mul x x) by unfold sub; lib_ring])]
    rw [show sum (toSemi LibInt.intR) (fun x => chi K h (K.neg K.one) * chi K h (K.add (K.mul x x) (K.neg c))) els
      = chi K h (K.neg K.one) * sum (toSemi LibInt.intR) (fun x => chi K h (K.add (K.mul x x) (K.neg c))) els
      from (mul_sum (toSemi LibInt.intR) _ _ _).symm]
    rw [quad_chi_sum K hK h10 els hd hall n hlen hfer hq h hn (K.neg c) hc']
    generalize chi K h (K.neg K.one) = a
    show a * -1 = -a; lib_int
  rw [hs]

end LibConicZ

#print axioms LibConicZ.quad_chi_sum
#print axioms LibConicZ.conic_Z

#print axioms LibConicZ.sadd
