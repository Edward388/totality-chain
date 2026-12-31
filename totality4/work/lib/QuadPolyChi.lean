/-
  lib/QuadPolyChi.lean — T46 shared library, cycle 336 (G13): character sums of quadratic polynomials.

  Finite-field data, q − 1 = n + 1 = 2h, integer χ:
    complete_sq      (2a)u = 1 ⇒ ax² + bx + c = a((x + bu)² + (2cu − b²u²))
    sum_chi_sq       Σ_x χ(x²) = q − 1
    quad_poly_ne     f(x) = a((x+s)² + e), e ≠ 0 ⇒ Σ_x χ(f x) = −χ(a)
    quad_poly_zero   f(x) = a((x+s)² + 0)      ⇒ Σ_x χ(f x) = (q − 1)χ(a)
  (Discriminant b² − 4ac = −4a²e: e = 0 ⇔ discriminant 0.)
  Lean 4 core only, no axioms.
-/
import lib.ConicZ

namespace LibQuadPolyChi
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

variable {R : Type} [DecidableEq R] (K : CRing R)

omit [DecidableEq R] in
theorem complete_sq (a b c u : R) (hu : K.mul (K.add a a) u = K.one) (x : R) :
    K.add (K.add (K.mul a (K.mul x x)) (K.mul b x)) c
      = K.mul a (K.add (K.mul (K.add x (K.mul b u)) (K.add x (K.mul b u)))
          (K.add (K.mul (K.add c c) u) (K.neg (K.mul (K.mul b u) (K.mul b u))))) := by
  have e : K.mul a (K.add (K.mul (K.add x (K.mul b u)) (K.add x (K.mul b u)))
          (K.add (K.mul (K.add c c) u) (K.neg (K.mul (K.mul b u) (K.mul b u)))))
      = K.add (K.add (K.mul a (K.mul x x)) (K.mul (K.mul (K.add a a) u) (K.mul b x))) (K.mul (K.mul (K.add a a) u) c) := by lib_ring
  rw [e, hu]; lib_ring

theorem sum_one_int {A : Type} : ∀ (l : List A), sum (toSemi LibInt.intR) (fun _ => (1 : Int)) l = Int.ofNat l.length
  | [] => rfl
  | _ :: l => by
    show Int.add 1 (sum (toSemi LibInt.intR) (fun _ => (1 : Int)) l) = Int.ofNat (l.length + 1)
    rw [sum_one_int l]; show 1 + Int.ofNat l.length = Int.ofNat l.length + 1; lib_int

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK hd hall hlen hfer hn in
/-- **Σ_x χ(x²) = q − 1.** -/
theorem sum_chi_sq : sum (toSemi LibInt.intR) (fun x => chi K h (K.mul x x)) els = Int.ofNat (n + 1) := by
  have pt : ∀ x, chi K h (K.mul x x) = Int.add 1 (Int.neg (indK (toSemi LibInt.intR) (decide (x = K.zero)))) := by
    intro x
    by_cases hx : x = K.zero
    · rw [hx, decide_eq_true rfl, show K.mul K.zero K.zero = K.zero by lib_ring]
      unfold chi; rw [decide_eq_true rfl]; rfl
    · rw [decide_eq_false hx, chi_sq K n hfer h hn x hx hK]; rfl
  rw [sum_ext (toSemi LibInt.intR) _ _ pt, LibConicZ.sadd, sum_one_int, hlen]
  have hneg : sum (toSemi LibInt.intR) (fun x => Int.neg (indK (toSemi LibInt.intR) (decide (x = K.zero)))) els
      = Int.neg (sum (toSemi LibInt.intR) (fun x => indK (toSemi LibInt.intR) (decide (x = K.zero))) els) := by
    have := (sum_mul (toSemi LibInt.intR) (-1 : Int) (fun x => indK (toSemi LibInt.intR) (decide (x = K.zero))) els)
    rw [show Int.neg (sum (toSemi LibInt.intR) (fun x => indK (toSemi LibInt.intR) (decide (x = K.zero))) els)
      = Int.mul (sum (toSemi LibInt.intR) (fun x => indK (toSemi LibInt.intR) (decide (x = K.zero))) els) (-1) by
        generalize sum (toSemi LibInt.intR) (fun x => indK (toSemi LibInt.intR) (decide (x = K.zero))) els = z
        show -z = z * -1; lib_int]
    refine Eq.trans ?_ this.symm
    apply sum_ext (toSemi LibInt.intR); intro x
    generalize indK (toSemi LibInt.intR) (decide (x = K.zero)) = z
    show -z = z * -1; lib_int
  rw [hneg, LibCharOrth.onehot_of_dist LibInt.intR K.zero els hd (hall _)]
  show Int.ofNat (n + 2) + -1 = Int.ofNat (n + 1); lib_int

include hK h10 hd hall hlen hfer hn in
theorem pull (a : R) (s e : R) (f : R → R) (hf : ∀ x, f x = K.mul a (K.add (K.mul (K.add x s) (K.add x s)) e)) :
    sum (toSemi LibInt.intR) (fun x => chi K h (f x)) els
      = Int.mul (chi K h a) (sum (toSemi LibInt.intR) (fun y => chi K h (K.add (K.mul y y) e)) els) := by
  have e1 : ∀ x, chi K h (f x) = Int.mul (chi K h a) (chi K h (K.add (K.mul (K.add x s) (K.add x s)) e)) := by
    intro x; rw [hf x, chi_mul K hK h10 els hd hall n hlen hfer h hn]; rfl
  rw [sum_ext (toSemi LibInt.intR) _ _ e1]
  refine Eq.trans (mul_sum (toSemi LibInt.intR) (chi K h a) _ els).symm ?_
  apply congrArg (Int.mul (chi K h a))
  have e2 := reindex_bij (toSemi LibInt.intR) els (fun z => LibCharOrth.onehot_of_dist LibInt.intR z els hd (hall z))
    (fun t => K.add t s) (fun t => K.add t (K.neg s)) (fun x => by lib_ring) (fun x => by lib_ring)
    (fun y => chi K h (K.add (K.mul y y) e))
  rw [e2]

include hK h10 hd hall hlen hfer hq hn in
/-- **e ≠ 0 (discriminant ≠ 0) ⇒ Σ_x χ(f x) = −χ(a).** -/
theorem quad_poly_ne (a s e : R) (he : e ≠ K.zero) (f : R → R)
    (hf : ∀ x, f x = K.mul a (K.add (K.mul (K.add x s) (K.add x s)) e)) :
    sum (toSemi LibInt.intR) (fun x => chi K h (f x)) els = Int.neg (chi K h a) := by
  rw [pull K hK h10 els hd hall n hlen hfer h hn a s e f hf, LibConicZ.quad_chi_sum K hK h10 els hd hall n hlen hfer hq h hn e he]
  generalize chi K h a = z; show z * -1 = -z; lib_int

include hK h10 hd hall hlen hfer hn in
/-- **e = 0 (discriminant 0) ⇒ Σ_x χ(f x) = (q − 1)χ(a).** -/
theorem quad_poly_zero (a s : R) (f : R → R)
    (hf : ∀ x, f x = K.mul a (K.add (K.mul (K.add x s) (K.add x s)) K.zero)) :
    sum (toSemi LibInt.intR) (fun x => chi K h (f x)) els = Int.mul (chi K h a) (Int.ofNat (n + 1)) := by
  rw [pull K hK h10 els hd hall n hlen hfer h hn a s K.zero f hf]
  rw [← sum_chi_sq K hK els hd hall n hlen hfer h hn]
  apply congrArg (Int.mul (chi K h a))
  apply sum_ext (toSemi LibInt.intR); intro y
  rw [show K.add (K.mul y y) K.zero = K.mul y y by lib_ring]

end LibQuadPolyChi

#print axioms LibQuadPolyChi.complete_sq
#print axioms LibQuadPolyChi.sum_chi_sq
#print axioms LibQuadPolyChi.quad_poly_ne
#print axioms LibQuadPolyChi.quad_poly_zero

#print axioms LibQuadPolyChi.sum_one_int
#print axioms LibQuadPolyChi.pull
