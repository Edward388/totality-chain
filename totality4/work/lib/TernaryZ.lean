/-
  lib/TernaryZ.lean — T46 shared library, cycle 358 (G32): exact number of zeros of a diagonal ternary quadratic form.

  Finite-field data, q − 1 = n + 1 = 2h, integer χ, a, b, c ≠ 0, a⁻¹ = a^n:
    binary_count   d ≠ 0 ⇒ #{(x, y) : a x² + b y² = d} = q − χ(−a⁻¹b);  d = 0 ⇒ q + (q − 1)χ(−a⁻¹b)
    ternary_count  #{(x, y, z) : a x² + b y² + c z² = 0} = q²
  (Sum over y of the number of solutions of x² = a⁻¹(d − b y²) (cntSq). QuadPolyChi.quad_poly_ne/zero.)
  Lean 4 core only, no axioms.
-/
import lib.CycChar
import lib.QuadPolyChi

namespace LibTernaryZ
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hfer in
theorem inv_mul (a : R) (ha : a ≠ K.zero) : K.mul a (pw K a n) = K.one := by
  rw [← hfer a ha]; show K.mul a (pw K a n) = K.mul (pw K a n) a; exact K.mul_comm _ _

include hK h10 hd hall hlen hfer hq hn in
/-- Binary: Σ_y χ(a⁻¹(d − b y²)). -/
theorem binary_sum (a b d : R) (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    sum (toSemi LibInt.intR) (fun y => chi K h (K.mul (pw K a n) (K.add d (K.neg (K.mul b (K.mul y y)))))) els
      = cond (decide (d = K.zero)) (Int.mul (chi K h (K.neg (K.mul (pw K a n) b))) (Int.ofNat (n + 1)))
          (Int.neg (chi K h (K.neg (K.mul (pw K a n) b)))) := by
  let ai := pw K a n
  let bi := pw K b n
  have hbb : K.mul b bi = K.one := inv_mul K n hfer b hb
  have hf : ∀ E, E = K.neg (K.mul d bi) → ∀ y, K.mul ai (K.add d (K.neg (K.mul b (K.mul y y))))
      = K.mul (K.neg (K.mul ai b)) (K.add (K.mul (K.add y K.zero) (K.add y K.zero)) E) := by
    intro E hE y; rw [hE]
    calc K.mul ai (K.add d (K.neg (K.mul b (K.mul y y))))
        = K.add (K.mul ai (K.mul d K.one)) (K.neg (K.mul ai (K.mul b (K.mul y y)))) := by lib_ring
      _ = K.add (K.mul ai (K.mul d (K.mul b bi))) (K.neg (K.mul ai (K.mul b (K.mul y y)))) := by rw [hbb]
      _ = _ := by lib_ring
  by_cases hd0 : d = K.zero
  · rw [decide_eq_true hd0]
    have hE : K.neg (K.mul d bi) = K.zero := by rw [hd0]; lib_ring
    exact LibQuadPolyChi.quad_poly_zero K hK h10 els hd hall n hlen hfer h hn (K.neg (K.mul ai b)) K.zero _
      (fun y => by rw [hf K.zero hE.symm y])
  · rw [decide_eq_false hd0]
    have hE : K.neg (K.mul d bi) ≠ K.zero := fun e => hd0 (by
      calc d = K.neg (K.mul (K.neg (K.mul d bi)) b) := by rw [show K.neg (K.mul (K.neg (K.mul d bi)) b) = K.mul d (K.mul b bi) by lib_ring, hbb]; lib_ring
        _ = K.zero := by rw [e]; lib_ring)
    exact LibQuadPolyChi.quad_poly_ne K hK h10 els hd hall n hlen hfer hq h hn (K.neg (K.mul ai b)) K.zero _ hE _
      (fun y => hf _ rfl y)

include hK h10 hd hall hlen hfer hq hn in
/-- **#{(x, y, z) : a x² + b y² + c z² = 0} = q².** -/
theorem ternary_count (a b c : R) (ha : a ≠ K.zero) (hb : b ≠ K.zero) (hc : c ≠ K.zero) :
    Int.ofNat (sum natS (fun z => sum natS (fun y =>
        cntSq K els (K.mul (pw K a n) (K.add (K.neg (K.mul c (K.mul z z))) (K.neg (K.mul b (K.mul y y)))))) els) els)
      = Int.mul (Int.ofNat (n + 2)) (Int.ofNat (n + 2)) := by
  rw [cast_sum]
  let A := chi K h (K.neg (K.mul (pw K a n) b))
  have pt : ∀ z, Int.ofNat (sum natS (fun y =>
        cntSq K els (K.mul (pw K a n) (K.add (K.neg (K.mul c (K.mul z z))) (K.neg (K.mul b (K.mul y y)))))) els)
      = Int.add (Int.add (Int.ofNat (n + 2)) (Int.neg A))
          (Int.mul (indK (toSemi LibInt.intR) (decide (z = K.zero))) (Int.mul A (Int.ofNat (n + 2)))) := by
    intro z
    rw [point_count_Z K hK h10 els hd hall n hlen hfer hq h hn
      (fun y => K.mul (pw K a n) (K.add (K.neg (K.mul c (K.mul z z))) (K.neg (K.mul b (K.mul y y)))))]
    rw [binary_sum K hK h10 els hd hall n hlen hfer hq h hn a b _ ha hb]
    by_cases hz : z = K.zero
    · rw [decide_eq_true (show K.neg (K.mul c (K.mul z z)) = K.zero by rw [hz]; lib_ring), decide_eq_true hz]
      show Int.ofNat (n + 2) + A * Int.ofNat (n + 1) = Int.ofNat (n + 2) + -A + 1 * (A * Int.ofNat (n + 2))
      rw [show Int.ofNat (n + 2) = Int.ofNat (n + 1) + 1 from rfl]; lib_int
    · have hd0 : K.neg (K.mul c (K.mul z z)) ≠ K.zero := fun e => by
        have : K.mul c (K.mul z z) = K.zero := by rw [show K.mul c (K.mul z z) = K.neg (K.neg (K.mul c (K.mul z z))) by lib_ring, e]; lib_ring
        cases hK _ _ this with
        | inl h1 => exact hc h1
        | inr h1 => cases hK _ _ h1 with
          | inl h2 => exact hz h2
          | inr h2 => exact hz h2
      rw [decide_eq_false hd0, decide_eq_false hz]
      show Int.ofNat (n + 2) + -A = Int.ofNat (n + 2) + -A + 0 * (A * Int.ofNat (n + 2)); lib_int
  rw [sum_ext (toSemi LibInt.intR) _ _ pt, LibConicZ.sadd]
  have s1 : sum (toSemi LibInt.intR) (fun _ => Int.add (Int.ofNat (n + 2)) (Int.neg A)) els
      = Int.mul (Int.add (Int.ofNat (n + 2)) (Int.neg A)) (Int.ofNat (n + 2)) := by
    generalize Int.add (Int.ofNat (n + 2)) (Int.neg A) = t
    calc sum (toSemi LibInt.intR) (fun _ => t) els = sum (toSemi LibInt.intR) (fun _ => Int.mul t 1) els :=
          sum_ext (toSemi LibInt.intR) _ _ (fun _ => by show t = t * 1; lib_int) _
      _ = Int.mul t (sum (toSemi LibInt.intR) (fun _ => (1 : Int)) els) := (mul_sum (toSemi LibInt.intR) t _ els).symm
      _ = Int.mul t (Int.ofNat (n + 2)) := by rw [LibQuadPolyChi.sum_one_int, hlen]
  have s2 : sum (toSemi LibInt.intR) (fun z => Int.mul (indK (toSemi LibInt.intR) (decide (z = K.zero))) (Int.mul A (Int.ofNat (n + 2)))) els
      = Int.mul A (Int.ofNat (n + 2)) :=
    pickK (toSemi LibInt.intR) els K.zero (LibCharOrth.onehot_of_dist LibInt.intR K.zero els hd (hall _)) (fun _ => Int.mul A (Int.ofNat (n + 2)))
  rw [s1, s2]
  generalize A = t
  show (Int.ofNat (n + 2) + -t) * Int.ofNat (n + 2) + t * Int.ofNat (n + 2) = Int.ofNat (n + 2) * Int.ofNat (n + 2)
  lib_int

end LibTernaryZ

#print axioms LibTernaryZ.binary_sum
#print axioms LibTernaryZ.ternary_count

#print axioms LibTernaryZ.inv_mul
