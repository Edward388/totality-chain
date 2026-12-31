/-
  lib/SuperSing.lean — T46 shared library, cycle 351 (G26, G27): point counts of supersingular curves.

  finite field data, q − 1 = n + 1 = 2h, integer-valued χ:
    odd_sum        χ(−1) = −1, f(−x) = −f(x) ⇒ Σ_x χ(f x) = 0
    odd_count      then #{(x, y) : y² = f x} = q              (y² = x³ − a x, q ≡ 3 mod 4)
    pow_bij        e k = 1 + m(q − 1) ⇒ Σ_x F(x^e) = Σ_x F(x)
    cube_count     3k = 1 + m(q − 1) ⇒ #{(x, y) : y² = x³ + b} = q
  Lean 4 core only, no axioms.
-/
import lib.DetRankOne
import lib.QuadPolyChi

namespace LibSuperSing
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hn in
/-- **f odd, χ(−1) = −1 ⇒ Σ χ(f) = 0.** -/
theorem odd_sum (hm1 : chi K h (K.neg K.one) = -1) (f : R → R) (hf : ∀ x, f (K.neg x) = K.neg (f x)) :
    sum (toSemi LibInt.intR) (fun x => chi K h (f x)) els = 0 := by
  have e := reindex_bij (toSemi LibInt.intR) els (fun z => LibCharOrth.onehot_of_dist LibInt.intR z els hd (hall z))
    (fun x => K.neg x) (fun x => K.neg x) (fun x => by lib_ring) (fun x => by lib_ring) (fun x => chi K h (f x))
  have e2 : sum (toSemi LibInt.intR) (fun x => chi K h (f (K.neg x))) els
      = Int.neg (sum (toSemi LibInt.intR) (fun x => chi K h (f x)) els) := by
    rw [sum_ext (toSemi LibInt.intR) _ (fun x => Int.mul (-1) (chi K h (f x))) (fun x => by
      rw [hf, show K.neg (f x) = K.mul (K.neg K.one) (f x) by lib_ring, chi_mul K hK h10 els hd hall n hlen hfer h hn, hm1]; rfl)]
    refine Eq.trans (mul_sum (toSemi LibInt.intR) (-1) _ els).symm ?_
    generalize sum (toSemi LibInt.intR) (fun x => chi K h (f x)) els = z
    show -1 * z = -z; lib_int
  rw [e] at e2
  generalize sum (toSemi LibInt.intR) (fun x => chi K h (f x)) els = z at e2 ⊢
  have : z + z = 0 := by
    have t : z + z = z - Int.neg z := by show z + z = z - -z; lib_int
    rw [t, ← e2]; lib_int
  -- z + z = 0 ⇒ z = 0
  cases z with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k => exact absurd this (by
        show Int.ofNat (k + 1) + Int.ofNat (k + 1) ≠ 0
        intro e; exact Int.noConfusion (show Int.ofNat (k + 1 + (k + 1)) = Int.ofNat 0 from e) (fun h => Nat.noConfusion h))
  | negSucc k => exact absurd this (by
      show Int.negSucc k + Int.negSucc k ≠ 0
      intro e; exact Int.noConfusion (show Int.negSucc (k + k + 1) = Int.ofNat 0 from e))

include hK h10 hd hall hlen hfer hq hn in
theorem odd_count (hm1 : chi K h (K.neg K.one) = -1) (f : R → R) (hf : ∀ x, f (K.neg x) = K.neg (f x)) :
    Int.ofNat (sum natS (fun x => cntSq K els (f x)) els) = Int.ofNat (n + 2) := by
  rw [point_count_Z K hK h10 els hd hall n hlen hfer hq h hn f, odd_sum K hK h10 els hd hall n hlen hfer h hn hm1 f hf]; rfl

include h10 hfer in
theorem pw_fix (m : Nat) (x : R) : pw K x (1 + m * (n + 1)) = x := by
  by_cases hx : x = K.zero
  · rw [hx, show 1 + m * (n + 1) = m * (n + 1) + 1 by lib_nat]
    show K.mul (pw K K.zero (m * (n + 1))) K.zero = K.zero; lib_ring
  · rw [LibPrimGen.pw_add' K x 1 (m * (n + 1)), Nat.mul_comm, LibEuler.pw_mul_r, hfer x hx]
    have : ∀ j, pw K K.one j = K.one := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => show K.mul (pw K K.one j) K.one = K.one; rw [ih]; lib_ring
    rw [this]; show K.mul (K.mul K.one x) K.one = x; lib_ring

include hd hall h10 hfer in
/-- **e k = 1 + m(q − 1) ⇒ Σ_x F(x^e) = Σ_x F(x).** -/
theorem pow_bij {E : Type} (KE : CRing E) (e k m : Nat) (hek : e * k = 1 + m * (n + 1)) (F : R → E) :
    sum (toSemi KE) (fun x => F (pw K x e)) els = sum (toSemi KE) F els :=
  reindex_bij (toSemi KE) els (fun z => LibCharOrth.onehot_of_dist KE z els hd (hall z)) (fun x => pw K x e) (fun x => pw K x k)
    (fun x => by show pw K (pw K x k) e = x; rw [← LibEuler.pw_mul_r, Nat.mul_comm, hek]; exact pw_fix K h10 n hfer m x)
    (fun x => by show pw K (pw K x e) k = x; rw [← LibEuler.pw_mul_r, hek]; exact pw_fix K h10 n hfer m x) F

include hK h10 hd hall hlen hfer hq hn in
/-- **3k = 1 + m(q − 1) ⇒ #{(x, y) : y² = x³ + b} = q.** -/
theorem cube_count (k m : Nat) (hk : 3 * k = 1 + m * (n + 1)) (b : R) :
    Int.ofNat (sum natS (fun x => cntSq K els (K.add (pw K x 3) b)) els) = Int.ofNat (n + 2) := by
  rw [point_count_Z K hK h10 els hd hall n hlen hfer hq h hn (fun x => K.add (pw K x 3) b)]
  rw [pow_bij K h10 els hd hall n hfer LibInt.intR 3 k m hk (fun t => chi K h (K.add t b))]
  have e := reindex_bij (toSemi LibInt.intR) els (fun z => LibCharOrth.onehot_of_dist LibInt.intR z els hd (hall z))
    (fun t => K.add t b) (fun t => K.add t (K.neg b)) (fun x => by lib_ring) (fun x => by lib_ring) (fun u => chi K h u)
  rw [e, chi_sum K hK h10 els hd hall n hlen hfer h hn]; rfl

end LibSuperSing

#print axioms LibSuperSing.odd_sum
#print axioms LibSuperSing.odd_count
#print axioms LibSuperSing.pow_bij
#print axioms LibSuperSing.cube_count

#print axioms LibSuperSing.pw_fix
