/-
  ns/PowOne.lean — T37 (goal G859c2-s3b, second piece): powers of a factor ≥ 1 are monotone in the exponent, so the
  window factor c_k = ((ν + hα)·ν⁻¹)^{n_k} of a window of length n_k ≤ n is at most the factor of length n — a uniform
  c for the variable-length window chain.
    one_le_mul     1 ≤ x, 1 ≤ y ⇒ 1 ≤ x·y
    one_le_pwr     1 ≤ x ⇒ 1 ≤ x^k
    pwr_le_add     1 ≤ x ⇒ x^a ≤ x^{a+k}
    pwr_le_of_le   1 ≤ x, a ≤ b ⇒ x^a ≤ x^b
    factor_le      1 ≤ (ν + hα)·ν⁻¹, n_k ≤ n ⇒ (ν + hα)^{n_k}(ν⁻¹)^{n_k} ≤ ((ν + hα)·ν⁻¹)^n
  Lean 4 core plus ns/DyadicCoef, ns/Dyadic, ns/BadRun.
-/
import ns.DyadicCoef
import ns.BadRun

namespace PowOne
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem one_le_mul (x y : R) (hx : Le K O.toCone K.one x) (hy : Le K O.toCone K.one y) :
    Le K O.toCone K.one (K.mul x y) := by
  obtain ⟨a, ha, ea⟩ := hx
  obtain ⟨b, hb, eb⟩ := hy
  refine ⟨K.add (K.add a b) (K.mul a b), O.nn_add _ _ (O.nn_add _ _ ha hb) (O.nn_mul _ _ ha hb), ?_⟩
  rw [← ea, ← eb]
  lib_ring

theorem one_le_pwr (x : R) (hx : Le K O.toCone K.one x) : ∀ k, Le K O.toCone K.one (pwr K x k)
  | 0 => le_refl' K O.toCone _
  | k + 1 => one_le_mul K O x (pwr K x k) hx (one_le_pwr x hx k)

theorem pwr_le_add (x : R) (hx : Le K O.toCone K.one x) (a k : Nat) :
    Le K O.toCone (pwr K x a) (pwr K x (a + k)) := by
  obtain ⟨d, hd, ed⟩ := one_le_pwr K O x hx k
  obtain ⟨e, he, ee⟩ := one_le_pwr K O x hx a
  refine ⟨K.mul (pwr K x a) d, O.nn_mul _ _ ?_ hd, ?_⟩
  · rw [← ee]; exact O.nn_add _ _ (RatModel.nn_one' K O.toCone) he
  · rw [DyadicCoef.pwr_add K x a k, ← ed]
    lib_ring

theorem pwr_le_of_le (x : R) (hx : Le K O.toCone K.one x) (a b : Nat) (hab : a ≤ b) :
    Le K O.toCone (pwr K x a) (pwr K x b) := by
  obtain ⟨k, hk⟩ := BadRun.le_split hab
  rw [hk]
  exact pwr_le_add K O x hx a k

theorem factor_le (u iν : R) (hu : Le K O.toCone K.one (K.mul u iν)) (nk n : Nat) (hn : nk ≤ n) :
    Le K O.toCone (K.mul (pwr K u nk) (pwr K iν nk)) (pwr K (K.mul u iν) n) := by
  rw [Dyadic.pwr_mul K u iν nk]
  exact pwr_le_of_le K O _ hu nk n hn

end Ring

end PowOne

#print axioms PowOne.one_le_mul
#print axioms PowOne.one_le_pwr
#print axioms PowOne.pwr_le_add
#print axioms PowOne.pwr_le_of_le
#print axioms PowOne.factor_le
