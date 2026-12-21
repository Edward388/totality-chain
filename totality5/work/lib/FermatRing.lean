/-
  lib/FermatRing.lean — T46 shared library: Fermat's little theorem inside a ring R of characteristic p without
  zero divisors.
    cancel_r          a ≠ 0, x a = y a ⇒ x = y
    fermat_fix        a^p = a, a ≠ 0 ⇒ a^(p−1) = 1
    fermat_castN      0 < i < p ⇒ i^(p−1) = 1   (1 ≠ 0)
    neg_one_pw        (−1)^(p−1) = 1            (1 ≠ 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtXpXDvd

namespace LibFermatRing
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem cancel_r (hK : NoZD K) (a x y : R) (ha : a ≠ K.zero) (h : K.mul x a = K.mul y a) : x = y := by
  have h0 : K.mul (K.add x (K.neg y)) a = K.zero := by
    have : K.mul (K.add x (K.neg y)) a = K.add (K.mul x a) (K.neg (K.mul y a)) := by lib_ring
    rw [this, h]; generalize K.mul y a = u; lib_ring
  cases hK _ _ h0 with
  | inl h1 =>
    have : x = K.add (K.add x (K.neg y)) y := by lib_ring
    rw [this, h1]; lib_ring
  | inr h2 => exact absurd h2 ha

/-- **a^p = a, a ≠ 0 ⇒ a^(p−1) = 1** (p = k + 1). -/
theorem fermat_fix (hK : NoZD K) (k : Nat) (a : R) (ha : a ≠ K.zero) (h : pw K a (k + 1) = a) : pw K a k = K.one := by
  apply cancel_r K hK a _ _ ha
  have : K.mul K.one a = a := by lib_ring
  rw [this]; exact h

variable (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **Fermat:** 0 < i < p ⇒ i^(p−1) = 1 in R. -/
theorem fermat_castN (hK : NoZD K) (h10 : K.one ≠ K.zero) (i : Nat) (h0 : 0 < i) (hi : i < k + 1) :
    pw K (castN K i) k = K.one :=
  fermat_fix K hK k _ (LibCastNChar.castN_ne K k hc hp h10 i h0 hi) (LibFrobCastZ.castN_frob K k hp hc i)

include hp hc in
/-- (−1)^(p−1) = 1 (also for p = 2, where −1 = 1). -/
theorem neg_one_pw (hK : NoZD K) (h10 : K.one ≠ K.zero) : pw K (K.neg K.one) k = K.one := by
  apply fermat_fix K hK k _ (fun h => h10 (by
    have : K.one = K.neg (K.neg K.one) := by lib_ring
    rw [this, h]; lib_ring))
  rw [LibPtFrob.frob_neg K k hp hc, show pw K K.one (k + 1) = K.one from LibPtFrobIter.fr_one K k]

end LibFermatRing

#print axioms LibFermatRing.cancel_r
#print axioms LibFermatRing.fermat_fix
#print axioms LibFermatRing.fermat_castN
#print axioms LibFermatRing.neg_one_pw
