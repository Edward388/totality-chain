/-
  hodge/HomInv.lean — HODGE goal HC-R2a-2 (homogeneity of the Fubini–Study form, inverse tools): over Q with
  invQ 0 = 0 (lib/RatField.invQ), the inverse is unique, multiplicative when the first factor is nonzero (the
  second may be zero), and every rational is zero or nonzero (by its numerator).
    zero_or_ne   b = 0 or b is nonzero
    inv_uniq     x y = 1 gives y = 1/x
    inv_zero     1/0 = 0
    inv_mul      1/(a b) = (1/a)(1/b) for nonzero a
  Lean 4 core plus lib/RatField. Proofs by hand.
-/
import lib.RatField
import stmt.bsdf.RealQ

namespace HomInv
open LibRat Open.RQ LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem zero_or_ne (b : Q) : b = zeroQ ∨ b ≠ zeroQ :=
  match h : b.num with
  | .ofNat 0 => Or.inl (zero_eq b h)
  | .ofNat (k + 1) => Or.inr (fun e => by
      have h0 := num_eq_zero_of b e
      rw [h] at h0
      exact Nat.noConfusion (Int.ofNat.inj h0))
  | .negSucc k => Or.inr (fun e => by
      have h0 := num_eq_zero_of b e
      rw [h] at h0
      exact Int.noConfusion h0)

/-- **The inverse is unique.** -/
theorem inv_uniq (x y : Q) (hx : x ≠ zeroQ) (h : M x y = ratR.one) : y = invQ x := by
  have hi : M x (invQ x) = ratR.one := mul_invQ x hx
  calc y = M y (M x (invQ x)) := by rw [hi]; lib_ring
    _ = M (M x y) (invQ x) := by lib_ring
    _ = invQ x := by rw [h]; lib_ring

theorem inv_zero : invQ zeroQ = zeroQ := rfl

/-- **1/(a b) = (1/a)(1/b) for nonzero a.** -/
theorem inv_mul (a b : Q) (ha : a ≠ zeroQ) : invQ (M a b) = M (invQ a) (invQ b) := by
  cases zero_or_ne b with
  | inl hb =>
    rw [hb]
    have e : M a zeroQ = zeroQ := by
      show M a ratR.zero = ratR.zero
      lib_ring
    rw [e, inv_zero]
    show ratR.zero = M (invQ a) ratR.zero
    lib_ring
  | inr hb =>
    have hab : M a b ≠ zeroQ := fun e =>
      match rat_noZD a b e with
      | Or.inl h => ha h
      | Or.inr h => hb h
    have hia : M a (invQ a) = ratR.one := mul_invQ a ha
    have hib : M b (invQ b) = ratR.one := mul_invQ b hb
    refine (inv_uniq _ _ hab ?_).symm
    calc M (M a b) (M (invQ a) (invQ b)) = M (M a (invQ a)) (M b (invQ b)) := by lib_ring
      _ = ratR.one := by rw [hia, hib]; lib_ring

end HomInv

#print axioms HomInv.zero_or_ne
#print axioms HomInv.inv_uniq
#print axioms HomInv.inv_zero
#print axioms HomInv.inv_mul
