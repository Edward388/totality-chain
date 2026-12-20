/-
  ym/VLrHalf — T45, G78m 6f-A′-2c: the end value TT(n) ≥ 0 of the box coefficients in the HeatHalf range.
    tt_even, tt_odd   HeatHalfBox.lr_halfE / lr_halfO in the form of VLrRec.TT for c = VBoxRec.cc
    tt_half           **0 ≤ TT(cc_L)(n)  when (n + 1)(1 − Q) ≥ 1**, every box length L
  Lean 4 core only, no axioms.
-/
import ym.HeatHalfBox
import ym.VBoxRec

namespace VLrHalf

open YMChain LinkIntegral SU2Char HeatR HeatCg VLrRec VBoxRec

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem tt_even (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L : Nat) (hk : O.le K.one (K.mul (cN K (2 * p + 1)) (K.add K.one (K.neg Q)))) :
    O.le K.zero (TT K Q (cc K Q L) (2 * p)) := by
  have h := HeatHalfBox.lr_halfE K O h1 h10 Q hQ0 hQ1 p L hk
  rw [HeatAsmG.cgc_evenG K Q p L, HeatAsmG.cgc_oddG K Q p L] at h
  have h' : O.le (K.mul (cN K (2 * p + 1)) (CO K Q L p)) (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (CE K Q L p))) := h
  show O.le K.zero (K.add (K.mul (K.mul (cN K (2 * p + 2)) (pwR K Q (2 * (2 * p) + 3))) (cc K Q L (2 * p)))
    (K.neg (K.mul (cN K (2 * p + 1)) (cc K Q L (2 * p + 1)))))
  rw [cc_even, cc_odd, show 2 * (2 * p) + 3 = 4 * p + 3 by lib_nat]
  refine O.le_trans _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (VHPart.le_sub K O _ _ h')) (R2aAbs.leq K O _ _ ?_)
  unfold four
  generalize CE K Q L p = e
  generalize CO K Q L p = o
  generalize pwR K Q (4 * p + 3) = z
  generalize cN K (2 * p + 1) = a
  generalize cN K (2 * p + 2) = b
  generalize cN K 4 = f
  lib_ring

theorem tt_odd (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L : Nat) (hk : O.le K.one (K.mul (cN K (2 * p + 2)) (K.add K.one (K.neg Q)))) :
    O.le K.zero (TT K Q (cc K Q L) (2 * p + 1)) := by
  have h := HeatHalfBox.lr_halfO K O h1 h10 Q hQ0 hQ1 p L hk
  rw [HeatAsmG.cgc_evenG K Q (p + 1) L, HeatAsmG.cgc_oddG K Q p L] at h
  have h' : O.le (K.mul (cN K (2 * p + 2)) (CE K Q L (p + 1))) (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (CO K Q L p))) := h
  show O.le K.zero (K.add (K.mul (K.mul (cN K (2 * p + 3)) (pwR K Q (2 * (2 * p + 1) + 3))) (cc K Q L (2 * p + 1)))
    (K.neg (K.mul (cN K (2 * p + 2)) (cc K Q L (2 * (p + 1))))))
  rw [cc_odd, cc_even, show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat]
  refine O.le_trans _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (VHPart.le_sub K O _ _ h')) (R2aAbs.leq K O _ _ ?_)
  unfold four
  generalize CE K Q L (p + 1) = e
  generalize CO K Q L p = o
  generalize pwR K Q (4 * p + 5) = z
  generalize cN K (2 * p + 2) = a
  generalize cN K (2 * p + 3) = b
  generalize cN K 4 = f
  lib_ring

/-- **TT ≥ 0 in the HeatHalf range** -/
theorem tt_half (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (L n : Nat) (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add K.one (K.neg Q)))) :
    O.le K.zero (TT K Q (cc K Q L) n) := by
  cases halves n with
  | inl h =>
    obtain ⟨p, hp⟩ := h
    subst hp
    exact tt_even K O h1 h10 Q hQ0 hQ1 p L hk
  | inr h =>
    obtain ⟨p, hp⟩ := h
    subst hp
    exact tt_odd K O h1 h10 Q hQ0 hQ1 p L hk

#print axioms VLrHalf.tt_even
#print axioms VLrHalf.tt_odd
#print axioms VLrHalf.tt_half

end VLrHalf
