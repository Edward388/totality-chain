/-
  lib/acc/AccSig3DDN.lean — T46 shared library, P vs NP cell 5' (round 1075, sig3_dd in the input length).
  The dense template tOr W m K has length exactly W + 4 + m (2W + 2) + (K + 1)(2W + 4) (len_lit, len_big, len_unit,
  len_units, len_tOr), so at most 10 m W when W >= 2 and K + 1 <= m (len_tOr_le). Hence a layered MOD_6 circuit with at
  most L0 N wires in the bottom layer and in every upper layer (N the input length) deciding Sig3Lang on it forces m W
  below w60dd's tower threshold for Lc = 10 L0 (wl_mono, sig3_ddN): superlinear wires in N at every fixed depth.
    len_lit, len_big, len_unit, len_units, len_tOr, len_tOr_le, wl_mono, sig3_ddN
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3DD
namespace LibAccSig3DDN
set_option autoImplicit false
open LibAccCoEdCnf (Lit)
open LibAccBinCnf (fill encLitB encClB encCnfB)
open LibAccNechCount (len_map)
open LibAccNechED (lenApp)
open LibAccSig3Bin (shiftF len_sig3)
open LibAccHadAgree (len_binT)
open LibAccSig3OrSat (bigC unitsP fOr)
open LibAccSig3OrD (tOr fill_tOr)
open LibAccDep2Sep (gsum)
open LibMod (md)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccThrL (tcL)
open LibAccThrBound (WL Vf)
open LibAccW60dd (Fd)
open LibAccNechED (rdF)
open LibAccSig3Bin (Sig3Lang)
open LibAccSig3DD (sig3_dd)

theorem len_lit (W : Nat) (l : Lit) : (encLitB W l).length = 2 * W + 1 := by
  show (l.1 :: (LibAccHadAgree.binT W l.2.1 ++ LibAccHadAgree.binT W l.2.2)).length = _
  show (LibAccHadAgree.binT W l.2.1 ++ LibAccHadAgree.binT W l.2.2).length + 1 = _
  rw [lenApp, len_binT, len_binT]
  show W + W + 1 = 2 * W + 1
  rw [Nat.two_mul]

theorem len_big (x : Nat → Bool) (W : Nat) : ∀ m j0, (encClB W (bigC x W j0 m)).length = m * (2 * W + 2) + 1
  | 0, _ => by rw [Nat.zero_mul]; rfl
  | m + 1, j0 => by
    show (encLitB W _ ++ encClB W (bigC x W (j0 + W) m)).length + 1 = _
    rw [lenApp, len_lit, len_big x W m (j0 + W)]
    lib_nat

theorem len_unit (W : Nat) (l : Lit) : (encClB W [l]).length = 2 * W + 3 := by
  show (encLitB W l ++ [false]).length + 1 = _
  rw [lenApp, len_lit]; rfl

theorem len_units (W : Nat) : ∀ c k0, (encCnfB W (unitsP k0 c)).length = c * (2 * W + 4) + 1
  | 0, _ => by rw [Nat.zero_mul]; rfl
  | c + 1, k0 => by
    show (encClB W [(true, (0, k0))] ++ encCnfB W (unitsP (k0 + 1) c)).length + 1 = _
    rw [lenApp, len_unit, len_units W c (k0 + 1)]
    lib_nat

/-- **Exact length of the dense template.** -/
theorem len_tOr (W m K : Nat) : (tOr W m K).length = W + 4 + m * (2 * W + 2) + (K + 1) * (2 * W + 4) := by
  have e1 : (tOr W m K).length = (fill (fun _ => false) (tOr W m K)).length := (len_map _ _).symm
  rw [e1, fill_tOr, len_sig3]
  have A := len_big (fun _ => false) W m 0
  have B : (encClB W [((false, (0, 0)) : Lit)] ++ encCnfB W (unitsP 1 K)).length = 2 * W + 3 + (K * (2 * W + 4) + 1) := by
    rw [lenApp, len_unit, len_units]
  have C : (encCnfB W (fOr (fun _ => false) W m K)).length = (encClB W (bigC (fun _ => false) W 0 m)).length +
      ((encClB W [((false, (0, 0)) : Lit)] ++ encCnfB W (unitsP 1 K)).length + 1) + 1 := by
    show (encClB W (bigC _ W 0 m) ++ (true :: (encClB W [((false, (0, 0)) : Lit)] ++ encCnfB W (unitsP 1 K)))).length + 1 = _
    rw [lenApp]; rfl
  rw [C, A, B]
  lib_nat

/-- with K + 1 <= m and W >= 2 the template has length at most 10 m W. -/
theorem len_tOr_le (W m K : Nat) (hW : 2 ≤ W) (hK : K + 1 ≤ m) : (tOr W m K).length ≤ 10 * (m * W) := by
  rw [len_tOr]
  have h1 : (K + 1) * (2 * W + 4) ≤ m * (2 * W + 4) := Nat.mul_le_mul_right _ hK
  match Nat.le.dest hW with
  | ⟨w, hw⟩ =>
    rw [← hw] at h1 ⊢
    match m with
    | 0 => exact absurd hK (Nat.not_succ_le_zero K)
    | q + 1 =>
      refine Nat.le_trans (Nat.add_le_add_left h1 _) ?_
      show 2 + w + 4 + (q + 1) * (2 * (2 + w) + 2) + (q + 1) * (2 * (2 + w) + 4) ≤ 10 * ((q + 1) * (2 + w))
      have e : 10 * ((q + 1) * (2 + w)) = 2 + w + 4 + (q + 1) * (2 * (2 + w) + 2) + (q + 1) * (2 * (2 + w) + 4) + (5 * w + q * (6 + 6 * w)) := by lib_nat
      rw [e]; exact Nat.le_add_right _ _

theorem wl_mono (r a b : Nat) (hab : a ≤ b) : ∀ Ls : List Lay, WL r a Ls → WL r b Ls
  | [], _ => trivial
  | (_, _, _) :: Ls, h => ⟨Nat.le_trans h.1 hab, wl_mono r a b hab Ls h.2⟩

/-- **sig3_dd in the input length.** With K + 1 <= m, W >= 2 and at most L0 N wires in the bottom layer and in every
    upper layer (N = template length), m W stays below the tower threshold for Lc = 10 L0. -/
theorem sig3_ddN (W m K n r L0 : Nat) (hW : 2 ≤ W) (hK : K + 1 ≤ m) (hK2 : K + 1 ≤ 2 ^ W) (hW2 : 2 < 2 ^ W)
    (hmW : m * W = n + 1) (ab hb : Nat → Nat → Nat) (Ls : List Lay) (T : Nat → Bool) (hL : 0 < L0)
    (hW0 : gsum (fun t => cX (Ns ab t) (tOr W m K).length) (tcL r Ls) ≤ L0 * (tOr W m K).length)
    (hWL : WL r (L0 * (tOr W m K).length) Ls)
    (hc : ∀ y : Nat → Bool, (T (md 6 (gsum (up Ls (fun t => bv (tOr W m K).length ab hb t y)) r)) = true →
        Sig3Lang (rdF y (tOr W m K).length)) ∧
      (Sig3Lang (rdF y (tOr W m K).length) → T (md 6 (gsum (up Ls (fun t => bv (tOr W m K).length ab hb t y)) r)) = true))
    (hn : 160 * 2 ^ (54 * (10 * L0) * (1 + Vf (4 * (Ls.length + 1) * (10 * L0)) (Fd Ls.length (10 * L0)) (Ls.length + 1) 1) + 1) ≤ n + 1) :
    False := by
  have hN : L0 * (tOr W m K).length ≤ 10 * L0 * (n + 1) := by
    rw [← hmW]
    have q := Nat.mul_le_mul_left L0 (len_tOr_le W m K hW hK)
    have e : L0 * (10 * (m * W)) = 10 * L0 * (m * W) := by lib_nat
    rw [e] at q; exact q
  exact sig3_dd W m K n r (10 * L0) hW2 hK2 hmW ab hb Ls T (Nat.mul_pos (by decide) hL)
    (Nat.le_trans hW0 hN) (wl_mono r _ _ hN Ls hWL) hc hn

end LibAccSig3DDN

#print axioms LibAccSig3DDN.len_lit
#print axioms LibAccSig3DDN.len_big
#print axioms LibAccSig3DDN.len_unit
#print axioms LibAccSig3DDN.len_units
#print axioms LibAccSig3DDN.len_tOr
#print axioms LibAccSig3DDN.len_tOr_le
#print axioms LibAccSig3DDN.wl_mono
#print axioms LibAccSig3DDN.sig3_ddN
