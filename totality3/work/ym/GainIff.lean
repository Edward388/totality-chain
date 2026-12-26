/-
  ym/GainIff — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the two statements of ym/FluxGain are together equivalent to OneCell, and the
  gain with an explicit first step.
    fl_one      One (ym/ClosedOne) on the box N = 2^k gives Fl g k' (99/100) for all k' ≥ k + 5
    gain_one    hence GainAt κ r g (k + 5) for every κ and every r ≤ 99/100
    cell_iff    **for κ > 0, r ≤ 99/100 and ρ (1 + κ) ≤ r:  GainCell κ r and LinkCell ρ hold if and only if OneCell holds**
    gain400     GainAt holds unconditionally from the step 7 on at all couplings β ≤ 1/400
    GainScale   the gain from every step k0 with C β ≤ 4^k0 on, C a natural number that does not depend on the coupling (open)
    scale_cell  **GainScale gives GainCell**
  So nothing is lost by the splitting, and nothing is gained for free: the open content is that of OneCell.
  Lean 4 core only, no axioms.
-/
import ym.FluxGain

namespace GainIff

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne StartSmall FluxGain
open TwistBox (St)
open SU2Char (cN)
open YMChain (Pos)

/-! ## from One to the gain -/

theorem fl_one (g : Q) (hg : ratO.le ratR.zero g) (k n : Nat) (hn : sd n = 2 ^ k) (h : One g n) (j : Nat) : Fl g (k + 5 + j) (l 9900) := by
  have s := all_box g hg _ (one_start g hg n h) j
  rw [it_box] at s
  have e := bb_pow (ClosedCyc.dn (ClosedCyc.dn n 5) j) (k + 5 + j) (sd_pow _ _ (sd_pow n k hn 5) j)
  have p := s.sp
  rw [e] at p
  exact p

theorem gain_one (κ r g : Q) (hg : ratO.le ratR.zero g) (hr : ratO.le r (l 9900)) (k n : Nat) (hn : sd n = 2 ^ k) (h : One g n) : GainAt κ r g (k + 5) := fun k' hk c _ hc _ => by
  obtain ⟨j, hj⟩ := LibNatSub.le_ex hk
  have f := fl_one g hg k n hn h (j + 1)
  have e : k + 5 + (j + 1) = k' + 1 := congrArg Nat.succ hj.symm
  rw [e] at f
  exact fl_mono g hg (k' + 1) (Nat.succ_le_succ (Nat.zero_le _)) _ _ (ratO.le_trans _ _ _ hc hr) f

theorem cell_gain (κ r : Q) (hr : ratO.le r (l 9900)) (h : OneCell) : GainCell κ r := fun g hg => by
  obtain ⟨k, n, hn, s⟩ := h g hg
  exact ⟨k + 5, gain_one κ r g hg hr k n hn s⟩

theorem cell_link (ρ : Q) (h : OneCell) : LinkCell ρ := fun g hg => ⟨0, fun _ _ _ => h g hg⟩

/-- **the splitting is an equivalence** -/
theorem cell_iff (κ r ρ : Q) (hκ : Pos ratR ratO κ) (hr : ratO.le r (l 9900)) (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) : (GainCell κ r ∧ LinkCell ρ) ↔ OneCell :=
  ⟨fun h => cell_of κ r ρ hκ hρ h.1 h.2, fun h => ⟨cell_gain κ r hr h, cell_link ρ h⟩⟩

/-- the gain at small β -/
theorem gain400 (κ r g : Q) (hg : ratO.le ratR.zero g) (hr : ratO.le r (l 9900)) (h : ratO.le (b2 g) (l 25)) : GainAt κ r g 7 :=
  gain_one κ r g hg hr 2 0 rfl (StartSq.one400 g hg h)

/-! ## an explicit first step -/

/-- **the gain from the step k0 on, as soon as C β ≤ 4^k0** (open) -/
def GainScale (κ r : Q) (C : Nat) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∀ k0, 1 ≤ k0 → ratO.le (ratR.mul (cN ratR C) (b2 g)) (cN ratR (4 ^ k0)) → GainAt κ r g k0

theorem pow_ge : ∀ n : Nat, n + 1 ≤ 4 ^ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have a := pow_ge n
    show n + 1 + 1 ≤ 4 ^ n * 4
    exact Nat.le_trans (Nat.add_le_add a (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) a)) (Nat.le_trans (Nat.le_add_right _ (4 ^ n + 4 ^ n)) (Nat.le_of_eq (by lib_nat)))

theorem cn_mono (a b : Nat) (h : a ≤ b) : ratO.le (cN ratR a) (cN ratR b) := by
  obtain ⟨d, hd⟩ := LibNatSub.le_ex h
  rw [hd, SU2Char.cN_add]
  exact le_l _ _ (B2Box.cN_nn ratR ratO one_nn d)

/-- **the explicit form gives GainCell** -/
theorem scale_cell (κ r : Q) (C : Nat) (h : GainScale κ r C) : GainCell κ r := fun g hg => by
  obtain ⟨n, hn⟩ := UpperRat.harchQ ratR.one (ratR.mul (cN ratR C) (b2 g)) one_nn HaarGenS.one_ne
  refine ⟨n + 1, h g hg (n + 1) (Nat.succ_le_succ (Nat.zero_le _)) ?_⟩
  have a : ratO.le (ratR.mul (cN ratR C) (b2 g)) (cN ratR n) := by
    cases ratO.le_total (ratR.mul (cN ratR C) (b2 g)) (cN ratR n) with
    | inl a => exact a
    | inr a =>
      refine absurd (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) a) hn
      lib_ring
  exact ratO.le_trans _ _ _ a (cn_mono _ _ (Nat.le_trans (Nat.le_trans (Nat.le_succ n) (Nat.le_succ (n + 1))) (pow_ge (n + 1))))

end GainIff

#print axioms GainIff.fl_one
#print axioms GainIff.gain_one
#print axioms GainIff.cell_iff
#print axioms GainIff.gain400
#print axioms GainIff.scale_cell
