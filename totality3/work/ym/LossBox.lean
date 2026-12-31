/-
  ym/LossBox — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8m, part 7): the bound of the loss of ym/LossOrd
  for the partition functions of the lattice.
    flo        a natural number B ≥ 1 with B ≤ g ≤ B + 1 for g ≥ 1
    loss_seq   an inequality TN(n)² ≤ K TN(2 n + 1) at all large orders of truncation passes to the partition functions
    box_loss   **for every k there is C with Ls g k (C (1 + β)^28) for all g ≥ 0**, β = b2 g: the loss under the doubling of the time side
               2^(k+1) of the box with the space sides 2^(k+2) is at most a power of β, and the exponent is the same for all boxes
  The constant C depends on k, so this is not BandZero.Band0, where one constant serves all boxes; Band0 is not proved here.
  Lean 4 core only, no axioms.
-/
import ym.LossOrd
import ym.BandZero
import ym.UpperRat
import ym.Count

namespace LossBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI LimLe
open UVRec (to_sub of_sub of_cert)
open HolMove (kk kk_nn)
open SU2Char (cN)
open BoxKer (Tr)
open StepAct (bx)
open SliceTree (Lb Pb)
open StepVal (Mg)
open LossOrd (TN box_ord four four_nn)
open FluxSwap (PF s0 s0_ab pn_0 swA_0 swB_0)
open ClosedStep (F0 cm sq cm_le le_cg)
open BoxDbl (An ta' ta_cl an_bd b2 b2_nn)
open LossFall (Ls ls_mono fq)
open LossSplit (hq)
open LinkIntegral (pwR)

theorem flo (g : Q) (h1 : ratO.le ratR.one g) : ∀ n, ratO.le g (cN ratR n) → ∃ B, 1 ≤ B ∧ ratO.le (cN ratR B) g ∧ ratO.le g (cN ratR (B + 1))
  | 0, h => ⟨1, Nat.le_refl 1, ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ BoxNum.c1) h1, ratO.le_trans _ _ _ h (CellPick.cn_le 0 2 (Nat.zero_le _))⟩
  | 1, h => ⟨1, Nat.le_refl 1, ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ BoxNum.c1) h1, ratO.le_trans _ _ _ h (CellPick.cn_le 1 2 (Nat.le_succ 1))⟩
  | n + 2, h => by
    cases ratO.le_total (cN ratR (n + 1)) g with
    | inl a => exact ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), a, h⟩
    | inr a => exact flo g h1 (n + 1) a

theorem flo_ex (g : Q) (h1 : ratO.le ratR.one g) : ∃ B, 1 ≤ B ∧ ratO.le (cN ratR B) g ∧ ratO.le g (cN ratR (B + 1)) := by
  obtain ⟨n, hN⟩ := LibRatArch.rat_arch g
  have a : ratO.le ratR.zero (LibRing.sub ratR (cN ratR n) g) := BoxConv.le0 hN
  exact flo g h1 n (of_sub ratR ratO _ _ a)

/-- the passage to the limit -/
theorem loss_seq (L : Tr) (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (K : Q) (K0 : ratO.le ratR.zero K)
    (h : ∃ N1, ∀ j, ratO.le (ratR.mul (TN L g (N1 + j) n) (TN L g (N1 + j) n)) (ratR.mul K (TN L g (N1 + j) (n + n + 1)))) :
    Le (sq (PF (bx L n) F0 (b2 g))) (cm K (PF (bx L (n + n + 1)) F0 (b2 g))) := by
  obtain ⟨N1, h1⟩ := h
  have e1 := ta_cl L g s0 hg s0_ab n
  have e2 := ta_cl L g s0 hg s0_ab (n + n + 1)
  have b1 := an_bd L g s0 hg s0_ab n
  have e3 : Eq2 (sq (ta' L g s0 n)) (sq (An L g s0 n)) := mul_cl _ _ _ _ e1 e1 b1 b1
  have H : Le (sq (ta' L g s0 n)) (cm K (ta' L g s0 (n + n + 1))) := fun δ hδ => ⟨N1, fun i => by
    have q := h1 (N1 + 2 * i + 2)
    rw [show N1 + (N1 + 2 * i + 2) = 2 * (N1 + i) + 2 by lib_nat] at q
    refine ratO.le_trans _ _ _ q ?_
    refine of_cert ratR ratO _ _ _ hδ.1 ?_
    show ratR.add (ratR.add (ratR.mul K (TN L g (2 * (N1 + i) + 2) (n + n + 1))) δ) (ratR.neg (ratR.mul K (TN L g (2 * (N1 + i) + 2) (n + n + 1)))) = δ
    generalize ratR.mul K (TN L g (2 * (N1 + i) + 2) (n + n + 1)) = x
    lib_ring⟩
  refine le_cg (sq (An L g s0 n)) _ (cm K (An L g s0 (n + n + 1))) _ (fun m => congrArg (fun t => ratR.mul t t) (pn_0 m L n g)) (fun m => congrArg (ratR.mul K) (pn_0 m L (n + n + 1) g)) ?_
  exact le_tran _ _ _ (eq_ge _ _ e3) (le_tran _ _ _ H (cm_le K K0 _ _ (eq_le _ _ e2)))

/-- the time side as the first one -/
theorem turn (S h : Nat) (β : Q) (m : Nat) : PF (S, S, S, h) F0 β m = PF (h, S, S, S) F0 β m :=
  (swA_0 (S, S, S, h) β m).trans (swB_0 (S, S, h, S) β m)

theorem ix1 : ∀ j, FormPow.ix j + 1 = 2 ^ j
  | 0 => rfl
  | j + 1 => by
    show FormPow.ix j + FormPow.ix j + 1 + 1 = 2 ^ j * 2
    rw [← ix1 j]
    lib_nat

theorem prd : ∀ n, 0 < n → ∃ m, n = m + 1
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, _ => ⟨n, rfl⟩

theorem nat_b (c b : Nat) : (b + 1 + 1) * c ≤ (c + c + 1) * (b + 1) :=
  Nat.le.intro (show (b + 1 + 1) * c + (c * b + b + 1) = (c + c + 1) * (b + 1) by lib_nat)

/-- the size of the action for B ≤ g ≤ B + 1 -/
theorem mg_le (L : Tr) (m : Nat) (g : Q) (B : Nat) (B1 : 1 ≤ B) (h : ratO.le g (cN ratR (B + 1))) :
    ratO.le (Mg L m g) (cN ratR (((Lb L m).length + (Lb L m).length + ((Pb L m).length + (Pb L m).length) + ((Lb L m).length + (Lb L m).length + ((Pb L m).length + (Pb L m).length)) + 1) * B)) := by
  obtain ⟨b, rfl⟩ := prd B B1
  unfold Mg TrunStep.Mx
  generalize (Lb L m).length = p
  generalize (Pb L m).length = q
  refine ratO.le_trans _ _ _ ?_ (CellPick.cn_le _ _ (nat_b (p + p + (q + q)) b))
  rw [SU2CharExp.cN_mul]
  have z := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) (CellPick.cn_nn (p + p + (q + q)))
  refine of_cert ratR ratO _ _ _ z ?_
  generalize cN ratR (b + 1 + 1) = x
  rw [SU2Char.cN_add ratR (p + p) (q + q), SU2Char.cN_add ratR p p, SU2Char.cN_add ratR q q]
  generalize cN ratR p = y
  generalize cN ratR q = t
  lib_ring

/-- the bound for g ≥ 1 -/
theorem big (S : Nat) (S1 : 1 < S) (k : Nat) : ∃ C, ratO.le ratR.zero C ∧ ∀ g, ratO.le ratR.one g →
    Le (sq (PF (S, S, S, FormPow.ix (k + 1) + 1) F0 (b2 g))) (cm (ratR.mul C (pwR ratR g 28)) (PF (S, S, S, FormPow.ix (k + 1) + FormPow.ix (k + 1) + 1 + 1) F0 (b2 g))) := by
  have S0 : 0 < S := Nat.lt_of_succ_lt S1
  obtain ⟨m, hm⟩ := prd (S * S * S) (Nat.mul_pos (Nat.mul_pos S0 S0) S0)
  obtain ⟨C, hC⟩ := box_ord (S, S, S) m hm _ (Nat.succ_le_succ (Nat.zero_le ((Lb (S, S, S) m).length + (Lb (S, S, S) m).length + ((Pb (S, S, S) m).length + (Pb (S, S, S) m).length) + ((Lb (S, S, S) m).length + (Lb (S, S, S) m).length + ((Pb (S, S, S) m).length + (Pb (S, S, S) m).length))))) (FormPow.ix k) k rfl
  have r0 := kk_nn ratR ratO four four_nn (FormPow.ix (k + 1))
  have R0 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ r0 r0) (CellPick.cn_nn C)
  refine ⟨_, R0, fun g h1 => ?_⟩
  have hg := ratO.le_trans _ _ _ one_pos.1 h1
  obtain ⟨B, B1, b1, b2'⟩ := flo_ex g h1
  have a := loss_seq (S, S, S) g hg (FormPow.ix (k + 1)) _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ r0 r0) (CellPick.cn_nn _)) (hC B B1 g b1 (mg_le _ _ _ _ B1 b2'))
  refine le_tran _ _ _ a (ClosedStep.cm_mono _ _ ?_ _ ?_)
  · rw [SU2CharExp.cN_mul, ← GridCell.cN_pow]
    have p := SU2Strong4D.pw_mono ratR ratO one_pos.1 (cN ratR B) g (CellPick.cn_nn B) b1 28
    have z := ratO.mul_nonneg _ _ R0 (to_sub ratR ratO _ _ p)
    refine of_cert ratR ratO _ _ _ z ?_
    generalize pwR ratR g 28 = x
    generalize pwR ratR (cN ratR B) 28 = y
    generalize kk ratR four (FormPow.ix (k + 1)) = t
    generalize cN ratR C = u
    lib_ring
  · exact ClosedStep.pf_nb _ ⟨S1, S1, S1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ F0 (b2 g) (b2_nn g hg)

/-- **the loss of every box is at most C (1 + β)^28** -/
theorem box_loss (k : Nat) : ∃ C, ratO.le ratR.zero C ∧ ∀ g : Q, ratO.le ratR.zero g → Ls g k (ratR.mul C (pwR ratR (ratR.add ratR.one (b2 g)) 28)) := by
  have S1 : 1 < 2 ^ (k + 2) := (LossSplit.hq_big k).2.1
  obtain ⟨C, C0, hC⟩ := big (2 ^ (k + 2)) S1 k
  obtain ⟨U, U0, hU⟩ := BandZero.loss_uni k (ratR.add ratR.one ratR.one) two_pos.1
  refine ⟨ratR.add C U, add_nn _ _ C0 U0, fun g hg => ?_⟩
  have b0 := b2_nn g hg
  have z1 : ratO.le ratR.one (ratR.add ratR.one (b2 g)) := of_cert ratR ratO _ _ _ b0 (by lib_ring)
  have p1 : ratO.le ratR.one (pwR ratR (ratR.add ratR.one (b2 g)) 28) := Count.pw_mono ratR ratO one_pos.1 _ z1 0 28
  cases ratO.le_total ratR.one g with
  | inl h1 =>
    have a := hC g h1
    have g1 : ratO.le g (ratR.add ratR.one (b2 g)) := by
      refine of_cert ratR ratO _ _ _ (add_nn _ _ one_pos.1 hg) ?_
      unfold b2
      lib_ring
    have p2 := SU2Strong4D.pw_mono ratR ratO one_pos.1 g (ratR.add ratR.one (b2 g)) hg g1 28
    have f : Ls g k (ratR.mul C (pwR ratR g 28)) := by
      refine le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) a
      · refine congrArg (fun t => ratR.mul t t) ((turn _ _ (b2 g) m).trans ?_)
        rw [ix1 (k + 1)]
        rfl
      · refine congrArg (ratR.mul _) ?_
        rw [show FormPow.ix (k + 1) + FormPow.ix (k + 1) + 1 + 1 = 2 ^ (k + 2) from ix1 (k + 2)]
        rfl
    refine ls_mono g hg k _ _ ?_ f
    have w1 := ratO.mul_nonneg _ _ C0 (to_sub ratR ratO _ _ p2)
    have w2 := ratO.mul_nonneg _ _ U0 (ratO.le_trans _ _ _ one_pos.1 p1)
    refine of_cert ratR ratO _ _ _ (add_nn _ _ w1 w2) ?_
    generalize pwR ratR g 28 = x
    generalize pwR ratR (ratR.add ratR.one (b2 g)) 28 = y
    lib_ring
  | inr h1 =>
    have l : ratO.le (b2 g) (ratR.add ratR.one ratR.one) := by
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h1) two_pos.1) ?_
      unfold b2
      lib_ring
    refine ls_mono g hg k _ _ ?_ (hU g hg l)
    have w1 := ratO.mul_nonneg _ _ U0 (to_sub ratR ratO _ _ p1)
    have w2 := ratO.mul_nonneg _ _ C0 (ratO.le_trans _ _ _ one_pos.1 p1)
    refine of_cert ratR ratO _ _ _ (add_nn _ _ w1 w2) ?_
    generalize pwR ratR (ratR.add ratR.one (b2 g)) 28 = y
    lib_ring

end LossBox

#print axioms LossBox.flo_ex
#print axioms LossBox.loss_seq
#print axioms LossBox.big
#print axioms LossBox.box_loss
