/-
  ym/ClosedOne — T45, CL1-b3, step 4b, route 3, step 3-5b1g: one inequality on one box with four equal sides.
  One g n: with N = 4 (n + 1) and β = 2 g,  Z(N/2, N, N, N)² ≤ (1017/1000) Z(N, N, N, N), partition functions without flux.
  By the exchange of the sides (ym/FluxSwap) the four losses of a box with equal sides are the same number, so this is the condition Loss4 of
  ym/ClosedLoss; the last step doubles the side 3 once more and so reaches the box 2^k, 2^k, 2^k, 2^(k+1) on which the coupling is defined.
    one_loss   One gives Loss4 for the box with four equal sides
    one_start  **One gives Start (ym/ClosedCyc) for the box with the sides N', N', N', 2N', N' = 32 N**
    one_all    **if N = 2^k and One holds then ratS (k + 5 + j) β ≥ 99/100 for all j**, in the limit of the order of truncation
    one_small  One holds on an interval of small couplings that depends on n
    OneCell    the open statement: at every coupling One holds for some N = 2^k;  one_use: what it gives
  The constants are printed by tools/closedone.py; the first 20 steps are those of ym/ClosedLoss.  Lean 4 core only, no axioms.
-/
import ym.ClosedLoss
import ym.StartSmall

namespace ClosedOne

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedWide ClosedLoss
open TwistBox (St)
open YMChain (Pos)

/-- **the condition: one inequality** -/
def One (g : Q) (n : Nat) : Prop :=
  Le (sq (PF (hd n, sd n, sd n, sd n) F0 (b2 g))) (cm (l 10170) (PF (sd n, sd n, sd n, sd n) F0 (b2 g)))

section
attribute [local irreducible] sd hd

/-- the four losses of a box with equal sides are the same -/
theorem one_loss (g : Q) (n : Nat) (h : One g n) : Loss4 g (n, n, n, n) := by
  have zA := swA_0 (sd n, sd n, sd n, sd n) (b2 g)
  have zB := swB_0 (sd n, sd n, sd n, sd n) (b2 g)
  have h1 := xl (swA_0 (hd n, sd n, sd n, sd n) (b2 g)) zA h
  have h2 := xl (swB_0 (hd n, sd n, sd n, sd n) (b2 g)) zB h
  have h3 := xl (swB_0 (sd n, hd n, sd n, sd n) (b2 g)) zB h1
  exact ⟨h, h1, h2, h3⟩

end

theorem it_eq (n : Nat) : ∀ j, it (n, n, n, n) j = (ClosedCyc.dn n j, ClosedCyc.dn n j, ClosedCyc.dn n j, ClosedCyc.dn n j)
  | 0 => rfl
  | j + 1 => congrArg d4 (it_eq n j)

theorem w21 : Cond (l 10005, l 10018, l 10032, l 10052) (l 9993, l 9999, l 9999, l 9992) (l 10012, l 10038, l 10066, l 10001) (l 9985, l 9999, l 9999, l 9984) (l 10001) (l 10001) (l 10008) :=
  cond_of (.l 10005) (.l 10018) (.l 10032) (.l 10052) (.l 9993) (.l 9999) (.l 9999) (.l 9992) (.l 10012) (.l 10038) (.l 10066) (.l 10001) (.l 9985) (.l 9999) (.l 9999) (.l 9984) (.l 10001) (.l 10001) (.l 10008) (by decide +kernel)

section
variable (g : Q) (hg : ratO.le ratR.zero g)

include hg in
/-- **one inequality gives Start on a larger box** -/
theorem one_start (n : Nat) (h : One g n) : Start g (dn n 5, dn n 5, dn n 5, dd (dn n 5)) := by
  have hr := one_loss g n h
  have k := it_eq n 5
  generalize (n, n, n, n) = r at hr k
  generalize ClosedCyc.dn n 5 = p at k ⊢
  have h1 := cycz g hg r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l0_le (loss_sta g hg r hr) z1 z2 ClosedLoss.w3 ClosedLoss.w4
  have h2 := cyc4 g hg (it r 1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 ClosedLoss.w5 ClosedLoss.w6 ClosedLoss.w7 ClosedLoss.w8
  have h3 := cyc4 g hg (it r 2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 ClosedLoss.w9 ClosedLoss.w10 ClosedLoss.w11 ClosedLoss.w12
  have h4 := cyc4 g hg (it r 3) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 ClosedLoss.w13 ClosedLoss.w14 ClosedLoss.w15 ClosedLoss.w16
  have h5 := cyc4 g hg (it r 4) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4 ClosedLoss.w17 ClosedLoss.w18 ClosedLoss.w19 ClosedLoss.w20
  have k5 : d4 (it r 4) = (p, p, p, p) := k
  rw [k5] at h5
  have e := step3 g hg (p, p, p, p) _ _ _ _ _ _ _ h5 ClosedOne.w21
  exact weak g hg (p, p, p, dd p) _ _ _ _ e (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl)

include hg in
/-- **the ratio in all larger boxes** -/
theorem one_all (k n : Nat) (hn : sd n = 2 ^ k) (h : One g n) (j : Nat) :
    Le (fun _ => l 9900) (fun m => TwistRat.ratS (k + 5 + j) (b2 g) (od m)) :=
  rat_all g hg (k + 5) (dn n 5) (sd_pow n k hn 5) (one_start g hg n h) j

end

/-- the condition is not empty -/
theorem one_small (n : Nat) : ∃ g1, Pos ratR ratO g1 ∧ ∀ g, ratO.le ratR.zero g → ratO.le g g1 → One g n := by
  obtain ⟨g1, h1, h⟩ := StartSmall.small_box (n, n, n, n)
  refine ⟨g1, h1, fun g hg hl => ?_⟩
  have B : Nb (PF (sd n, sd n, sd n, sd n) F0 (b2 g)) := pf_nb _ ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩ _ (b2 g) (b2_nn g hg)
  exact le_tran _ _ _ (h g hg hl).l0 (cm_mono _ _ (ld 10100 10170 rfl) _ B)

/-- **the open statement** -/
def OneCell : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k n, sd n = 2 ^ k ∧ One g n

/-- what it gives -/
theorem one_use (h : OneCell) (g : Q) (hg : ratO.le ratR.zero g) : ∃ k, ∀ j, Le (fun _ => l 9900) (fun m => TwistRat.ratS (k + j) (b2 g) (od m)) := by
  obtain ⟨k, n, hn, s⟩ := h g hg
  exact ⟨k + 5, one_all g hg k n hn s⟩

end ClosedOne

#print axioms ClosedOne.one_loss
#print axioms ClosedOne.one_start
#print axioms ClosedOne.one_all
#print axioms ClosedOne.one_small
#print axioms ClosedOne.one_use
