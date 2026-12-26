/-
  ym/BandTwo — T45, CL1-b3, step 4b, route 3, step 3-5b1g: bounded coupling needs no condition of its own.
    Bdd G       one bound of the loss for all boxes and all β ≤ G (open for large G)
    LowAll      below every constant U the loss falls by a fixed amount at each doubling, from some box on (open)
    bdd_one     **if one box satisfies the closing condition for all β ≤ G, then Bdd G**, by the closed cycle
    bdd_small   **Bdd G holds for some G > 0**
    bdd_zero    the bound C (1 + β)^s of ym/BandZero on all boxes gives Bdd G for every G
    mid_low     **Bdd G and LowAll give the loss 1.017 for every β ≤ G** (Mid G of ym/BandFall)
    one_two     **Band, Bdd G for every G, and LowAll give OneCell**
  The constants are chosen in the order: Band, then the constant of LowAll for the window, then G, then Bdd G, then LowAll again.
  Status: Band, Bdd for large G, and LowAll are not proved here.  Lean 4 core only, no axioms.
-/
import ym.BandZero

namespace BandTwo

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open YMChain (Pos)
open LinkIntegral (pwR)
open LossFall (Ls ls_mono fq)
open LossSplit (hq_eq)
open BandFall (Band Low Mid ak)
open BandZero (Band0)

/-- **one bound for all boxes (open for large G)** -/
def Bdd (G : Q) : Prop := ∃ U, ratO.le ratR.zero U ∧ ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G → ∀ k, Ls g k U
/-- **below every constant the loss falls by a fixed amount (open)** -/
def LowAll : Prop := ∀ U : Q, ratO.le ratR.zero U → ∃ δ K, Pos ratR ratO δ ∧ Low U δ K

/-- **one closing box for all β ≤ G is enough** -/
theorem bdd_one (G : Q) (hG : ratO.le ratR.zero G) (K n : Nat) (hn : sd n = 2 ^ K)
    (h : ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G → One g n) : Bdd G := by
  obtain ⟨U, U0, f⟩ := BandZero.loss_fin G hG (K + 6)
  have c0 : ratO.le ratR.zero (l 10100) := le_dec .z (.l 10100) (by decide +kernel)
  refine ⟨ratR.add U (l 10100), LimLe.add_nn _ _ U0 c0, fun g hg hl k => ?_⟩
  cases Nat.lt_or_ge k (K + 6) with
  | inl a => exact ls_mono g hg k _ _ (StartSmall.le_l _ _ c0) (f k a g hg hl)
  | inr a =>
    obtain ⟨i, rfl⟩ := FallIff.ex_add (K + 6) k a
    have t := FallIff.late_loss g hg K n hn (h g hg hl) (K + 5 + i) (Nat.le_add_right _ _)
    have e : K + 5 + i + 1 = K + 6 + i := Nat.add_right_comm (K + 5) i 1
    rw [e] at t
    exact ls_mono g hg _ _ _ (StartSmall.le_r _ _ U0) t

/-- the closing box may be given by its loss -/
theorem bdd_ls (G : Q) (hG : ratO.le ratR.zero G) (j : Nat) (h : ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G → Ls g j (l 10170)) : Bdd G := by
  obtain ⟨n, e, b⟩ := hq_eq j
  refine bdd_one G hG (j + 2) n e (fun g hg hl => ?_)
  have f1 := h g hg hl
  unfold Ls fq at f1
  rw [b, ← e] at f1
  exact f1

/-- **some interval of coupling parameters** -/
theorem bdd_small : ∃ G, Pos ratR ratO G ∧ Bdd G := by
  obtain ⟨n, e, _⟩ := hq_eq 0
  obtain ⟨g1, p1, h⟩ := one_small n
  refine ⟨g1, p1, bdd_one g1 p1.1 2 n e (fun g hg hl => h g hg (ratO.le_trans _ _ _ ?_ hl))⟩
  refine UVRec.of_cert ratR ratO _ _ _ hg ?_
  show ratR.add (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.neg g) = g
  lib_ring

theorem bdd_zero (C : Q) (s K : Nat) (hC : ratO.le ratR.zero C) (V : Band0 C s K) (G : Q) (hG : ratO.le ratR.zero G) : Bdd G :=
  BandZero.zero_low C s K hC V G hG

/-- **bounded coupling from the two bounds** -/
theorem mid_low (G : Q) (b : Bdd G) (L : LowAll) : Mid G := fun g hg hl => by
  obtain ⟨U, U0, f⟩ := b
  obtain ⟨δ, K, hδ, F⟩ := L U U0
  exact BandFall.low_reach U δ K hδ F g hg K (Nat.le_refl K) (f g hg hl K)

/-- **OneCell without a separate condition for bounded coupling** -/
theorem one_two (a C B : Q) (s K : Nat) (ha : Pos ratR ratO a) (hC : ratO.le ratR.zero C) (hB : ratO.le ratR.zero B)
    (V : Band a C s B K) (Z : ∀ G, ratO.le ratR.zero G → Bdd G) (L : LowAll) : OneCell := by
  have U0 : ratO.le ratR.zero (ratR.mul C (pwR ratR (ratR.add B a) s)) := ratO.mul_nonneg _ _ hC (TwistGrow.pw_nn _ (LimLe.add_nn _ _ hB ha.1) s)
  obtain ⟨δ, K', hδ, F⟩ := L _ U0
  have G0 : ratO.le ratR.zero (ratR.add B (ak a (K + K'))) := LimLe.add_nn _ _ hB (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn (K + K')) ha.1)
  refine BandFall.one_band a C B _ δ s (K + K') ha hC hB hδ (ratO.le_refl _) (fun g hg k hk => V g hg k (Nat.le_trans (Nat.le_add_right K K') hk))
    (fun g hg k hk => F g hg k (Nat.le_trans (Nat.le_add_left K' K) hk)) (mid_low _ (Z _ G0) L)

end BandTwo

#print axioms BandTwo.bdd_one
#print axioms BandTwo.bdd_ls
#print axioms BandTwo.bdd_small
#print axioms BandTwo.bdd_zero
#print axioms BandTwo.mid_low
#print axioms BandTwo.one_two
