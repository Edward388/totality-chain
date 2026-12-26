/-
  ym/PlaqGap — T45, CL1-b3, step 4b, route 3, step 3-5b1g: a bound of the rate of change of the loss in β.
    Gr k D a G  on the box k, for β' ≤ G and β' ≤ β ≤ β' + a: a loss at most u at β', 1.01 ≤ u ≤ 1.017, is a loss at most
                u + D (β − β') at β
    PlaqGap     for every G there are C ≥ 0 and K such that Gr k (C (k + 1)) a G holds for every k ≥ K with some a > 0, which may
                depend on the box (open)
    climb       many small steps: the loss 1.01 grows to at most 1.01 + D (β − β') as long as this is at most 1.017
    inv_gap     **PlaqGap gives RateInv of ym/RateInv**;  one_gap: hence OneCell
  Since a may depend on the box, this is a statement about the derivative only: for closed boxes the β derivative of the loss, which is
  of the size of the volume times the difference of the plaquette means of the half and the full box, is at most C log(side).
  Status: PlaqGap is not proved here.  Lean 4 core only, no axioms.
-/
import ym.RateInv

namespace PlaqGap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open SU2Char (cN)
open YMChain (Pos)
open LossFall (Ls ls_mono)
open BandFall (ak ak_suc)
open RateInv (rc rc_mul rc_nn rc_mono RateInv)

/-- the growth of the loss on one box -/
def Gr (k : Nat) (D a G : Q) : Prop := ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le (b2 g') G → ratO.le (b2 g') (b2 g) →
  ratO.le (b2 g) (ratR.add (b2 g') a) → ∀ u, ratO.le (l 10100) u → ratO.le u (l 10170) → Ls g' k u →
  Ls g k (ratR.add u (ratR.mul D (ratR.add (b2 g) (ratR.neg (b2 g')))))

/-- **the rate of change of the loss of closed boxes is at most C log(side) (open)** -/
def PlaqGap : Prop := ∀ G : Q, ratO.le ratR.zero G → ∃ (C : Q) (K : Nat), ratO.le ratR.zero C ∧ ∀ k, K ≤ k → ∃ a, Pos ratR ratO a ∧ Gr k (ratR.mul C (cN ratR (k + 1))) a G

theorem lev : ratO.le (ratR.add (l 10100) (l 70)) (l 10170) := le_dec (.add (.l 10100) (.l 70)) (.l 10170) (by decide +kernel)

/-- a loss inside the window -/
theorem inside (D x M : Q) (hD : ratO.le ratR.zero D) (h : ratO.le x M) (hM : ratO.le (ratR.mul D M) (l 70)) :
    ratO.le (ratR.add (l 10100) (ratR.mul D x)) (l 10170) := by
  have a := ratO.mul_nonneg _ _ hD (UVRec.to_sub ratR ratO _ _ h)
  have b := UVRec.to_sub ratR ratO _ _ hM
  have c := UVRec.to_sub ratR ratO _ _ lev
  refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ a b) c) ?_
  generalize l 10100 = p
  generalize l 70 = q
  generalize l 10170 = r
  lib_ring

/-- **many small steps** -/
theorem climb (k : Nat) (D a G M g0 : Q) (hD : ratO.le ratR.zero D) (ha : Pos ratR ratO a) (S : Gr k D a G) (h0 : ratO.le ratR.zero g0)
    (hG : ratO.le (ratR.add (b2 g0) M) G) (M0 : ratO.le ratR.zero M) (hM : ratO.le (ratR.mul D M) (l 70)) (f : Ls g0 k (l 10100)) :
    ∀ n g, ratO.le ratR.zero g → ratO.le (b2 g0) (b2 g) → ratO.le (b2 g) (ratR.add (b2 g0) M) → ratO.le (b2 g) (ratR.add (b2 g0) (ak a n)) →
      Ls g k (ratR.add (l 10100) (ratR.mul D (ratR.add (b2 g) (ratR.neg (b2 g0)))))
  | 0, g, hg, h1, _, h3 => by
    have z : b2 g = b2 g0 := ratO.le_antisymm _ _ (ratO.le_trans _ _ _ h3 (R2aAbs.leq ratR ratO _ _ (by
      show ratR.add (b2 g0) (ratR.mul ratR.zero a) = b2 g0
      generalize b2 g0 = y
      lib_ring))) h1
    have f' : Ls g k (l 10100) := by
      unfold Ls at f ⊢
      rw [z]
      exact f
    refine ls_mono g hg k _ _ (StartSmall.le_l _ _ (ratO.mul_nonneg _ _ hD (UVRec.to_sub ratR ratO _ _ h1))) f'
  | n + 1, g, hg, h1, h2, h3 => by
    have b0 : ratO.le (b2 g0) G := ratO.le_trans _ _ _ (StartSmall.le_l _ _ M0) hG
    cases ratO.le_total (b2 g) (ratR.add (b2 g0) a) with
    | inl x => exact S g g0 hg h0 b0 h1 x (l 10100) (ratO.le_refl _) RateLoc.c17 f
    | inr x =>
      obtain ⟨g', hg', y1, e⟩ := ScaleStep.sub_g g a (b2 g0) (b2_nn g0 h0) x
      have y2 : ratO.le (b2 g') (b2 g) := by
        rw [e]
        exact StartSmall.le_l _ _ ha.1
      have y3 := ratO.le_trans _ _ _ y2 h2
      have y4 : ratO.le (b2 g') (ratR.add (b2 g0) (ak a n)) := by
        rw [ak_suc, e] at h3
        refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h3) ?_
        generalize ak a n = q
        generalize b2 g' = y
        generalize b2 g0 = z
        lib_ring
      have r := climb k D a G M g0 hD ha S h0 hG M0 hM f n g' hg' y1 y3 y4
      have w1 : ratO.le (l 10100) (ratR.add (l 10100) (ratR.mul D (ratR.add (b2 g') (ratR.neg (b2 g0))))) :=
        StartSmall.le_l _ _ (ratO.mul_nonneg _ _ hD (UVRec.to_sub ratR ratO _ _ y1))
      have w2 : ratO.le (ratR.add (b2 g') (ratR.neg (b2 g0))) M := by
        refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ y3) ?_
        generalize b2 g' = y
        generalize b2 g0 = z
        lib_ring
      have t := S g g' hg hg' (ratO.le_trans _ _ _ y3 hG) y2 (R2aAbs.leq ratR ratO _ _ e) _ w1 (inside D _ M hD w2 hM) r
      refine ls_mono g hg k _ _ (R2aAbs.leq ratR ratO _ _ ?_) t
      generalize b2 g = v
      generalize b2 g' = y
      generalize b2 g0 = z
      generalize l 10100 = p
      lib_ring

/-- **the bound of the rate gives the step of the size of 1/k** -/
theorem inv_gap (P : PlaqGap) : RateInv := fun G hG => by
  obtain ⟨C, K, C0, S⟩ := P (ratR.add G (rc 0)) (LimLe.add_nn _ _ hG (rc_nn 0))
  have p70 : Pos ratR ratO (l 70) := StartSmall.pos_of (l 70) (l 10000000) (le_dec .z (.l 70) (by decide +kernel)) (le_dec .o (.mul (.l 10000000) (.l 70)) (by decide +kernel))
  obtain ⟨c, hc, e⟩ := part (ratR.add ratR.one C) (l 70) (pos_add _ _ one_pos C0) p70
  have c1 : ratO.le c ratR.one := by
    have o := UVRec.to_sub ratR ratO _ _ (le_dec (.l 70) .o (by decide +kernel))
    change ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (l 70))) at o
    rw [← e] at o
    exact UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ o (ratO.mul_nonneg _ _ C0 hc.1)) (by lib_ring)
  have c2 : ratO.le (ratR.mul C c) (l 70) := by
    rw [← e]
    exact UVRec.of_cert ratR ratO _ _ _ hc.1 (by lib_ring)
  refine ⟨c, K, hc, fun g g' hg hg' hl k hk h1 h2 f => ?_⟩
  change ratO.le (b2 g) (ratR.add (b2 g') (ratR.mul c (rc k))) at h2
  obtain ⟨a, ha, s⟩ := S k hk
  have r0 := rc_nn k
  have M0 := ratO.mul_nonneg _ _ hc.1 r0
  have D0 := ratO.mul_nonneg _ _ C0 (B2Box.cN_nn ratR ratO one_nn (k + 1))
  have hM : ratO.le (ratR.mul (ratR.mul C (cN ratR (k + 1))) (ratR.mul c (rc k))) (l 70) := by
    have q : ratR.mul (ratR.mul C (cN ratR (k + 1))) (ratR.mul c (rc k)) = ratR.mul C c := by
      have m := rc_mul k
      generalize cN ratR (k + 1) = x at m ⊢
      generalize rc k = y at m ⊢
      refine Eq.trans (b := ratR.mul (ratR.mul C c) (ratR.mul x y)) (by lib_ring) ?_
      rw [m]
      lib_ring
    rw [q]
    exact c2
  have hG' : ratO.le (ratR.add (b2 g') (ratR.mul c (rc k))) (ratR.add G (rc 0)) := by
    have m1 := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ c1) r0
    have m2 := UVRec.to_sub ratR ratO _ _ (rc_mono 0 k (Nat.zero_le k))
    refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ (UVRec.to_sub ratR ratO _ _ hl) (LimLe.add_nn _ _ m1 m2)) ?_
    generalize b2 g' = y
    generalize rc k = z
    generalize rc 0 = w
    lib_ring
  obtain ⟨n, hn⟩ := UpperRat.harchQ a (ratR.mul c (rc k)) ha.1 ha.2
  have q : ratO.le (b2 g) (ratR.add (b2 g') (ak a n)) := by
    refine ratO.le_trans _ _ _ h2 (ratO.add_le_add _ _ _ _ (ratO.le_refl _) ?_)
    cases ratO.le_total (ak a n) (ratR.mul c (rc k)) with
    | inl b => exact absurd b hn
    | inr b => exact b
  have w : ratO.le (ratR.add (b2 g) (ratR.neg (b2 g'))) (ratR.mul c (rc k)) := by
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h2) ?_
    generalize b2 g = x
    generalize b2 g' = y
    generalize ratR.mul c (rc k) = z
    lib_ring
  exact ls_mono g hg k _ _ (inside _ _ _ D0 w hM) (climb k _ a _ _ g' D0 ha s hg' hG' M0 hM f n g hg h1 h2 q)

/-- **OneCell from the bound of the rate** -/
theorem one_gap (P : PlaqGap) : OneCell := RateInv.one_inv (inv_gap P)

end PlaqGap

#print axioms PlaqGap.climb
#print axioms PlaqGap.inv_gap
#print axioms PlaqGap.one_gap
