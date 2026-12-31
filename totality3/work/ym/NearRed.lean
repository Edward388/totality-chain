/-
  ym/NearRed — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-4): the open statement GoodTr.SmallGood for the slice of
  a cube is needed only at the values x of the three holonomies which nearly commute.
  M is the number of ym/XComm, s > 0 with 2 (d + 1) ≤ b s.
    all_big    if (M² + 1) s ≤ 4 |x_μ × x_ν|² for one pair, every configuration of the block at x is cut off
    ts_zero    then the trace of the small fields at x is 0
    SmallNear  SmallGood at the x with 4 |x_μ × x_ν|² ≤ (M² + 1) s for all pairs: **open**
    small_good **SmallNear gives GoodTr.SmallGood**
  The order of the rationals is used through its totality only.  Lean 4 core only, no axioms.
-/
import ym.XComm
import ym.GoodTr

namespace NearRed

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PushPoly PolyLoss GaugeAct
open TwistGap hiding cs
open TrunStep SliceLoss
open SU2Char (cN)
open BoxKer (cu)
open SliceTree (sL tL Lb Pb)

theorem gap (n : Nat) (s A : Q) (s0 : ratO.le ratR.zero s) (sn : s ≠ ratR.zero) (h1 : ratO.le (ratR.mul (cN ratR (n + 1)) s) A) (h2 : ratO.le A (ratR.mul (cN ratR n) s)) : False :=
  sn (ratO.le_antisymm _ _ (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (ratO.le_trans _ _ _ h1 h2)) (by
    show ratR.add ratR.zero (ratR.neg s) = ratR.add (ratR.mul (cN ratR n) s) (ratR.neg (ratR.mul (ratR.add ratR.one (cN ratR n)) s))
    generalize cN ratR n = z
    lib_ring)) s0)

theorem dich1 (f : Nat → Q) (B : Q) : (∀ k, k < 3 → ratO.le (f k) B) ∨ (∃ k, k < 3 ∧ ratO.le B (f k)) := by
  cases ratO.le_total (f 0) B with
  | inr h => exact Or.inr ⟨0, by decide, h⟩
  | inl h0 =>
    cases ratO.le_total (f 1) B with
    | inr h => exact Or.inr ⟨1, by decide, h⟩
    | inl h1 =>
      cases ratO.le_total (f 2) B with
      | inr h => exact Or.inr ⟨2, by decide, h⟩
      | inl h2 => exact Or.inl (SliceTree.lt3 _ h0 h1 h2)

theorem dich (A : Nat → Nat → Q) (B : Q) : (∀ μ ν, μ < 3 → ν < 3 → ratO.le (A μ ν) B) ∨ (∃ μ ν, μ < 3 ∧ ν < 3 ∧ ratO.le B (A μ ν)) := by
  have r := fun μ => dich1 (A μ) B
  cases r 0 with
  | inr h =>
    obtain ⟨ν, p, e⟩ := h
    exact Or.inr ⟨0, ν, by decide, p, e⟩
  | inl h0 =>
    cases r 1 with
    | inr h =>
      obtain ⟨ν, p, e⟩ := h
      exact Or.inr ⟨1, ν, by decide, p, e⟩
    | inl h1 =>
      cases r 2 with
      | inr h =>
        obtain ⟨ν, p, e⟩ := h
        exact Or.inr ⟨2, ν, by decide, p, e⟩
      | inl h2 => exact Or.inl (fun μ ν hμ hν => SliceTree.lt3 (fun μ => ∀ ν, ν < 3 → ratO.le (A μ ν) B) h0 h1 h2 μ hμ ν hν)

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (a b s : Q) (b0 : ratO.le ratR.zero b) (bn : b ≠ ratR.zero) (s0 : ratO.le ratR.zero s) (sn : s ≠ ratR.zero)
  (N d : Nat) (hs : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul b s))
  (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (k : Nat)

include hV b0 bn s0 sn hs in
/-- **far from commuting values: every configuration of the block is cut off** -/
theorem all_big (x : Cf ratR 3) (μ ν : Nat) (hμ : μ < 3) (hν : ν < 3)
    (hf : ratO.le (ratR.mul (cN ratR (((q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + 8 * ((q + 1) * (q + 1)) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1)))) * ((q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + 8 * ((q + 1) * (q + 1)) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1)))) + 1)) s) (ratR.mul (cN ratR 4) (nr ratR (cr ratR (vl ratR 3 x μ).v (vl ratR 3 x ν).v)))) (y : Cf ratR (m + m)) :
    SliceCut.big (m + m + 3 + m) b (Pb (cu (q + 1)) m) d (SliceCut.pt3 (m + m) 3 m x y) = true := by
  cases e : SliceCut.big (m + m + 3 + m) b (Pb (cu (q + 1)) m) d (SliceCut.pt3 (m + m) 3 m x y) with
  | true => rfl
  | false => exact (gap _ s _ s0 sn hf (XComm.blk q m hV b s b0 bn s0 d hs x y e μ ν hμ hν)).elim

/-- the trace of the small fields of a block all of whose configurations are cut off -/
theorem ts_zero (x : Cf ratR 3) (h0 : ∀ y, (SliceCut.sg (m + m + 3 + m) b (Pb (cu (q + 1)) m) d (SliceCut.pt3 (m + m) 3 m x y)) = ratR.zero) : SliceCut.ts (m + 1) (m + m) 3 m (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) a b (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m) N d w1 l1 k x = ratR.zero := by
  have zm : ∀ p : Q, ratR.mul ratR.zero p = ratR.zero := fun p => by lib_ring
  unfold SliceCut.ts LargeCut.tr
  rw [LargeCut.ws_I]
  refine (I_cg ratR _ _ _ (fun _ => ratR.mul ratR.zero ratR.one) (fun y => ?_)).trans ((I_c ratR _ _ ratR.zero (fun _ => ratR.one)).trans (zm _))
  have e := h0 y
  show ratR.mul (SliceCut.sg (m + m + 3 + m) b (Pb (cu (q + 1)) m) d (SliceCut.pt3 (m + m) 3 m x y)) _ = ratR.mul ratR.zero ratR.one
  rw [e, zm, zm]

include w0 in
theorem ds_nn (x : Cf ratR 3) : ratO.le ratR.zero (SliceCut.ds (m + 1) (m + m) 3 m (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) a b (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m) N d w1 l1 k x) := by
  have W : ∀ z : Cf ratR (m + m), ratO.le ratR.zero (LargeCut.ws ratR (wn w1 (m + m)) (fun y => (SliceCut.sg (m + m + 3 + m) b (Pb (cu (q + 1)) m) d (SliceCut.pt3 (m + m) 3 m x y))) z) := fun z =>
    ratO.mul_nonneg _ _ (SliceCut.sg0 _ _ _ _ _) (wn_nn w1 w0 _ z)
  unfold SliceCut.ds LargeCut.sq
  exact I_nn ratR ratO _ _ W _ (fun y => I_nn ratR ratO _ _ W _ (fun y' => SphPos.sq0 _))

/-- **the loss of the small fields at the good values which nearly commute (open)** -/
def SmallNear (δ c : Q) : Prop := ∀ x, GoodTr.gs (m + 1) (m + m) 3 m (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) a b (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m) N d w1 l1 k δ x = true →
  (∀ μ ν, μ < 3 → ν < 3 → ratO.le (ratR.mul (cN ratR 4) (nr ratR (cr ratR (vl ratR 3 x μ).v (vl ratR 3 x ν).v))) (ratR.mul (cN ratR (((q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + 8 * ((q + 1) * (q + 1)) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1)))) * ((q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + 8 * ((q + 1) * (q + 1)) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1)))) + 1)) s)) →
  ratO.le (ratR.mul (SliceCut.ts (m + 1) (m + m) 3 m (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) a b (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m) N d w1 l1 k x) (SliceCut.ts (m + 1) (m + m) 3 m (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) a b (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m) N d w1 l1 k x)) (ratR.mul c (SliceCut.ds (m + 1) (m + m) 3 m (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) a b (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m) N d w1 l1 k x))

include hV b0 bn s0 sn hs w0 in
/-- **the values which do not nearly commute carry no small fields** -/
theorem small_good (δ c : Q) (c0 : ratO.le ratR.zero c) (G : SmallNear q m a b s N d w1 l1 k δ c) : GoodTr.SmallGood (m + 1) (m + m) 3 m (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) a b (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m) N d w1 l1 k δ c := fun x hx => by
  show ratO.le (ratR.mul (SliceCut.ts (m + 1) (m + m) 3 m (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) a b (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m) N d w1 l1 k x) (SliceCut.ts (m + 1) (m + m) 3 m (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) a b (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m) N d w1 l1 k x)) (ratR.mul c (SliceCut.ds (m + 1) (m + m) 3 m (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) a b (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m) N d w1 l1 k x))
  cases dich (fun μ ν => (ratR.mul (cN ratR 4) (nr ratR (cr ratR (vl ratR 3 x μ).v (vl ratR 3 x ν).v)))) (ratR.mul (cN ratR (((q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + 8 * ((q + 1) * (q + 1)) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1)))) * ((q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + 8 * ((q + 1) * (q + 1)) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1)))) + 1)) s) with
  | inl h => exact G x hx h
  | inr h =>
    obtain ⟨μ, ν, hμ, hν, hf⟩ := h
    have z := ts_zero q m a b N d w1 l1 k x (fun y => by
      have e := all_big q m hV b s b0 bn s0 sn d hs x μ ν hμ hν hf y
      unfold SliceCut.sg
      rw [e]
      rfl)
    rw [z]
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.mul_nonneg _ _ c0 (ds_nn q m a b N d w1 l1 w0 k x))
    show ratR.mul ratR.zero ratR.zero = ratR.zero
    lib_ring
end

end NearRed

#print axioms NearRed.all_big
#print axioms NearRed.ts_zero
#print axioms NearRed.small_good
