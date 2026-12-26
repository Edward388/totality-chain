/-
  ym/SideLim — T45, CL1-b3, step 4b, route 3, step 3-5b1: one doubling of a side for the partition functions, with the loss written out.
  dd n = 2 n + 1 is the index of twice the number of time steps.
    an_cube    Z(t)³ ≤ Z(t/2)² Z(2t) for all signs, up to vanishing errors
    side_lim   **W(t)³ V(2t) ≤ W(t/2)² W(2t) V(t)²** for two choices W, V of the signs inside the slice
    loss_lim   if W(t/2)² ≤ C W(t) then W(t)² V(2t) ≤ C W(2t) V(t)²
    flux_lim   2 Y(2t) X(t)³ ≤ Y(t)² X(t/2)² X(2t) for the sum X and the difference Y without and with the flux in time
    flux_loss  **if X(t/2)² ≤ 2 K X(t) then Y(2t) X(t)² ≤ K Y(t)² X(2t)**
  The two loss bounds are hypotheses.  Lean 4 core only, no axioms.
-/
import ym.BoxDbl

namespace SideLim

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer SliceFlux SliceTwist LatKer BoxKer TrunProd TrBox TrFlux LimLe GSeq BoxIter SliceIter BoxDbl
open RadMom (ab)
open ExpRat (cfQ)
open TimeLay (pr)
open YMChain (Pos)

/-! ## products of inequalities -/

theorem le_eq (a b : Sq) (h : ∀ m, a m = b m) : Le a b := le_of a b (fun m => R2aAbs.leq ratR ratO _ _ (h m))

theorem nn_ge (x : Q) (h : ratO.le ratR.one x) : ratO.le ratR.zero x := ratO.le_trans _ _ _ one_nn h

section
variable (A B C D : Sq) (bA : Bd A) (bB : Bd B) (bC : Bd C) (bD : Bd D)
  (gA : ∀ m, ratO.le ratR.one (A m)) (gB : ∀ m, ratO.le ratR.one (B m)) (gC : ∀ m, ratO.le ratR.one (C m)) (gD : ∀ m, ratO.le ratR.one (D m))

include bA bB bC gA gB gC in
/-- log-convexity twice -/
theorem cube_lim (h1 : Le (fun m => ratR.mul (B m) (B m)) (fun m => ratR.mul (A m) (C m))) (h2 : Le (fun m => ratR.mul (C m) (C m)) (fun m => ratR.mul (B m) (D m))) :
    Le (fun m => ratR.mul (B m) (ratR.mul (B m) (B m))) (fun m => ratR.mul (ratR.mul (A m) (A m)) (D m)) := by
  have s1 := le_mul _ _ (fun m => ratR.mul (B m) (B m)) (bd_mul _ _ bB bB) (fun m => SphPos.sq0 _) h1
  have s2 := le_mul _ _ (fun m => ratR.mul (A m) (C m)) (bd_mul _ _ bA bC) (fun m => ratO.mul_nonneg _ _ (nn_ge _ (gA m)) (nn_ge _ (gC m))) h1
  have s3 := le_mul _ _ (fun m => ratR.mul (A m) (A m)) (bd_mul _ _ bA bA) (fun m => SphPos.sq0 _) h2
  refine le_cancel _ _ B ratR.one one_pos gB ?_
  refine le_tran _ _ _ (le_eq _ _ (fun m => ?_)) (le_tran _ _ _ s1 (le_tran _ _ _ (le_eq _ _ (fun m => ?_)) (le_tran _ _ _ s2 (le_tran _ _ _ (le_eq _ _ (fun m => ?_)) (le_tran _ _ _ s3 (le_eq _ _ (fun m => ?_)))))))
  all_goals
    try dsimp only
    lib_ring

include bB bD gB gD in
/-- a loss bound passes to the next doubling -/
theorem gen_loss (c : Q) (h : Le (fun m => ratR.mul (B m) (ratR.mul (B m) (B m))) (fun m => ratR.mul (ratR.mul (A m) (A m)) (D m)))
    (k : Le (fun m => ratR.mul (A m) (A m)) (fun m => ratR.mul c (B m))) : Le (fun m => ratR.mul (B m) (B m)) (fun m => ratR.mul c (D m)) := by
  have s := le_mul _ _ D bD (fun m => nn_ge _ (gD m)) k
  refine le_cancel _ _ B ratR.one one_pos gB ?_
  refine le_tran _ _ _ h (le_tran _ _ _ (le_eq _ _ (fun m => ?_)) (le_tran _ _ _ s (le_eq _ _ (fun m => ?_))))
  all_goals
    try dsimp only
    lib_ring

/-- the product of two inequalities between non-negative bounded sequences -/
theorem le_mul2 (a b c d : Sq) (bb : Bd b) (bc : Bd c) (b0 : ∀ m, ratO.le ratR.zero (b m)) (c0 : ∀ m, ratO.le ratR.zero (c m)) (h : Le a b) (k : Le c d) :
    Le (fun m => ratR.mul (a m) (c m)) (fun m => ratR.mul (b m) (d m)) :=
  le_tran _ _ _ (le_eq _ (fun m => ratR.mul (c m) (a m)) (fun _ => ratR.mul_comm _ _))
    (le_tran _ _ _ (le_mul _ _ c bc c0 h) (le_tran _ _ _ (le_eq _ (fun m => ratR.mul (b m) (c m)) (fun _ => ratR.mul_comm _ _)) (le_mul _ _ b bb b0 k)))

end

/-- twice the number of time steps -/
abbrev dd (n : Nat) : Nat := n + n + 1

section
variable (L : Tr) (g : Q) (σ τ : Tr → Nat × Nat → Q) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (hτ : ∀ z p, ab ratR ratO (τ z p) ratR.one)
  (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2)

include hL in
theorem an_ge (n m : Nat) : ratO.le ratR.one (An L g σ (n + 1) m) :=
  zn_low _ ⟨hL.1, hL.2.1, hL.2.2, Nat.succ_lt_succ (Nat.succ_pos _)⟩ _ _ m

include hL in
theorem cn_ge (n m : Nat) : ratO.le ratR.one (Cn L g σ (n + 1) m) :=
  zn_low _ ⟨hL.1, hL.2.1, hL.2.2, Nat.succ_lt_succ (Nat.succ_pos _)⟩ _ _ m

include hg hσ hL in
/-- **Z(t)³ ≤ Z(t/2)² Z(2t)** -/
theorem an_cube (r : Nat) : Le (fun m => ratR.mul (An L g σ (dd (dd r)) m) (ratR.mul (An L g σ (dd (dd r)) m) (An L g σ (dd (dd r)) m)))
    (fun m => ratR.mul (ratR.mul (An L g σ (dd r) m) (An L g σ (dd r) m)) (An L g σ (dd (dd (dd r))) m)) := by
  have a := an_conv L g σ hg hσ r (r + r + r + 2)
  have b := an_conv L g σ hg hσ (r + r + 1) (r + r + 1 + (r + r + 1) + 1)
  rw [show r + (r + r + r + 2) + 1 = r + r + 1 + (r + r + 1) + 1 by lib_nat] at a
  rw [show r + r + 1 + (r + r + 1 + (r + r + 1) + 1) + 1 = r + r + r + 2 + (r + r + r + 2) + 1 by lib_nat] at b
  exact cube_lim _ _ _ _ (an_bd L g σ hg hσ _) (an_bd L g σ hg hσ _) (an_bd L g σ hg hσ _) (an_ge L g σ hL _) (an_ge L g σ hL _) (an_ge L g σ hL _) a b

include hg hσ hτ hL in
/-- **one doubling of a side for the ratio of two choices of the signs inside the slice** -/
theorem side_lim (r : Nat) :
    Le (fun m => ratR.mul (ratR.mul (An L g σ (dd (dd r)) m) (ratR.mul (An L g σ (dd (dd r)) m) (An L g σ (dd (dd r)) m))) (An L g τ (dd (dd (dd r))) m))
      (fun m => ratR.mul (ratR.mul (ratR.mul (An L g σ (dd r) m) (An L g σ (dd r) m)) (An L g σ (dd (dd (dd r))) m)) (ratR.mul (An L g τ (dd (dd r)) m) (An L g τ (dd (dd r)) m))) :=
  le_mul2 _ _ _ _ (bd_mul _ _ (bd_mul _ _ (an_bd L g σ hg hσ _) (an_bd L g σ hg hσ _)) (an_bd L g σ hg hσ _)) (an_bd L g τ hg hτ _)
    (fun m => ratO.mul_nonneg _ _ (SphPos.sq0 _) (nn_ge _ (an_ge L g σ hL _ m))) (fun m => nn_ge _ (an_ge L g τ hL _ m)) (an_cube L g σ hg hσ hL r) (an_dbl L g τ hg hτ (dd r))

/-- the bound of the loss at the time t = 4 (r + 1) -/
def Loss (C : Q) (r : Nat) : Prop := Le (fun m => ratR.mul (An L g σ (dd r) m) (An L g σ (dd r) m)) (fun m => ratR.mul C (An L g σ (dd (dd r)) m))

include hg hσ hL in
/-- the loss does not grow under doubling -/
theorem loss_next (C : Q) (r : Nat) (h : Loss L g σ C r) : Loss L g σ C (dd r) :=
  gen_loss _ _ _ (an_bd L g σ hg hσ _) (an_bd L g σ hg hσ _) (an_ge L g σ hL _) (an_ge L g σ hL _) C (an_cube L g σ hg hσ hL r) h

include hg hσ hτ hL in
/-- **with the loss C the ratio r = W / V satisfies r(t)² ≤ C r(2t)** -/
theorem loss_lim (C : Q) (hC : ratO.le ratR.zero C) (r : Nat) (h : Loss L g σ C r) :
    Le (fun m => ratR.mul (ratR.mul (An L g σ (dd (dd r)) m) (An L g σ (dd (dd r)) m)) (An L g τ (dd (dd (dd r))) m))
      (fun m => ratR.mul (ratR.mul C (An L g σ (dd (dd (dd r))) m)) (ratR.mul (An L g τ (dd (dd r)) m) (An L g τ (dd (dd r)) m))) :=
  le_mul2 _ _ _ _ (bd_mul _ _ (bd_const C) (an_bd L g σ hg hσ _)) (an_bd L g τ hg hτ _)
    (fun m => ratO.mul_nonneg _ _ hC (nn_ge _ (an_ge L g σ hL _ m))) (fun m => nn_ge _ (an_ge L g τ hL _ m)) (loss_next L g σ hg hσ hL C r h) (an_dbl L g τ hg hτ (dd r))

/-! ## the flux in time -/

include hL in
theorem xa_ge (r m : Nat) : ratO.le ratR.one (Xa L g σ r m) := by
  refine ratO.le_trans _ _ _ ?_ (ratO.add_le_add _ _ _ _ (an_ge L g σ hL (r + r) m) (nn_ge _ (cn_ge L g σ hL (r + r) m)))
  exact R2aAbs.leq ratR ratO _ _ (by lib_ring)

theorem prs (r : Nat) (c : Q) : pr (fun _ => c) (r + r + 1 + (r + r + 1) + 1 + 1) = ratR.mul (pr (fun _ => c) (r + r + 1 + 1)) (pr (fun _ => c) (r + r + 1 + 1)) := by
  rw [show r + r + 1 + (r + r + 1) + 1 + 1 = r + r + 1 + 1 + (r + r + 1 + 1) by lib_nat, pr_add]

theorem sc_cube (a x y z : Q) (h : ratO.le (ratR.mul x (ratR.mul x x)) (ratR.mul (ratR.mul y y) z)) :
    ratO.le (ratR.mul (ratR.mul (ratR.mul a a) x) (ratR.mul (ratR.mul (ratR.mul a a) x) (ratR.mul (ratR.mul a a) x)))
      (ratR.mul (ratR.mul (ratR.mul a y) (ratR.mul a y)) (ratR.mul (ratR.mul (ratR.mul a a) (ratR.mul a a)) z)) := by
  have q := LimLe.le_mulr _ _ _ (SphPos.sq0 (ratR.mul a (ratR.mul a a))) h
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ q (R2aAbs.leq ratR ratO _ _ ?_))
  · lib_ring
  · lib_ring

theorem sc_dbl (a y z : Q) (h : ratO.le (ratR.add z z) (ratR.mul y y)) :
    ratO.le (ratR.add (ratR.mul (ratR.mul a a) z) (ratR.mul (ratR.mul a a) z)) (ratR.mul (ratR.mul a y) (ratR.mul a y)) := by
  have q := LimLe.le_mulr _ _ _ (SphPos.sq0 a) h
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ q (R2aAbs.leq ratR ratO _ _ ?_))
  · lib_ring
  · lib_ring

theorem vinv (m : Nat) : Inv (Sl L) (ef L) (Vm L g σ m) := ker_inv _ _ _ g _ _ (ps_lt L σ) (ts_lt L) (ef L) (ef_flat L σ)

include hg hσ in
theorem xa_cube (r : Nat) : Le (fun m => ratR.mul (Xa L g σ (dd r) m) (ratR.mul (Xa L g σ (dd r) m) (Xa L g σ (dd r) m)))
    (fun m => ratR.mul (ratR.mul (Xa L g σ r m) (Xa L g σ r m)) (Xa L g σ (dd (dd r)) m)) := by
  have c := xt_cl L g σ hg hσ
  have b := xa_bd L g σ hg hσ
  refine le_tr (fun m => ratR.mul (xt L g σ (dd r) m) (ratR.mul (xt L g σ (dd r) m) (xt L g σ (dd r) m))) (fun m => ratR.mul (ratR.mul (xt L g σ r m) (xt L g σ r m)) (xt L g σ (dd (dd r)) m)) _ _ (fun m => ?_)
    (mul_cl _ _ _ _ (c _) (mul_cl _ _ _ _ (c _) (c _) (b _) (b _)) (b _) (bd_mul _ _ (b _) (b _))) (mul_cl _ _ _ _ (mul_cl _ _ _ _ (c _) (c _) (b _) (b _)) (c _) (bd_mul _ _ (b _) (b _)) (b _))
  have q := x_cube (Sl L) (Vm L g σ m) (Um L g σ m) (vsy L g σ m) (uk_sy _ _ (ef_su L) _ (vsy L g σ m) (vinv L g σ m)) (uk_uu _ _ (ef_su L) _ (vinv L g σ m)) (uk_uv _ _ (ef_su L) _ (vinv L g σ m)) (box_pos L m g σ) r
  unfold xt
  try dsimp only
  rw [prs (dd r), prs r]
  exact sc_cube _ _ _ _ q

include hg hσ in
theorem ya_dbl (r : Nat) : Le (fun m => ratR.add (Ya L g σ (dd r) m) (Ya L g σ (dd r) m)) (fun m => ratR.mul (Ya L g σ r m) (Ya L g σ r m)) := by
  have c := yt_cl L g σ hg hσ
  have b := ya_bd L g σ hg hσ
  refine le_tr (fun m => ratR.add (yt L g σ (dd r) m) (yt L g σ (dd r) m)) (fun m => ratR.mul (yt L g σ r m) (yt L g σ r m)) _ _ (fun m => ?_)
    (add_cl _ _ _ _ (c _) (c _)) (mul_cl _ _ _ _ (c _) (c _) (b _) (b _))
  have q := y_dbl (Sl L) (Vm L g σ m) (Um L g σ m) (vsy L g σ m) (uk_sy _ _ (ef_su L) _ (vsy L g σ m) (vinv L g σ m)) (uk_uu _ _ (ef_su L) _ (vinv L g σ m)) (uk_uv _ _ (ef_su L) _ (vinv L g σ m)) r
  unfold yt
  try dsimp only
  rw [prs r]
  exact sc_dbl _ _ _ q

include hg hσ hL in
/-- **one doubling of the time side for the two sectors** -/
theorem flux_lim (r : Nat) :
    Le (fun m => ratR.mul (ratR.mul (Xa L g σ (dd r) m) (ratR.mul (Xa L g σ (dd r) m) (Xa L g σ (dd r) m))) (ratR.add (Ya L g σ (dd (dd r)) m) (Ya L g σ (dd (dd r)) m)))
      (fun m => ratR.mul (ratR.mul (ratR.mul (Xa L g σ r m) (Xa L g σ r m)) (Xa L g σ (dd (dd r)) m)) (ratR.mul (Ya L g σ (dd r) m) (Ya L g σ (dd r) m))) := by
  have b := xa_bd L g σ hg hσ
  have p : ∀ r m, ratO.le ratR.zero (Xa L g σ r m) := fun r m => nn_ge _ (xa_ge L g σ hL r m)
  have s := le_mul _ _ (fun m => ratR.mul (Xa L g σ (dd r) m) (ratR.mul (Xa L g σ (dd r) m) (Xa L g σ (dd r) m))) (bd_mul _ _ (b _) (bd_mul _ _ (b _) (b _)))
    (fun m => ratO.mul_nonneg _ _ (p _ m) (SphPos.sq0 _)) (ya_dbl L g σ hg hσ (dd r))
  have t := le_mul _ _ (fun m => ratR.mul (Ya L g σ (dd r) m) (Ya L g σ (dd r) m)) (bd_mul _ _ (ya_bd L g σ hg hσ _) (ya_bd L g σ hg hσ _)) (fun m => SphPos.sq0 _) (xa_cube L g σ hg hσ r)
  exact le_tran _ _ _ s (le_tran _ _ _ (le_eq _ _ (fun m => ratR.mul_comm _ _)) (le_tran _ _ _ t (le_eq _ _ (fun m => ratR.mul_comm _ _))))

/-- the bound of the loss of the sum of the sectors at the time t = 4 (r + 1) -/
def LossX (K : Q) (r : Nat) : Prop := Le (fun m => ratR.mul (Xa L g σ r m) (Xa L g σ r m)) (fun m => ratR.mul (ratR.add K K) (Xa L g σ (dd r) m))

include hg hσ hL in
theorem lossx_next (K : Q) (r : Nat) (h : LossX L g σ K r) : LossX L g σ K (dd r) :=
  gen_loss _ _ _ (xa_bd L g σ hg hσ _) (xa_bd L g σ hg hσ _) (xa_ge L g σ hL _) (xa_ge L g σ hL _) (ratR.add K K) (xa_cube L g σ hg hσ r) h

include hg hσ hL in
/-- **with the loss K the ratio θ = Y / X satisfies θ(2t) ≤ K θ(t)²** -/
theorem flux_loss (K : Q) (r : Nat) (h : LossX L g σ K r) :
    Le (fun m => ratR.mul (ratR.mul (Xa L g σ (dd r) m) (Xa L g σ (dd r) m)) (Ya L g σ (dd (dd r)) m))
      (fun m => ratR.mul (ratR.mul K (Xa L g σ (dd (dd r)) m)) (ratR.mul (Ya L g σ (dd r) m) (Ya L g σ (dd r) m))) := by
  have b := xa_bd L g σ hg hσ
  have s := le_mul _ _ (fun m => ratR.mul (Xa L g σ (dd r) m) (Xa L g σ (dd r) m)) (bd_mul _ _ (b _) (b _)) (fun m => SphPos.sq0 _) (ya_dbl L g σ hg hσ (dd r))
  have t := le_mul _ _ (fun m => ratR.mul (Ya L g σ (dd r) m) (Ya L g σ (dd r) m)) (bd_mul _ _ (ya_bd L g σ hg hσ _) (ya_bd L g σ hg hσ _)) (fun m => SphPos.sq0 _) (lossx_next L g σ hg hσ hL K r h)
  refine le_cancel _ _ (fun _ => ratR.add ratR.one ratR.one) ratR.one one_pos (fun _ => ?_) ?_
  · refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.add_le_add _ _ _ _ (ratO.le_refl ratR.one) one_nn)
    lib_ring
  · refine le_tran _ _ _ (le_eq _ _ (fun m => ?_)) (le_tran _ _ _ s (le_tran _ _ _ (le_eq _ _ (fun m => ?_)) (le_tran _ _ _ t (le_eq _ _ (fun m => ?_)))))
    all_goals
      try dsimp only
      lib_ring

end

end SideLim

#print axioms SideLim.cube_lim
#print axioms SideLim.an_cube
#print axioms SideLim.side_lim
#print axioms SideLim.loss_lim
#print axioms SideLim.xa_cube
#print axioms SideLim.flux_lim
#print axioms SideLim.flux_loss
