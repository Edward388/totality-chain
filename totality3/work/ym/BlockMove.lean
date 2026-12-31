/-
  ym/BlockMove — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47c-3): the constant of the move of the closing links for the
  kernel of a slice.
  The slice has n + j + m links as in ym/HolLoss; rk marks the j closing links.
    off_mv     the path of ym/SliceEnd towards a displacement keeps the links at which the displacement is 1
    one_end    **W^T(p,q)² ≤ κ^T W^T(p, q g) W^T(p, q g⁻¹)** for a small displacement g of the marked links, T = 2 k + 2; κ comes from
               ym/MoveLocal and counts only the marked links and the plaquettes which touch them
    blocks     **D(x)² ≤ κ^(2T) h(x, x g) h(x, x g⁻¹)**, h the sum of the squares of a block with the tree links 1: the first inequality of
               ym/FibMove for the slice
  A step costs about β θ² with a factor which does not depend on the box, so with T steps the scale θ must be of the order (β T)^(-1/2)
  (an estimate, not proved here).  The other two inequalities of ym/FibMove are not proved for the slice.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.HolLoss
import ym.HolMove
import ym.MoveLocal
import ym.FibMove

namespace BlockMove

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SlicePath SliceLoss HalfPath SliceEnd MoveLocal
open SU2Char (cN)
open FlatLoss (join V')
open HolLoss (Wp V0)
open HolMove (kk kk_nn)

/-! ## displacements which are 1 at some links -/

theorem ha_o : ha (qo ratR) = ⟨ratR.zero, ratR.zero, ratR.zero⟩ := by
  unfold ha
  show V3.mk (ratR.mul _ ratR.zero) (ratR.mul _ ratR.zero) (ratR.mul _ ratR.zero) = _
  rw [DetChain.mul_zero]

theorem pt_z (s : Q) : pt ⟨ratR.zero, ratR.zero, ratR.zero⟩ s = qo ratR := by
  obtain ⟨e, _⟩ := HalfPath.di ⟨ratR.zero, ratR.zero, ratR.zero⟩ s
  have n0 : nr ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩ = ratR.zero := by
    dsimp only [nr, dot]
    lib_ring
  have d1 : HalfPath.dn (nr ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩) s = ratR.one := by
    unfold HalfPath.dn
    rw [n0]
    lib_ring
  rw [d1, ratR.one_mul] at e
  unfold pt
  rw [d1, e, n0]
  show H4.mk _ (V3.mk _ _ _) = H4.mk ratR.one (V3.mk ratR.zero ratR.zero ratR.zero)
  congr 1
  · lib_ring
  · dsimp only [sc]
    congr 1 <;> lib_ring

theorem vl_pth (s : Q) : ∀ (n : Nat) (g : Cf ratR n) (l : Nat), vl ratR n g l = qo ratR → vl ratR n (pth n g s) l = qo ratR
  | 0, _, _, _ => rfl
  | _ + 1, g, 0, h => by
    have h' : g.1.1 = qo ratR := h
    show pt (ha g.1.1) s = qo ratR
    rw [h', ha_o, pt_z]
  | n + 1, g, l + 1, h => vl_pth s n g.2 l h

theorem off_mv (n : Nat) (r : Nat → Bool) (θ : Q) (T : Nat) (g : Cf ratR n) (hs : smb θ n g = true) (h : Off n r g) (i : Nat) : Off n r (SliceEnd.mv θ n T g i) := fun l hl => by
  unfold SliceEnd.mv
  rw [hs]
  exact vl_pth _ n g l (h l hl)

theorem off_cj (n v : Nat) (t : Nat → Nat) (r : Nat → Bool) (h : Cf ratR v) (g : Cf ratR n) (o : Off n r g) : Off n r (SliceTK.cj n v t h g) := fun l hl => by
  unfold SliceTK.cj
  rw [vl_mu, vl_mu, vl_iv, o l hl, qm_one]
  exact inv_r ratR _ (vl_un ratR n _ l)

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n) (hP : ∀ p, p ∈ P → Cl n s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b L P (N + d) ≤ E) (hE' : n * (dgr a b L P (N + d) * 2) ≤ E)
variable (r : Nat → Bool) (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir (k + k + 1)) (ir (k + k + 1)))) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct r L) (ct (rp r) P)) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ)) (κ0 : ratO.le ratR.zero κ)

include hL hP a0 b0 hN w0 w11 hq hE hE' θ0 τ0 c0 hτ hc hκ κ0 in
/-- **one end of the power of the slice kernel is moved** -/
theorem one_end (g : Cf ratR n) (o : Off n r g) (hs : smb θ n g = true) (x y : Cf ratR n) :
    ratO.le (ratR.mul (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) x y) (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) x y))
      (ratR.mul (kk ratR κ (k + k + 1)) (ratR.mul (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) x ((cfG ratR n).mu y g))
        (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) x ((cfG ratR n).mu y ((cfG ratR n).iv g))))) := by
  have H := conf w1 l1 E hq n
  have hv := conf w1 l1 E hq v
  have U := wn_one w1 l1 w11 v
  have S := SliceTK.sl n v s t a b L P hL hP (cof (Mx a b L P) (N + d)) (fun _ => ratR.one) 0 (pn_c 0 ratR.one _) (wn w1 n) (ln l1 n) E
    (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) hE) H (wn w1 v) (ln l1 v) E hE' U hv (k + k + 1)
  have X := HolMove.lift ratR ratO (cfG ratR n) (wn w1 n) (ln l1 n) (Ve n a b L P (N + d)) (wn w1 v) (ln l1 v) (ga v n s t) (SliceTK.cj n v t) (SliceTK.tc n v s t) (SliceTK.ci n v t)
    rtQ IntBox.one_nn' (wn_nn w1 w0 n) (wn_nn w1 w0 v) (ve_nn n a b L P a0 b0 (N + d)) κ κ0 S.2.2.1 (k + k + 1) S.1
    (cfG ratR n).on g (fun h i => SliceEnd.mv θ n (k + k + 1) (SliceTK.cj n v t h g) i) (fun h => mv0 θ n _ _) (fun h => by
      rw [Nat.zero_add]
      exact mvT θ n (k + k + 1) _)
    (fun h i x' y' => MoveLocal.step n r a b L P a0 b0 N d hN θ τ c κ θ0 c0 hc hκ _ _
      (mv_two θ τ n _ hτ τ0 _ ((sm_cj θ n v t _ _).trans hs) i)
      (off_mv n r θ _ _ ((sm_cj θ n v t _ _).trans hs) (off_cj n v t r h g o) i) (off_mv n r θ _ _ ((sm_cj θ n v t _ _).trans hs) (off_cj n v t r h g o) (i + 1)) x' y') x y
  rw [(cfG ratR n).iv1, (cfG ratR n).mu1] at X
  exact X
end

/-! ## the closing links -/

/-- the links m, …, m + j − 1 -/
def rk : Nat → Nat → Nat → Bool
  | 0, 0, _ => false
  | 0, _ + 1, 0 => true
  | 0, j + 1, l + 1 => rk 0 j l
  | _ + 1, _, 0 => false
  | m + 1, j, l + 1 => rk m j l

theorem vl_on : ∀ n l, vl ratR n (cfG ratR n).on l = qo ratR
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, l + 1 => vl_on n l

/-- the displacement g of the closing links -/
def gj (n j m : Nat) (g : Cf ratR j) : Cf ratR (n + j + m) := join (n + j) m (cfG ratR m).on (join n j g (cfG ratR n).on)

theorem off0 (n : Nat) : ∀ (j : Nat) (g : Cf ratR j), Off (n + j) (rk 0 j) (join n j g (cfG ratR n).on)
  | 0, _, l, _ => vl_on n l
  | _ + 1, _, 0, h => Bool.noConfusion h
  | j + 1, g, l + 1, h => off0 n j g.2 l h
theorem off_gj (n j : Nat) (g : Cf ratR j) : ∀ m : Nat, Off (n + j + m) (rk m j) (gj n j m g)
  | 0, l, h => off0 n j g l h
  | _ + 1, 0, _ => rfl
  | m + 1, l + 1, h => off_gj n j g m l h

theorem join_mu (n : Nat) : ∀ (j : Nat) (x x' : Cf ratR j) (y y' : Cf ratR n), (cfG ratR (n + j)).mu (join n j x y) (join n j x' y') = join n j ((cfG ratR j).mu x x') ((cfG ratR n).mu y y')
  | 0, _, _, _, _ => rfl
  | j + 1, x, x', y, y' => Prod.ext rfl (join_mu n j x.2 x'.2 y y')
theorem join_iv (n : Nat) : ∀ (j : Nat) (x : Cf ratR j) (y : Cf ratR n), (cfG ratR (n + j)).iv (join n j x y) = join n j ((cfG ratR j).iv x) ((cfG ratR n).iv y)
  | 0, _, _ => rfl
  | j + 1, x, y => Prod.ext rfl (join_iv n j x.2 y)

theorem gj_mu (n j m : Nat) (g x : Cf ratR j) (y : Cf ratR n) :
    (cfG ratR (n + j + m)).mu (join (n + j) m (cfG ratR m).on (join n j x y)) (gj n j m g) = join (n + j) m (cfG ratR m).on (join n j ((cfG ratR j).mu x g) y) := by
  unfold gj
  rw [join_mu, join_mu, (cfG ratR m).mu1, (cfG ratR n).mu1]
theorem gj_iv (n j m : Nat) (g : Cf ratR j) : (cfG ratR (n + j + m)).iv (gj n j m g) = gj n j m ((cfG ratR j).iv g) := by
  unfold gj
  rw [join_iv, join_iv, (cfG ratR m).iv1, (cfG ratR n).iv1]

/-! ## the blocks -/

/-- a double sum of squares -/
theorem hs_two {A : Type} (w : A → Q) (l : List A) (w0 : ∀ z, ratO.le ratR.zero (w z)) (k : Q) (k0 : ratO.le ratR.zero k) (f f1 f2 : A → A → Q)
    (f0 : ∀ x y, ratO.le ratR.zero (f x y)) (f10 : ∀ x y, ratO.le ratR.zero (f1 x y)) (f20 : ∀ x y, ratO.le ratR.zero (f2 x y))
    (h : ∀ x y, ratO.le (ratR.mul (f x y) (f x y)) (ratR.mul k (ratR.mul (f1 x y) (f2 x y)))) :
    ratO.le (ratR.mul (I ratR w l (fun x => I ratR w l (fun y => ratR.mul (f x y) (f x y)))) (I ratR w l (fun x => I ratR w l (fun y => ratR.mul (f x y) (f x y)))))
      (ratR.mul (ratR.mul k k) (ratR.mul (I ratR w l (fun x => I ratR w l (fun y => ratR.mul (f1 x y) (f1 x y)))) (I ratR w l (fun x => I ratR w l (fun y => ratR.mul (f2 x y) (f2 x y)))))) := by
  have sq : ∀ (g : A → A → Q) x, ratO.le ratR.zero (I ratR w l (fun y => ratR.mul (g x y) (g x y))) := fun g x => I_nn ratR ratO w l w0 _ (fun y => TwistGap.sq0 ratR ratO _)
  refine HolMove.cs_r ratR ratO rtQ IntBox.one_nn' (ratR.mul k k) (ratO.mul_nonneg _ _ k0 k0) (fun x => ratR.mul (w x) (I ratR w l (fun y => ratR.mul (f x y) (f x y)))) _ _
    (fun x => ratO.mul_nonneg _ _ (w0 x) (sq f x)) (fun x => ratO.mul_nonneg _ _ (w0 x) (sq f1 x)) (fun x => ratO.mul_nonneg _ _ (w0 x) (sq f2 x)) (fun x => ?_) l
  have i : ratO.le (ratR.mul (I ratR w l (fun y => ratR.mul (f x y) (f x y))) (I ratR w l (fun y => ratR.mul (f x y) (f x y))))
      (ratR.mul (ratR.mul k k) (ratR.mul (I ratR w l (fun y => ratR.mul (f1 x y) (f1 x y))) (I ratR w l (fun y => ratR.mul (f2 x y) (f2 x y))))) :=
    HolMove.hs ratR ratO rtQ IntBox.one_nn' w w0 k k0 (f x) (f1 x) (f2 x) (f0 x) (f10 x) (f20 x) (h x) l
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO (w x)) (to_sub ratR ratO _ _ i)) ?_
  generalize I ratR w l (fun y => ratR.mul (f x y) (f x y)) = p
  generalize I ratR w l (fun y => ratR.mul (f1 x y) (f1 x y)) = p1
  generalize I ratR w l (fun y => ratR.mul (f2 x y) (f2 x y)) = p2
  generalize w x = u
  lib_ring

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b L P (N + d) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + d) * 2) ≤ E)
variable (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir (k + k + 1)) (ir (k + k + 1)))) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct (rk m j) L) (ct (rp (rk m j)) P)) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ)) (κ0 : ratO.le ratR.zero κ)

/-- the sum of the squares of the block between x and x' -/
def hb (x x' : Cf ratR j) : Q := FibLoss.ov ratR (wn w1 n) (ln l1 n) (V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k))) x x'

include hL hP a0 b0 hN w0 w11 hq hE hE' θ0 τ0 c0 hτ hc hκ κ0 in
/-- **the first inequality of ym/FibMove for the slice** -/
theorem blocks (g : Cf ratR j) (hs : smb θ (n + j + m) (gj n j m g) = true) (x : Cf ratR j) :
    ratO.le (ratR.mul (hb v n j m s t a b L P N d w1 l1 k x x) (hb v n j m s t a b L P N d w1 l1 k x x))
      (ratR.mul (ratR.mul (kk ratR κ (k + k + 1)) (kk ratR κ (k + k + 1)))
        (ratR.mul (hb v n j m s t a b L P N d w1 l1 k x ((cfG ratR j).mu x g)) (hb v n j m s t a b L P N d w1 l1 k x ((cfG ratR j).mu x ((cfG ratR j).iv g))))) := by
  have W0 : ∀ p q, ratO.le ratR.zero (Wp v n j m s t a b L P (N + d) w1 l1 k p q) := pow_nn ratR ratO _ _ _ (wn_nn w1 w0 _)
    (fun x y => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 (N + d) _ _)) (k + k + 1)
  refine hs_two (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) (kk ratR κ (k + k + 1)) (kk_nn ratR ratO κ κ0 _)
    (fun y y' => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) (x, y) (x, y'))
    (fun y y' => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) (x, y) ((cfG ratR j).mu x g, y'))
    (fun y y' => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) (x, y) ((cfG ratR j).mu x ((cfG ratR j).iv g), y'))
    (fun _ _ => W0 _ _) (fun _ _ => W0 _ _) (fun _ _ => W0 _ _) (fun y y' => ?_)
  have e := one_end (n + j + m) v s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' (rk m j) θ τ c κ θ0 τ0 c0 hτ hc hκ κ0 (gj n j m g) (off_gj n j g m) hs
    (join (n + j) m (cfG ratR m).on (join n j x y)) (join (n + j) m (cfG ratR m).on (join n j x y'))
  rw [gj_iv, gj_mu, gj_mu] at e
  exact e
end

end BlockMove

#print axioms BlockMove.pt_z
#print axioms BlockMove.off_mv
#print axioms BlockMove.one_end
#print axioms BlockMove.off_gj
#print axioms BlockMove.blocks
