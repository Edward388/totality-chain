/-
  ym/HolMean — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47j): the loss of a slice when the condition on the blocks
  holds only at the good values of the holonomies.
  gd marks the good values, t(x) is the trace of the block at x, C = (48 (M+8)³)^j.
    flat      the loss with a weight on j links (ym/FlatLoss) when the condition holds at pairs of good values and the bad ones carry at most
              δ of the trace, 4 C δ ≤ 1: the constant is doubled
    hol       the same after the gauge fixing (ym/HolLoss)
    GoodHol   t(x)² ≤ c₀ D(x) at the good values: **open**
    BadTr     Σ over the bad values of t ≤ δ Σ t: **open**
    slice     **(tr W^T)² ≤ 16 C₀ C Σ Σ W^T(p,q)² from GoodHol and BadTr**, with the numbers of ym/BlockPick
  This replaces BlockFib.OneHol, which asks the first inequality at every value.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BlockPick
import ym.FibMean

namespace HolMean

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PushPoly PolyLoss GaugeAct
open CellMean (pk)
open BoxLoss (Cw)
open WeightLow (mu1)
open FibLoss (dg ov tr_e hs_e)
open FarWeight (B B_pn)
open FlatLoss (join V' I_join pn_dg I_two)
open HolLoss (V0 Wp pn_joiny)
open GaugeFix (Tree)
open TrunStep SliceLoss
open SU2Char (cN)

/-- the weight of the good values -/
def gg {A : Type} (gd : A → Bool) (x : A) : Q := cond (gd x) ratR.one ratR.zero
theorem gg1 {A : Type} (gd : A → Bool) (x : A) : ratO.le (gg gd x) ratR.one := by
  unfold gg
  cases gd x with
  | true => exact ratO.le_refl _
  | false => exact one_nn

section
variable (w : Un ratR → Q) (l : List (Un ratR))
variable (n j : Nat) (V : Cf ratR (n + j) → Cf ratR (n + j) → Q) (gd : Cf ratR j → Bool) (δ : Q)
/-- the condition at pairs of good values -/
def GFib (M : Nat) (c : Q) : Prop := ∀ x x', gd x = true → gd x' = true →
  ratO.le (ratR.mul (B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x'))) (ratR.mul (dg ratR (wn w n) (ln l n) (V' n j V) x) (dg ratR (wn w n) (ln l n) (V' n j V) x')))
    (ratR.mul (ratR.mul c (pk (CellPick.pkM (M + 7)) j)) (ov ratR (wn w n) (ln l n) (V' n j V) x x'))
/-- the part of the bad values -/
def Bad : Prop := ratO.le (I ratR (wn w j) (ln l j) (fun x => ratR.mul (ratR.add ratR.one (ratR.neg (gg gd x))) (dg ratR (wn w n) (ln l n) (V' n j V) x)))
  (ratR.mul δ (I ratR (wn w j) (ln l j) (dg ratR (wn w n) (ln l n) (V' n j V))))

variable (D : Nat) (w1 : sm ratR w l = ratR.one) (w0 : ∀ u, ratO.le ratR.zero (w u))
  (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (hx : ChiExp.Exa w l D)
  (M E : Nat) (hD : (M + 2) + 3 * E + 9 ≤ D) (a : Nat) (hE : a + a ≤ E) (hE' : M + 11 + (a + a) ≤ E)
  (δ0 : ratO.le ratR.zero δ) (hδ : ratO.le (ratR.mul (ratR.mul (cN ratR 4) (pk (Cw M) j)) δ) ratR.one)

include w1 w0 hq hx hD hE hE' δ0 hδ in
/-- **the loss with a weight on j links, good values only** -/
theorem flat (c : Q) (c0 : ratO.le ratR.zero c) (hV : PN a (n + j) (fun p => V p p)) (V00 : ∀ p, ratO.le ratR.zero (V p p))
    (F : GFib w l n j V gd M c) (hB : Bad w l n j V gd δ) :
    ratO.le (ratR.mul (I ratR (wn w (n + j)) (ln l (n + j)) (fun p => V p p)) (I ratR (wn w (n + j)) (ln l (n + j)) (fun p => V p p)))
      (ratR.mul (ratR.mul (ratR.add c c) (pk (Cw M) j)) (I ratR (wn w (n + j)) (ln l (n + j)) (fun p => I ratR (wn w (n + j)) (ln l (n + j)) (fun q => ratR.mul (V p q) (V p q))))) := by
  have dP := pn_dg w l n j V a hV
  have lo := WeightLow.low2 w l D w1 w0 hq hx M E hD a hE j 0 _ dP
  have ED : E ≤ D := Nat.le_trans (by lib_nat_le) hD
  have cf := conf w l D hq j
  have sa := same ratR (cfG ratR j) (asC j) (wn w j) (ln l j) (B M j 0) (dg ratR (wn w n) (ln l n) (V' n j V)) (fun z => (cf _ (pn_le _ D (Nat.le_trans (Nat.le_trans (by lib_nat_le) hE') ED) j _
    (pn_mu ((M + 11) * 1) a j _ _ (pn_cmp (M + 11) 1 j _ _ (cm_mu 1 0 j _ _ (cm_id j) (cm_c 0 j _)) (B_pn M j 0)) (pn_cs a j _ _ dP)))).1)
  rw [← sa] at lo
  have H00 : ∀ x x', ratO.le ratR.zero (ov ratR (wn w n) (ln l n) (V' n j V) x x') := fun x x' =>
    I_nn ratR ratO _ _ (wn_nn w w0 n) _ (fun y => I_nn ratR ratO _ _ (wn_nn w w0 n) _ (fun y' => TwistGap.sq0 ratR ratO _))
  have X0 := BlockFib.pk_nn M j
  have up := FibMean.loss ratR ratO (wn w j) (ln l j) (wn_nn w w0 j) (gg gd) (fun x x' => B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x'))) (gg1 gd)
    (pk (CellPick.pkM (M + 7)) j) (ratR.mul c (pk (CellPick.pkM (M + 7)) j)) (pk (mu1 w l M) j) δ X0 (fun x x' => FarWeight.B_nn M j 0 _) (fun x x' => BlockFib.B_pk M j 0 _)
    (wn w n) (ln l n) (V' n j V) (wn_nn w w0 n) (fun p => V00 _) (fun x x' => by
      have r0 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ c0 X0) (H00 x x')
      unfold gg
      cases e : gd x with
      | false =>
        refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) r0
        generalize cond (gd x') ratR.one ratR.zero = y
        show ratR.mul (ratR.mul ratR.zero y) _ = _
        lib_ring
      | true =>
        cases e' : gd x' with
        | false =>
          refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) r0
          show ratR.mul (ratR.mul ratR.one ratR.zero) _ = _
          lib_ring
        | true =>
          refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (F x x' e e')
          show ratR.mul (ratR.mul ratR.one ratR.one) _ = _
          rw [ratR.one_mul, ratR.one_mul]) hB lo
  have t1 : I ratR (ww ratR (wn w j) (wn w n)) (px (ln l n) (ln l j)) (fun p => V' n j V p p) = I ratR (wn w (n + j)) (ln l (n + j)) (fun p => V p p) :=
    (I_two w l n j (fun p => V p p)).symm
  have t2 : I ratR (ww ratR (wn w j) (wn w n)) (px (ln l n) (ln l j)) (fun p => I ratR (ww ratR (wn w j) (wn w n)) (px (ln l n) (ln l j)) (fun q => ratR.mul (V' n j V p q) (V' n j V p q))) =
      I ratR (wn w (n + j)) (ln l (n + j)) (fun p => I ratR (wn w (n + j)) (ln l (n + j)) (fun q => ratR.mul (V p q) (V p q))) := by
    refine Eq.trans ?_ (I_two w l n j _).symm
    exact I_cg ratR _ _ _ _ (fun p => (I_two w l n j (fun q => ratR.mul (V (join n j p.1 p.2) q) (V (join n j p.1 p.2) q))).symm)
  rw [t1, t2] at up
  have H0 : ratO.le ratR.zero (I ratR (wn w (n + j)) (ln l (n + j)) (fun p => I ratR (wn w (n + j)) (ln l (n + j)) (fun q => ratR.mul (V p q) (V p q)))) :=
    I_nn ratR ratO _ _ (wn_nn w w0 _) _ (fun p => I_nn ratR ratO _ _ (wn_nn w w0 _) _ (fun q => TwistGap.sq0 ratR ratO _))
  have hM : M + 7 + 4 ≤ D := Nat.le_trans (Nat.le_trans (by lib_nat_le) (Nat.add_le_add_right (Nat.le_add_right (M + 2) (3 * E)) 9)) hD
  have pp : ratO.le ratR.zero (CellPick.pkM (M + 7)) := ratO.le_trans _ _ _ (CellPick.be_nn (M + 7) (unG ratR).on) (CellPick.be_pk (M + 7) _)
  have r := BoxLoss.pk_mo _ _ pp (BoxLoss.rat w l D hx M hM) j
  rw [BoxLoss.pk_mul] at r
  have m := BoxLoss.pk_p _ (BoxLoss.mu_pos w l D w0 hx M hM) j
  refine ratO.pos_cancel _ _ (pk (mu1 w l M) j) m.1 m.2 ?_
  have e4 : cN ratR 4 = ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one) := by
    show ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) = _
    lib_ring
  rw [e4] at hδ
  generalize I ratR (wn w (n + j)) (ln l (n + j)) (fun p => V p p) = x1 at *
  generalize I ratR (wn w (n + j)) (ln l (n + j)) (fun p => I ratR (wn w (n + j)) (ln l (n + j)) (fun q => ratR.mul (V p q) (V p q))) = x2 at *
  generalize pk (mu1 w l M) j = x4 at *
  generalize pk (Cw M) j = x5 at *
  generalize pk (CellPick.pkM (M + 7)) j = x6 at *
  have q1 := TwistGap.sq0 ratR ratO x1
  have s1 := nn_add ratR ratO _ _ (to_sub ratR ratO _ _ up) (to_sub ratR ratO _ _ up)
  have s2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ c0 c0) H0) (to_sub ratR ratO _ _ r)
  have s3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ δ0 q1) (to_sub ratR ratO _ _ r)
  have s4 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ m.1 q1) (to_sub ratR ratO _ _ hδ)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s1 s2) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s3 s3) (nn_add ratR ratO _ _ s3 s3)) s4)) ?_
  lib_ring
end

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (w1 : sm ratR w l = ratR.one) (w0 : ∀ u, ratO.le ratR.zero (w u))
  (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (hx : ChiExp.Exa w l D)
  (M E : Nat) (hD : (M + 2) + 3 * E + 9 ≤ D) (a : Nat) (hE : a + a + (a + a) ≤ E) (hE' : M + 11 + (a + a + (a + a)) ≤ E)
variable (v n j m : Nat) (s t : Nat → Nat) (T : Tree v m s t) (gd : Cf ratR j → Bool) (δ : Q)
  (δ0 : ratO.le ratR.zero δ) (hδ : ratO.le (ratR.mul (ratR.mul (cN ratR 4) (pk (Cw M) j)) δ) ratR.one)

include w1 w0 hq hx hD hE hE' T δ0 hδ in
/-- **the assembly, good values only** -/
theorem hol (V : Cf ratR (n + j + m) → Cf ratR (n + j + m) → Q) (hV : TK a (n + j + m) V) (V00 : ∀ p, ratO.le ratR.zero (V p p))
    (H1 : ∀ h x y, V (ga v (n + j + m) s t h x) y = V x y) (H2 : ∀ h x y, V x (ga v (n + j + m) s t h y) = V x y) (c : Q) (c0 : ratO.le ratR.zero c)
    (F : GFib w l n j (V0 (n + j) m V) gd M c) (hB : Bad w l n j (V0 (n + j) m V) gd δ) :
    ratO.le (ratR.mul (I ratR (wn w (n + j + m)) (ln l (n + j + m)) (fun p => V p p)) (I ratR (wn w (n + j + m)) (ln l (n + j + m)) (fun p => V p p)))
      (ratR.mul (ratR.mul (ratR.add c c) (pk (Cw M) j)) (I ratR (wn w (n + j + m)) (ln l (n + j + m)) (fun p => I ratR (wn w (n + j + m)) (ln l (n + j + m)) (fun q => ratR.mul (V p q) (V p q))))) := by
  have ED : a + a ≤ D := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hE) (Nat.le_trans (by lib_nat_le) hD)
  have dV := tk_d a (n + j + m) V hV
  have t1 := GaugeFix.fix v w l w1 D hq (n + j) m s t (fun p => V p p) T (pn_le (a + a) D ED _ _ dV) (fun h z => (H1 h z _).trans (H2 h z z))
  have t2 := GaugeFix.fix2 v w l w1 D hq (n + j) m s t T (fun p q => ratR.mul (V p q) (V p q))
    (fun y => pn_le (a + a) D ED _ _ (pn_mu a a _ _ _ (tk_x a _ V y hV) (tk_x a _ V y hV)))
    (fun x => pn_le (a + a) D ED _ _ (pn_mu a a _ _ _ (tk_y a _ V x hV) (tk_y a _ V x hV)))
    (fun h x y => by rw [H1]) (fun h x y => by rw [H2])
  rw [t1, t2]
  exact flat w l n j (V0 (n + j) m V) gd δ D w1 w0 hq hx M E hD (a + a) hE hE' δ0 hδ c c0 (pn_joiny (a + a) (n + j) m _ (fun p => V p p) dV) (fun p => V00 _) F hB
end

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k M : Nat)
variable (gd : Cf ratR j → Bool) (δ : Q)
variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
  (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 D)
  (hE : M + 11 + 12 * dgr a b L P N ≤ E) (hE' : (n + j + m) * (dgr a b L P N * 2) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ D) (T : Tree v m s t)
  (δ0 : ratO.le ratR.zero δ) (hδ : ratO.le (ratR.mul (ratR.mul (cN ratR 4) (pk (Cw M) j)) δ) ratR.one)

include hL hP a0 b0 w0 w11 hq hx hE hE' hD T δ0 hδ in
/-- the slice from the condition at pairs of good values -/
theorem slice1 (c : Q) (c0 : ratO.le ratR.zero c) (F : GFib w1 l1 n j (V0 (n + j) m (Wp v n j m s t a b L P N w1 l1 k)) gd M c)
    (hB : Bad w1 l1 n j (V0 (n + j) m (Wp v n j m s t a b L P N w1 l1 k)) gd δ) :
    ratO.le (ratR.mul (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P N w1 l1 k p p)) (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P N w1 l1 k p p)))
      (ratR.mul (ratR.mul (ratR.add c c) (pk (Cw M) j)) (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun q =>
        ratR.mul (Wp v n j m s t a b L P N w1 l1 k p q) (Wp v n j m s t a b L P N w1 l1 k p q))))) := by
  have ED : E ≤ D := Nat.le_trans (by lib_nat_le) hD
  have hqE : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f := fun f hf => hq f (pd_le E D ED f hf)
  have H := conf w1 l1 E hqE (n + j + m)
  have Hv := conf w1 l1 E hqE v
  have U := wn_one w1 l1 w11 v
  have h12 : 12 * dgr a b L P N ≤ E := Nat.le_trans (Nat.le_add_left _ _) hE
  have tV : TK (dgr a b L P N) (n + j + m) (Wp v n j m s t a b L P N w1 l1 k) :=
    tk_pow (n + j + m) (wn w1 (n + j + m)) (ln l1 (n + j + m)) (dgr a b L P N) _
      (SliceTK.tk_W (n + j + m) v s t _ _ (SliceTK.tk_po (n + j + m) 4 _ (SliceTK.tk_ax (n + j + m) a b L P) (cof (Mx a b L P) N)) (wn w1 v) (ln l1 v)) (k + k + 1)
  have S := SliceTK.sl (n + j + m) v s t a b L P hL hP (cof (Mx a b L P) N) (fun _ => ratR.one) 0 (pn_c 0 ratR.one _) (wn w1 (n + j + m)) (ln l1 (n + j + m)) E
    (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) h12) H (wn w1 v) (ln l1 v) E hE' U Hv (k + k + 1)
  have H2 : ∀ h x y, Wp v n j m s t a b L P N w1 l1 k x (ga v (n + j + m) s t h y) = Wp v n j m s t a b L P N w1 l1 k x y := S.2.1
  have sy : ∀ x y, Wp v n j m s t a b L P N w1 l1 k x y = Wp v n j m s t a b L P N w1 l1 k y x :=
    (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 N w1 l1 w0 w11 E hqE h12 hE' (k + k + 1)).1
  have H1 : ∀ h x y, Wp v n j m s t a b L P N w1 l1 k (ga v (n + j + m) s t h x) y = Wp v n j m s t a b L P N w1 l1 k x y := fun h x y =>
    (sy _ _).trans ((H2 h y x).trans (sy _ _))
  have W00 : ∀ p, ratO.le ratR.zero (Wp v n j m s t a b L P N w1 l1 k p p) := fun p => pow_nn ratR ratO _ _ _ (wn_nn w1 w0 _)
    (fun x y => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 N _ _)) (k + k + 1) p p
  exact hol w1 l1 D w11 w0 hq hx M E hD (dgr a b L P N) (Nat.le_trans (by lib_nat_le) h12) (Nat.le_trans (by lib_nat_le) hE) v n j m s t T gd δ δ0 hδ _ tV W00 H1 H2 c c0 F hB
end

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k : Nat)
variable (gd : Cf ratR j → Bool)

/-- **the loss at a good value of the holonomies (open)** -/
def GoodHol (C0 : Q) : Prop := ∀ x, gd x = true →
  ratO.le (ratR.mul (BlockFib.tb v n j m s t a b L P N d w1 l1 k x) (BlockFib.tb v n j m s t a b L P N d w1 l1 k x)) (ratR.mul C0 (BlockMove.hb v n j m s t a b L P N d w1 l1 k x x))
/-- **the bad values carry a small part of the trace (open)** -/
def BadTr (δ : Q) : Prop := Bad w1 l1 n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) gd δ

variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 D)
variable (lam e Q' M : Nat) (hE : M + 11 + 12 * dgr a b L P (N + d) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + d) * 2) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ D) (T : Tree v m s t)
  (hlam : ratO.le (ExpGain.ex (N + d) (ratR.add (Mx a b L P) (Mx a b L P))) (SemiConv.pw ratR BlockPick.tw lam))
  (he : lam * (k + k + 1 + 1 + (k + k + 1 + 1)) ≤ 2 ^ e) (he1 : 2 ≤ 2 ^ e) (hd1 : 0 < d) (hd : 8 * ((k + k + 1 + 1) * 2 ^ e) ≤ 2 ^ d) (hQ1 : 0 < Q')
  (hQ : ratO.le (ratR.mul (cN ratR (16 * ((k + k + 1 + 1) * 2 ^ e))) (BlockPick.Sc a b (MoveLocal.ct (BlockMove.rk m j) L) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m j)) P))) (cN ratR (Q' * Q')))
  (hM : M + 7 = 4 * (Q' * Q') * 2 ^ e)
  (δ : Q) (δ0 : ratO.le ratR.zero δ) (hδ : ratO.le (ratR.mul (ratR.mul (cN ratR 4) (pk (Cw M) j)) δ) ratR.one)

include hL hP a0 b0 hN w0 w11 hq hx hE hE' hD T hlam he he1 hd1 hd hQ1 hQ hM δ0 hδ in
/-- **the loss of the slice from the good values of the holonomies** -/
theorem slice (C0 : Q) (hC0 : ratO.le ratR.one C0) (G : GoodHol v n j m s t a b L P N d w1 l1 k gd C0) (hB : BadTr v n j m s t a b L P N d w1 l1 k gd δ) :
    ratO.le (ratR.mul (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P (N + d) w1 l1 k p p)) (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P (N + d) w1 l1 k p p)))
      (ratR.mul (ratR.mul (ratR.add (ratR.mul C0 (ratR.mul (ratR.mul BlockPick.tw BlockPick.tw) BlockPick.tw)) (ratR.mul C0 (ratR.mul (ratR.mul BlockPick.tw BlockPick.tw) BlockPick.tw))) (pk (Cw M) j))
        (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun q =>
          ratR.mul (Wp v n j m s t a b L P (N + d) w1 l1 k p q) (Wp v n j m s t a b L P (N + d) w1 l1 k p q))))) := by
  have ED : E ≤ D := Nat.le_trans (by lib_nat_le) hD
  have hqE : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f := fun f hf => hq f (pd_le E D ED f hf)
  have h12 : 12 * dgr a b L P (N + d) ≤ E := Nat.le_trans (Nat.le_add_left _ _) hE
  have t0 := BlockPick.nn1 _ BlockPick.tw1
  exact slice1 v n j m s t a b L P (N + d) w1 l1 k M gd δ hL hP a0 b0 w0 w11 E D hq hx hE hE' hD T δ0 hδ _
    (ratO.mul_nonneg _ _ (BlockPick.nn1 _ hC0) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 t0) t0))
    (fun x x' e1 e2 => BlockPick.pair v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hqE k h12 hE' lam e Q' M hlam he he1 hd1 hd hQ1 hQ hM C0 hC0 x x' (G x e1) (G x' e2)) hB
end

end HolMean

#print axioms HolMean.flat
#print axioms HolMean.hol
#print axioms HolMean.slice1
#print axioms HolMean.slice
