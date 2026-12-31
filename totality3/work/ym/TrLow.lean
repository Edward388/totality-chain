/-
  ym/TrLow — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47l-2): the whole trace S of ym/GoodTr is the trace of the
  power W^T of the kernel of the slice, and is bounded below by a trial vector.
    gen      the same for every gauge invariant polynomial kernel
    st_tr    **S = Σ_p W^T(p,p)** (the tree links are integrated out, ym/GaugeFix)
    low      **S ≥ (Σ_p Σ_q u(p) W(p,q) u(q))^T** for T = 2^(J+1) and every u ≥ 0 with Σ u² ≤ 1
  W is the kernel after the average over the time links.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GoodTr
import ym.FormPow

namespace TrLow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PushPoly PolyLoss GaugeAct
open FibLoss (tr_e)
open FlatLoss (V' I_two)
open HolLoss (V0 Wp)
open GaugeFix (Tree)
open TrunStep SliceLoss
open SU2Char (cN)

section
variable (v n j m : Nat) (s t : Nat → Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w11 : sm ratR w1 l1 = ratR.one)
  (D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (T : Tree v m s t)

include w11 hq T in
/-- the traces of the blocks of a gauge invariant kernel add up to its trace -/
theorem gen (g : Nat) (hg : g + g ≤ D) (V : Cf ratR (n + j + m) → Cf ratR (n + j + m) → Q) (hV : TK g (n + j + m) V)
    (H1 : ∀ h x y, V (ga v (n + j + m) s t h x) y = V x y) (H2 : ∀ h x y, V x (ga v (n + j + m) s t h y) = V x y) :
    I ratR (wn w1 j) (ln l1 j) (FibLoss.dg ratR (wn w1 n) (ln l1 n) (V' n j (V0 (n + j) m V))) = I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => V p p) := by
  have t1 := GaugeFix.fix v w1 l1 w11 D hq (n + j) m s t (fun p => V p p) T (pn_le _ D hg _ _ (PolyLoss.tk_d _ (n + j + m) V hV)) (fun h z => (H1 h z _).trans (H2 h z z))
  rw [t1]
  refine Eq.trans ?_ (I_two w1 l1 n j (fun p => V0 (n + j) m V p p)).symm
  exact (tr_e ratR (wn w1 j) (ln l1 j) (wn w1 n) (ln l1 n) (V' n j (V0 (n + j) m V))).symm
end

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k M : Nat)
variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
  (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
  (hE : M + 11 + 12 * dgr a b L P (N + (d + 1)) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + (d + 1)) * 2) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ D) (T : Tree v m s t)

include hL hP a0 b0 w0 w11 hq hE hE' hD T in
/-- **the whole trace is the trace of the slice** -/
theorem st_tr : GoodTr.St v n j m s t a b L P N d w1 l1 k = I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p p) := by
  have ED : E ≤ D := Nat.le_trans (by lib_nat_le) hD
  have hqE : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f := fun f hf => hq f (pd_le E D ED f hf)
  have H := conf w1 l1 E hqE (n + j + m)
  have Hv := conf w1 l1 E hqE v
  have U := wn_one w1 l1 w11 v
  have h12 : 12 * dgr a b L P (N + (d + 1)) ≤ E := Nat.le_trans (Nat.le_add_left _ _) hE
  have tV : TK (dgr a b L P (N + (d + 1))) (n + j + m) (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k) :=
    tk_pow (n + j + m) (wn w1 (n + j + m)) (ln l1 (n + j + m)) (dgr a b L P (N + (d + 1))) _
      (SliceTK.tk_W (n + j + m) v s t _ _ (SliceTK.tk_po (n + j + m) 4 _ (SliceTK.tk_ax (n + j + m) a b L P) (cof (Mx a b L P) (N + (d + 1)))) (wn w1 v) (ln l1 v)) (k + k + 1)
  have S := SliceTK.sl (n + j + m) v s t a b L P hL hP (cof (Mx a b L P) (N + (d + 1))) (fun _ => ratR.one) 0 (pn_c 0 ratR.one _) (wn w1 (n + j + m)) (ln l1 (n + j + m)) E
    (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) h12) H (wn w1 v) (ln l1 v) E hE' U Hv (k + k + 1)
  have H2 : ∀ h x y, Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k x (ga v (n + j + m) s t h y) = Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k x y := S.2.1
  have sy : ∀ x y, Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k x y = Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k y x :=
    (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 (N + (d + 1)) w1 l1 w0 w11 E hqE h12 hE' (k + k + 1)).1
  have H1 : ∀ h x y, Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k (ga v (n + j + m) s t h x) y = Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k x y := fun h x y =>
    (sy _ _).trans ((H2 h y x).trans (sy _ _))
  have ED2 : dgr a b L P (N + (d + 1)) + dgr a b L P (N + (d + 1)) ≤ D := Nat.le_trans (Nat.le_trans (by lib_nat_le) h12) ED
  exact gen v n j m s t w1 l1 w11 D hq T (dgr a b L P (N + (d + 1))) ED2 (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k) tV H1 H2

include hL hP a0 b0 w0 w11 hq hE hE' hD T in
/-- **the whole trace from below by a trial vector** -/
theorem low (J : Nat) (hk : k + k + 1 = FormPow.ix (J + 1)) (u : Cf ratR (n + j + m) → Q) (u0 : ∀ p, ratO.le ratR.zero (u p))
    (u1 : ratO.le (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => ratR.mul (u p) (u p))) ratR.one) :
    ratO.le (FormPow.sqn ratR (FormPow.qf ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) u (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1)) (J + 1)) (GoodTr.St v n j m s t a b L P N d w1 l1 k) := by
  have ED : E ≤ D := Nat.le_trans (by lib_nat_le) hD
  have hqE : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f := fun f hf => hq f (pd_le E D ED f hf)
  have h12 : 12 * dgr a b L P (N + (d + 1)) ≤ E := Nat.le_trans (Nat.le_add_left _ _) hE
  rw [st_tr v n j m s t a b L P N d w1 l1 k M hL hP a0 b0 w0 w11 E D hq hE hE' hD T]
  unfold Wp
  rw [hk]
  exact FormPow.main ratR ratO (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) u rtQ one_nn (wn_nn w1 w0 _) u0 u1
    (fun x y => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 (N + (d + 1)) _ _))
    (fun k' => (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 (N + (d + 1)) w1 l1 w0 w11 E hqE h12 hE' k').1) J
end

end TrLow

#print axioms TrLow.gen
#print axioms TrLow.st_tr
#print axioms TrLow.low
