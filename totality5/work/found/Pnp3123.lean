/-
  T330 piece 3123. found/Pnp3123 -- S5 from the depth-limited KRW step (window 4 request 2026-12-25 05:21).
  Pnp2443.s5_of_krw needs the KRW step against every oracle formula. A formula family in InAccD has depth at most d,
  and the restriction of Pnp2443 (substitute the header constants and shifted variables, Pnp2436.sig) raises the
  depth by at most 1 (dp_sig: every sig hdr N i is a constant or a variable; LibAccDepthSub.dp_emb_sub). So it
  suffices that the step holds against formulas of depth at most some d' >= d + 1 (window 4's LibAccKrwCondD:
  LBd, KrwStepD, krw_lb_polyD). KHd O d is KH O with LB, KrwStep replaced by LBd, KrwStepD at depth d; the hypothesis
  of s5_of_krwD is that for every d some d' >= d + 1 has KHd O d'; s5_of_krwD1 takes d' = d + 1. The arithmetic is that
  of s5_of_krw unchanged.
    * dp_cst, dp_sig, restr1D, KHd, s5_of_krwD, s5_of_krwD1, LBK, s5_of_lbk.
  The step is used only once, at one layer count K fixed by the polynomial: s5_of_lbk takes instead, for every m and d,
  one table of width t >= 2 whose K-layer compositions need (t^K)^m leaves at depth d for every K (window 4 question
  2026-12-25 05:46).
  CIC dependence: none.
-/
import found.Pnp2443
import lib.acc.AccKrwCondD
import lib.acc.AccDepthSub

namespace Found.Pnp3123

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp191 (asg)
open Found.Pnp238 (unC)
open Found.Pnp815 (AF AFL evA dpA)
open Found.Pnp2435 (Fam tabF)
open Found.Pnp2442 (LF2 lf2_val lf2_inP)
open LibAccKrwIter (pw)
open Found.Pnp2443 (lv_eq pw_mul pw_one lt_pw deg bnd pe_poly len_unC ar6 ar7 ar8)

theorem dp_cst : forall b : Bool, dpA (Found.Pnp2436.cst b) <= 1
  | true => Nat.le_refl 1
  | false => Nat.le_refl 1

/-- every substituted leaf has depth at most 1. -/
theorem dp_sig (hdr : List Bool) (N i : Nat) : dpA (Found.Pnp2436.sig hdr N i) <= 1 := by
  unfold Found.Pnp2436.sig
  cases Nat.ble (i + 1) hdr.length with
  | true => exact dp_cst _
  | false =>
    cases Nat.ble (i + 1) (hdr.length + N) with
    | true => exact Nat.zero_le 1
    | false => exact dp_cst false

/-- The restriction of Pnp2443.restr1, with its depth. -/
theorem restr1D (f : AF) (t k : Nat) (tab : List Bool) (h1 : 1 <= t) (ht : tab.length = 2 ^ t)
    (hv : forall y : List Bool, y.length = (unC t ++ (unC k ++ tab)).length + t ^ k -> evA (asg y) f = LF2 y) :
    Exists fun G : AF => LibAccRestrict.lvA G <= 3 * (Found.Pnp821.encA f []).length /\
      LibAccMagDeg.dpO (LibAccMagLocal.emb G) <= dpA f + 1 /\
      forall x, evA x G = Fam (tabF tab) t k x := by
  let hdr := unC t ++ (unC k ++ tab)
  refine ⟨LibAccCompose.substA (Found.Pnp2436.sig hdr (t ^ k)) f, ?_,
    LibAccDepthSub.dp_emb_sub _ 1 (fun i => dp_sig hdr (t ^ k) i) f, fun x => ?_⟩
  · refine Nat.le_trans (Found.Pnp2436.lv_sub _ (Found.Pnp2436.lv_sig hdr (t ^ k)) f) ?_
    refine Nat.le_trans ?_ (Found.Pnp2379.sz_lv_fan_enc f)
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  · rw [LibAccCompose.ev_sub]
    rw [LibAccCompose.ev_congr _ (asg (hdr ++ Found.Pnp2436.xsF x 0 (t ^ k)))
      (fun i => Found.Pnp2436.sig_val hdr (t ^ k) x i) f]
    have hl : (hdr ++ Found.Pnp2436.xsF x 0 (t ^ k)).length = hdr.length + t ^ k := by
      rw [Found.Pnp2398.len_appG, Found.Pnp2436.xsF_len]
    rw [hv _ hl]
    have e1 : hdr ++ Found.Pnp2436.xsF x 0 (t ^ k) =
        unC t ++ (unC k ++ (tab ++ Found.Pnp2436.xsF x 0 (t ^ k))) := by
      show (unC t ++ (unC k ++ tab)) ++ Found.Pnp2436.xsF x 0 (t ^ k) = _
      rw [Found.Pnp2436.bassoc, Found.Pnp2436.bassoc]
    rw [e1, lf2_val t k tab _ h1 ht (Found.Pnp2436.xsF_len x 0 (t ^ k))]
    refine Found.Pnp2435.fam_congr _ t k _ _ (fun i hi => ?_)
    rw [Found.Pnp2436.xsF_asg x 0 (t ^ k) i hi, Nat.zero_add]

/-- **The depth-limited KRW hypothesis** at depth d. -/
def KHd (O : List Bool -> Bool) (d : Nat) : Prop :=
  forall m : Nat, Exists fun t : Nat => Exists fun tab : List Bool => Exists fun A : Nat => Exists fun X0 : Nat =>
    2 <= t /\ tab.length = 2 ^ t /\ 1 <= X0 /\ pw t m <= A /\
    LibAccKrwCondD.KrwStepD O (Fam (tabF tab) t) A d /\ LibAccKrwCondD.LBd O (Fam (tabF tab) t 0) X0 d

/-- **S5 from the depth-limited KRW step.** -/
theorem s5_of_krwD (O : List Bool -> Bool) (h : forall d : Nat, Exists fun d' : Nat => d + 1 <= d' /\ KHd O d') :
    Found.Pnp2329.S5 := by
  refine ⟨LF2, Found.Pnp262.p_sub_np LF2 lf2_inP, fun hacc => ?_⟩
  obtain ⟨e, d, _, hh⟩ := hacc
  obtain ⟨d', hd', hK'⟩ := h d
  obtain ⟨t, tab, A, X0, ht2, htab, hX, hA, hK, h0⟩ := hK' (deg e + 1)
  let c := t + 1 + 1 + 2 ^ t + bnd e
  let K := 3 * pw (c + 2) (deg e)
  let P := pw t K
  have hP1 : 1 <= P := pw_one t (Nat.le_trans (Nat.le_succ 1) ht2) K
  have hkP : K < P := lt_pw t ht2 K
  let n := (unC t ++ (unC K ++ tab)).length + t ^ K
  obtain ⟨f, hl, hdf, _, hv⟩ := hh n
  obtain ⟨G, hG1, hGd, hG2⟩ := restr1D f t K tab (Nat.le_trans (Nat.le_succ 1) ht2) htab hv
  have hlb := LibAccKrwCondD.krw_lb_polyD O (Fam (tabF tab) t) t (deg e + 1) A X0 d' hA hK h0 K (LibAccMagLocal.emb G)
    (Nat.le_trans hGd (Nat.le_trans (Nat.add_le_add_right hdf 1) hd'))
    (fun x => by rw [LibAccMagLocal.ev_emb]; exact hG2 x)
  rw [LibAccMagMMW.lv_emb, <- lv_eq] at hlb
  have hn : n + bnd e = c + K + P := by
    show (unC t ++ (unC K ++ tab)).length + t ^ K + bnd e = c + K + P
    rw [Found.Pnp2398.len_appG, Found.Pnp2398.len_appG, len_unC, len_unC, htab, <- Found.Pnp2443.pw_eq t K]
    exact ar6 t K (2 ^ t) P (bnd e)
  have hup : pw (n + bnd e) (deg e) <= pw (c + 2) (deg e) * pw P (deg e) := by
    rw [<- pw_mul, hn]
    exact LibAccKrwIter.pw_le _ _ (ar7 c K P hkP hP1) _
  have hchain : pw P (deg e) * P <= 3 * (pw (c + 2) (deg e) * pw P (deg e)) := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left 3 hup)
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left 3 (pe_poly e n))
    refine Nat.le_trans ?_ (Nat.le_trans hG1 (Nat.mul_le_mul_left 3 hl))
    refine Nat.le_trans ?_ hlb
    show pw P (deg e) * P <= pw P (deg e + 1) * X0
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hX)
  have hc := Found.Pnp101.cancel_r (pw_one P hP1 (deg e)) (ar8 (pw P (deg e)) (pw (c + 2) (deg e)) K P rfl hchain)
  exact absurd hc (Nat.not_le_of_gt hkP)

/-- **S5 from the KRW step at depth d + 1 for every d.** -/
theorem s5_of_krwD1 (O : List Bool -> Bool) (h : forall d : Nat, KHd O (d + 1)) : Found.Pnp2329.S5 :=
  s5_of_krwD O (fun d => ⟨d + 1, Nat.le_refl _, h d⟩)

/-- **The layered lower bound without the step**: for every exponent m and depth d, a table of width t >= 2 whose
  K-layer compositions need (t^K)^m leaves among oracle formulas of depth at most d, for every K. -/
def LBK (O : List Bool -> Bool) : Prop :=
  forall m d : Nat, Exists fun t : Nat => Exists fun tab : List Bool =>
    2 <= t /\ tab.length = 2 ^ t /\ forall K : Nat, LibAccKrwCondD.LBd O (Fam (tabF tab) t K) (pw (pw t K) m) d

/-- **S5 from the layered lower bound.** -/
theorem s5_of_lbk (O : List Bool -> Bool) (h : LBK O) : Found.Pnp2329.S5 := by
  refine ⟨LF2, Found.Pnp262.p_sub_np LF2 lf2_inP, fun hacc => ?_⟩
  obtain ⟨e, d, _, hh⟩ := hacc
  obtain ⟨t, tab, ht2, htab, hL⟩ := h (deg e + 1) (d + 1)
  let c := t + 1 + 1 + 2 ^ t + bnd e
  let K := 3 * pw (c + 2) (deg e)
  let P := pw t K
  have hP1 : 1 <= P := pw_one t (Nat.le_trans (Nat.le_succ 1) ht2) K
  have hkP : K < P := lt_pw t ht2 K
  let n := (unC t ++ (unC K ++ tab)).length + t ^ K
  obtain ⟨f, hl, hdf, _, hv⟩ := hh n
  obtain ⟨G, hG1, hGd, hG2⟩ := restr1D f t K tab (Nat.le_trans (Nat.le_succ 1) ht2) htab hv
  have hlb := hL K (LibAccMagLocal.emb G) (Nat.le_trans hGd (Nat.add_le_add_right hdf 1))
    (fun x => by rw [LibAccMagLocal.ev_emb]; exact hG2 x)
  rw [LibAccMagMMW.lv_emb, <- lv_eq] at hlb
  have hn : n + bnd e = c + K + P := by
    show (unC t ++ (unC K ++ tab)).length + t ^ K + bnd e = c + K + P
    rw [Found.Pnp2398.len_appG, Found.Pnp2398.len_appG, len_unC, len_unC, htab, <- Found.Pnp2443.pw_eq t K]
    exact ar6 t K (2 ^ t) P (bnd e)
  have hup : pw (n + bnd e) (deg e) <= pw (c + 2) (deg e) * pw P (deg e) := by
    rw [<- pw_mul, hn]
    exact LibAccKrwIter.pw_le _ _ (ar7 c K P hkP hP1) _
  have hchain : pw P (deg e) * P <= 3 * (pw (c + 2) (deg e) * pw P (deg e)) := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left 3 hup)
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left 3 (pe_poly e n))
    refine Nat.le_trans ?_ (Nat.le_trans hG1 (Nat.mul_le_mul_left 3 hl))
    exact hlb
  have hc := Found.Pnp101.cancel_r (pw_one P hP1 (deg e)) (ar8 (pw P (deg e)) (pw (c + 2) (deg e)) K P rfl hchain)
  exact absurd hc (Nat.not_le_of_gt hkP)

end Found.Pnp3123

#print axioms Found.Pnp3123.dp_cst
#print axioms Found.Pnp3123.dp_sig
#print axioms Found.Pnp3123.restr1D
#print axioms Found.Pnp3123.s5_of_krwD
#print axioms Found.Pnp3123.s5_of_krwD1
#print axioms Found.Pnp3123.s5_of_lbk
