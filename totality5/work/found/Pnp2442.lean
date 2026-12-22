/-
  T330 piece 2442. found/Pnp2442 -- the table language LF2 is in P_RM (item (iv), step (c)).

  LF2 reads unC t ++ unC k ++ r and answers the bit computed by the k-layer loop of Pnp2441 on the table tk 2^t r and
  the leaves dp 2^t r when 2^t <= |r|, and false otherwise. On inputs with t >= 1, |tab| = 2^t and |xs| = t^k it is
  the k-layer table composition Fam (tabF tab) t k (lf2_val), so the restriction of Pnp2436 holds for LF2 too (restr2).
  The guard 2^t <= |r| is decided without big numbers: capped doubling u |-> tk (|r|+1) (u ++ u) run t times from [true]
  reaches length 2^t exactly when 2^t <= |r| and length |r|+1 otherwise (cap_len). When the guard fails the loop runs on
  the dummy table [true] with t = 0, so every stage stays polynomial; the result is BF, hence LF2 is in P_RM (lf2_inP).
    * p2, lt_ble, capS, capF, iter_cap, cap_le, cap_len, cap_good, cap_bad, lf2B, LF2, tk1_asg, tk_appX, dp_appX,
      lf2_val, restr2, the stage functions and their CompF, fin_eq, cf_LF2, lf2_inP.
  CIC dependence: none.
-/
import found.Pnp2441
import found.Pnp271
import found.Pnp1010
import found.Pnp1062
import found.Pnp241
import found.Pnp240
import found.Pnp2404
import lib.Semi

namespace Found.Pnp2442

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE IsE2 fE sE fE_enc sE_enc cf_fst cf_drop)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Pnp191 (asg)
open Found.Pnp238 (readUn unC)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp2435 (tabF Fam)
open Found.Pnp2437 (layR evL)
open Found.Pnp2439 (ctx stL Rr tkL cf_lenOf tk0)
open Found.Pnp2441 (RO outer cf_outer it_st evO_val)

theorem p2 : forall n : Nat, pow2 n = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show pow2 n + pow2 n = 2 ^ n * 2
    rw [Found.Pnp2438.ar_dbl, p2 n]

theorem lt_ble : forall a b : Nat, b < a -> Nat.ble a b = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => lt_ble a b (Nat.lt_of_succ_lt_succ h)

/-! Capped doubling. -/

def capS (z : List Bool) : List Bool := enc (tk (sE z).length (fE z ++ fE z)) (sE z)

def capF (w : List Bool) : Nat -> List Bool -> List Bool
  | 0, u => u
  | i + 1, u => capF w i (tk w.length (u ++ u))

theorem iter_cap (w : List Bool) : forall (i : Nat) (u : List Bool), iterL capS i (enc u w) = enc (capF w i u) w
  | 0, _ => rfl
  | i + 1, u => by
    show iterL capS i (capS (enc u w)) = _
    have e : capS (enc u w) = enc (tk w.length (u ++ u)) w := by
      show enc (tk (sE (enc u w)).length (fE (enc u w) ++ fE (enc u w))) (sE (enc u w)) = _
      rw [fE_enc, sE_enc]
    rw [e]
    exact iter_cap w i _

theorem cap_le (w : List Bool) : forall (i : Nat) (u : List Bool), u.length <= w.length -> (capF w i u).length <= w.length
  | 0, _, h => h
  | i + 1, _, _ => cap_le w i _ (tkL _ _)

theorem tk_le_id : forall (c : Nat) (l : List Bool), l.length <= c -> tk c l = l
  | 0, [], _ => rfl
  | _ + 1, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | c + 1, b :: l, h => congrArg (List.cons b) (tk_le_id c l (Nat.le_of_succ_le_succ h))

theorem tk_ge_len (c : Nat) (l : List Bool) (h : c <= l.length) : (tk c l).length = c := by
  obtain ⟨d, hd⟩ := Found.Pnp2413.le_split c l.length h
  exact Found.Owf37.len_tk c d l (by rw [hd, Nat.add_comm])

theorem pow2_pos : forall n : Nat, 1 <= pow2 n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.le_trans (pow2_pos n) (Nat.le_add_right _ _)

theorem ar_a (a p : Nat) (hp : 1 <= p) : a + a <= a * (p + p) := by
  have e : a * (p + p) = a * p + a * p := by lib_nat
  rw [e]
  have h : a <= a * p := Nat.le_trans (Nat.le_of_eq (Nat.mul_one a).symm) (Nat.mul_le_mul_left a hp)
  exact Nat.add_le_add h h

theorem ar_b (a p : Nat) : (a + a) * p = a * (p + p) := by lib_nat

theorem cap_len (w : List Bool) : forall (i : Nat) (u : List Bool), u.length <= w.length ->
    (u.length * pow2 i <= w.length -> (capF w i u).length = u.length * pow2 i) /\
    (w.length <= u.length * pow2 i -> (capF w i u).length = w.length)
  | 0, u, _ => ⟨fun _ => (Nat.mul_one _).symm, fun h2 => Nat.le_antisymm ‹u.length <= w.length›
      (Nat.le_trans h2 (Nat.le_of_eq (Nat.mul_one _)))⟩
  | i + 1, u, hu => by
    show ((u.length * (pow2 i + pow2 i) <= w.length -> (capF w i (tk w.length (u ++ u))).length = u.length * (pow2 i + pow2 i)) /\
      (w.length <= u.length * (pow2 i + pow2 i) -> (capF w i (tk w.length (u ++ u))).length = w.length))
    have hl : (u ++ u).length = u.length + u.length := Found.Pnp2398.len_appG u u
    have hbig : u.length + u.length <= u.length * (pow2 i + pow2 i) := ar_a _ _ (pow2_pos i)
    cases Nat.le_total (u.length + u.length) w.length with
    | inl hs =>
      have e : tk w.length (u ++ u) = u ++ u := tk_le_id _ _ (by rw [hl]; exact hs)
      rw [e]
      have ih := cap_len w i (u ++ u) (by rw [hl]; exact hs)
      rw [hl, ar_b] at ih
      exact ih
    | inr hs =>
      have e : (tk w.length (u ++ u)).length = w.length := tk_ge_len _ _ (by rw [hl]; exact hs)
      have ih := cap_len w i (tk w.length (u ++ u)) (Nat.le_of_eq e)
      rw [e] at ih
      have hc : (capF w i (tk w.length (u ++ u))).length = w.length :=
        ih.2 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (pow2_pos i)))
      refine ⟨fun h1 => ?_, fun _ => hc⟩
      rw [hc]
      exact Nat.le_antisymm (Nat.le_trans hs hbig) h1

/-- With w = true :: r: the guard |U| <= |r| holds exactly when 2^t <= |r|, and then |U| = 2^t. -/
theorem cap_good (r : List Bool) (t : Nat) (h : pow2 t <= r.length) : (capF (tr 1 ++ r) t (tr 1)).length = pow2 t := by
  have c := (cap_len (tr 1 ++ r) t (tr 1) (Nat.succ_le_succ (Nat.zero_le _))).1
  have e : (tr 1).length * pow2 t = pow2 t := Nat.one_mul _
  rw [e] at c
  exact c (Nat.le_trans h (Nat.le_succ _))

theorem cap_bad (r : List Bool) (t : Nat) (h : (capF (tr 1 ++ r) t (tr 1)).length <= r.length) :
    (capF (tr 1 ++ r) t (tr 1)).length = pow2 t := by
  have c := cap_len (tr 1 ++ r) t (tr 1) (Nat.succ_le_succ (Nat.zero_le _))
  have e : (tr 1).length * pow2 t = pow2 t := Nat.one_mul _
  rw [e] at c
  cases Nat.le_total (pow2 t) (tr 1 ++ r).length with
  | inl h1 => exact c.1 h1
  | inr h2 =>
    have h3 := c.2 h2
    rw [h3] at h
    exact absurd h (Nat.not_succ_le_self _)

/-! The language. -/

def lf2B (t k : Nat) (r : List Bool) : Bool :=
  match Nat.ble (pow2 t) r.length with
  | true => asg (Rr (outer (enc (tr k) (stL [] (dp (pow2 t) r) (ctx (tk (pow2 t) r) t))))) 0
  | false => false

def LF2 (y : List Bool) : Bool :=
  lf2B (readUn y).1 (readUn (readUn y).2).1 (readUn (readUn y).2).2

theorem tk1_asg : forall l : List Bool, tk 1 (l ++ [false]) = [asg l 0]
  | [] => rfl
  | b :: l => by
    show b :: tk 0 (l ++ [false]) = [b]
    rw [tk0]

theorem out_st (k : Nat) (xs tab : List Bool) (t : Nat) (h1 : 1 <= t) (hT : tab.length = pow2 t)
    (hx : xs.length = t ^ k) : Rr (outer (enc (tr k) (stL [] xs (ctx tab t)))) = evL (tabF tab) t k xs := by
  show Rr (iterL Found.Pnp2441.gO (fE (enc (tr k) (stL [] xs (ctx tab t)))).length
    (sE (enc (tr k) (stL [] xs (ctx tab t))))) = _
  rw [fE_enc, sE_enc, tr_len, evO_val tab t h1 hT k xs hx]
  exact (Found.Pnp2439.pj [] _ tab t).2.1

theorem lf2_val (t k : Nat) (tab xs : List Bool) (h1 : 1 <= t) (ht : tab.length = 2 ^ t) (hx : xs.length = t ^ k) :
    LF2 (unC t ++ (unC k ++ (tab ++ xs))) = Fam (tabF tab) t k (asg xs) := by
  show lf2B (readUn (unC t ++ (unC k ++ (tab ++ xs)))).1
    (readUn (readUn (unC t ++ (unC k ++ (tab ++ xs)))).2).1
    (readUn (readUn (unC t ++ (unC k ++ (tab ++ xs)))).2).2 = _
  rw [Found.Pnp238.read_un]
  show lf2B t (readUn (unC k ++ (tab ++ xs))).1 (readUn (unC k ++ (tab ++ xs))).2 = _
  rw [Found.Pnp238.read_un]
  have hT : tab.length = pow2 t := by rw [ht, p2]
  have hle : pow2 t <= (tab ++ xs).length := by
    rw [Found.Pnp2398.len_appG, <- hT]
    exact Nat.le_add_right _ _
  show (match Nat.ble (pow2 t) (tab ++ xs).length with
    | true => asg (Rr (outer (enc (tr k) (stL [] (dp (pow2 t) (tab ++ xs)) (ctx (tk (pow2 t) (tab ++ xs)) t))))) 0
    | false => false) = _
  rw [Found.Pnp2404.le_ble _ _ hle]
  show asg (Rr (outer (enc (tr k) (stL [] (dp (pow2 t) (tab ++ xs)) (ctx (tk (pow2 t) (tab ++ xs)) t))))) 0 = _
  have e2 : tk (pow2 t) (tab ++ xs) = tab := by rw [<- hT]; exact Found.Owf331.tk_app_exact tab xs
  have e3 : dp (pow2 t) (tab ++ xs) = xs := by rw [<- hT]; exact Found.Owf331.dp_app_exact tab xs
  rw [e2, e3, out_st k xs tab t h1 hT hx, Found.Pnp2437.fam_ev _ t k xs hx]

/-- The restriction of Pnp2436 for LF2: a formula family for LF2, with the header unC t ++ unC k ++ tab fixed,
  computes the k-layer table composition. -/
theorem restr2 (e : PE) (fA : Nat -> Found.Pnp815.AF)
    (hA : forall n, (Found.Pnp821.encA (fA n) []).length <= pe e n)
    (hv : forall n (y : List Bool), y.length = n -> Found.Pnp815.evA (asg y) (fA n) = LF2 y)
    (t k : Nat) (tab : List Bool) (h1 : 1 <= t) (ht : tab.length = 2 ^ t) :
    Exists fun G : Found.Pnp815.AF => LibAccRestrict.lvA G <=
      3 * pe e ((unC t ++ (unC k ++ tab)).length + t ^ k) /\
      forall x, Found.Pnp815.evA x G = Fam (tabF tab) t k x := by
  let hdr := unC t ++ (unC k ++ tab)
  let n := hdr.length + t ^ k
  refine ⟨LibAccCompose.substA (Found.Pnp2436.sig hdr (t ^ k)) (fA n), ?_, fun x => ?_⟩
  · refine Nat.le_trans (Found.Pnp2436.lv_sub _ (Found.Pnp2436.lv_sig hdr (t ^ k)) (fA n)) ?_
    refine Nat.le_trans ?_ (Nat.le_trans (Found.Pnp2379.sz_lv_fan_enc (fA n)) (Nat.mul_le_mul_left 3 (hA n)))
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  · rw [LibAccCompose.ev_sub]
    rw [LibAccCompose.ev_congr _ (asg (hdr ++ Found.Pnp2436.xsF x 0 (t ^ k)))
      (fun i => Found.Pnp2436.sig_val hdr (t ^ k) x i) (fA n)]
    have hl : (hdr ++ Found.Pnp2436.xsF x 0 (t ^ k)).length = n := by
      rw [Found.Pnp2398.len_appG, Found.Pnp2436.xsF_len]
    rw [hv n _ hl]
    have e1 : hdr ++ Found.Pnp2436.xsF x 0 (t ^ k) =
        unC t ++ (unC k ++ (tab ++ Found.Pnp2436.xsF x 0 (t ^ k))) := by
      show (unC t ++ (unC k ++ tab)) ++ Found.Pnp2436.xsF x 0 (t ^ k) = _
      rw [Found.Pnp2436.bassoc, Found.Pnp2436.bassoc]
    rw [e1, lf2_val t k tab _ h1 ht (Found.Pnp2436.xsF_len x 0 (t ^ k))]
    refine Found.Pnp2435.fam_congr _ t k _ _ (fun i hi => ?_)
    rw [Found.Pnp2436.xsF_asg x 0 (t ^ k) i hi, Nat.zero_add]

/-! The stages of the computation of LF2 on an input y. -/

def tY (y : List Bool) : Nat := (readUn y).1
def kY (y : List Bool) : Nat := (readUn (readUn y).2).1
def rY (y : List Bool) : List Bool := (readUn (readUn y).2).2
def wY (y : List Bool) : List Bool := tr 1 ++ rY y
def x0Y (y : List Bool) : List Bool := enc (tr 1) (wY y)
def uY (y : List Bool) : List Bool := fE (iterL capS (tY y) (x0Y y))
def tsY (y : List Bool) : List Bool := selE (tr (tY y)) [] (uY y).length (rY y).length
def tbY (y : List Bool) : List Bool := selE (tk (uY y).length (rY y)) (tr 1) (uY y).length (rY y).length
def xsY (y : List Bool) : List Bool := dp (uY y).length (rY y)
def qY (y : List Bool) : List Bool := enc (tr (kY y)) (enc [] (enc (xsY y) (enc (enc (tbY y) (enc (tsY y) [])) [])))
def bY (y : List Bool) : List Bool := tk 1 (fE (sE (outer (qY y))) ++ [false])
def fY (y : List Bool) : List Bool := selE (bY y) [false] (uY y).length (rY y).length

theorem uY_eq (y : List Bool) : uY y = capF (wY y) (tY y) (tr 1) := by
  show fE (iterL capS (tY y) (enc (tr 1) (wY y))) = _
  rw [iter_cap, fE_enc]

theorem uY_bad (y : List Bool) (h : (uY y).length <= (rY y).length) : (uY y).length = pow2 (tY y) := by
  have hc : (uY y).length = (capF (tr 1 ++ rY y) (tY y) (tr 1)).length := by rw [uY_eq]; rfl
  exact hc.trans (cap_bad _ _ (Nat.le_trans (Nat.le_of_eq hc.symm) h))

theorem uY_good (y : List Bool) (h : pow2 (tY y) <= (rY y).length) : (uY y).length = pow2 (tY y) := by
  have hc : (uY y).length = (capF (tr 1 ++ rY y) (tY y) (tr 1)).length := by rw [uY_eq]; rfl
  exact hc.trans (cap_good _ _ h)

theorem rY_le (y : List Bool) : (rY y).length <= y.length := by
  show (readUn (readUn y).2).2.length <= y.length
  rw [Found.Pnp240.ru2 (readUn y).2, Found.Pnp240.ru2 y]
  exact Nat.le_trans (Found.Pnp246.dp_len _ _) (Nat.le_trans (Found.Pnp246.dp_len _ _)
    (Nat.le_trans (Found.Pnp246.dp_len _ _) (Found.Pnp246.dp_len _ _)))

theorem ar5 (a R Y : Nat) (ha : a <= R + 1) (hR : R <= Y) : a + a + 2 + (R + 1) <= 3 * Y + 5 := by
  have e : 3 * Y + 5 = (Y + 1) + (Y + 1) + 2 + (Y + 1) := by lib_nat
  rw [e]
  have hY : R + 1 <= Y + 1 := Nat.succ_le_succ hR
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans ha hY) (Nat.le_trans ha hY)) 2) hY

theorem cf_capS : CompF IsE capS := by
  have cL : CompF IsE (fun z => tr (sE z).length) := cf_lenOf IsE sE cf_drop
  have cD : CompF IsE (fun z => fE z ++ fE z) := cf_app2 IsE _ _ cf_fst cf_fst
  exact cf_cons2 IsE _ _ (cf_tk2 IsE _ _ cL cD (fun z => (sE z).length) (fun _ _ => rfl)) cf_drop

section
variable (T : List Bool -> Prop)

theorem cf_rY : CompF T rY := by
  have c1 : CompF T (fun y => (readUn y).2) := Found.Pnp240.cf_ru2 T
  exact cf_comp T (fun _ => True) _ (fun z => (readUn z).2) c1 (Found.Pnp240.cf_ru2 _) (fun _ _ => True.intro)

theorem cf_kY : CompF T (fun y => tr (kY y)) := by
  have c1 : CompF T (fun y => (readUn y).2) := Found.Pnp240.cf_ru2 T
  exact cf_comp T (fun _ => True) _ (fun z => tr (readUn z).1) c1 (Found.Pnp240.cf_ru1 _) (fun _ _ => True.intro)

theorem cf_uY : CompF T uY := by
  have cR := cf_rY T
  have cW : CompF T wY := cf_app2 T _ _ (cf_one T) cR
  have cX : CompF T x0Y := cf_cons2 T _ _ (cf_one T) cW
  have cI : CompF T (fun y => iterL capS (tY y) (x0Y y)) :=
    Found.Owf229.cf_iterG T IsE capS x0Y (fun y => tr (tY y)) tY cf_capS cX (Found.Pnp240.cf_ru1 T)
      (fun _ _ => rfl) (.add (.mul (.c 3) .x) (.c 5)) (fun y _ i _ => by
        show IsE (iterL capS i (enc (tr 1) (wY y))) /\ (iterL capS i (enc (tr 1) (wY y))).length <= 3 * y.length + 5
        rw [iter_cap]
        refine ⟨⟨_, _, rfl⟩, ?_⟩
        rw [enc_len]
        exact ar5 _ (rY y).length y.length (cap_le (wY y) i (tr 1) (Nat.succ_le_succ (Nat.zero_le _))) (rY_le y))
  exact cf_comp T IsE _ fE cI cf_fst (fun y _ => by
    show IsE (iterL capS (tY y) (enc (tr 1) (wY y)))
    rw [iter_cap]
    exact ⟨_, _, rfl⟩)

theorem cf_qY : CompF T qY := by
  have cR := cf_rY T
  have cU := cf_uY T
  have cLU : CompF T (fun y => tr (uY y).length) := cf_lenOf T uY cU
  have cLR : CompF T (fun y => tr (rY y).length) := cf_lenOf T rY cR
  have cTs : CompF T tsY := Found.Pnp1010.cf_sel T _ _ _ _ (Found.Pnp240.cf_ru1 T) (cf_nil T) cLU cLR
  have cTk : CompF T (fun y => tk (uY y).length (rY y)) :=
    cf_tk2 T _ _ cLU cR (fun y => (uY y).length) (fun _ _ => rfl)
  have cTb : CompF T tbY := Found.Pnp1010.cf_sel T _ _ _ _ cTk (cf_one T) cLU cLR
  have cXs : CompF T xsY := cf_dp2 T _ _ cLU cR (fun y => (uY y).length) (fun _ _ => rfl)
  exact cf_cons2 T _ _ (cf_kY T) (cf_cons2 T _ _ (cf_nil T) (cf_cons2 T _ _ cXs
    (cf_cons2 T _ _ (cf_cons2 T _ _ cTb (cf_cons2 T _ _ cTs (cf_nil T))) (cf_nil T))))

theorem qY_RO (y : List Bool) : RO (qY y) := by
  cases Nat.lt_or_ge (rY y).length (uY y).length with
  | inl hlt =>
    refine ⟨kY y, xsY y, tr 1, 0, ?_, rfl⟩
    show enc (tr (kY y)) (enc [] (enc (xsY y) (enc (enc (tbY y) (enc (tsY y) [])) []))) =
      enc (tr (kY y)) (enc [] (enc (xsY y) (enc (enc (tr 1) (enc (tr 0) [])) [])))
    have e1 : tbY y = tr 1 := sel_gt _ _ _ _ hlt
    have e2 : tsY y = [] := sel_gt _ _ _ _ hlt
    rw [e1, e2]
    rfl
  | inr hge =>
    have hU : (uY y).length = pow2 (tY y) := uY_bad y hge
    refine ⟨kY y, xsY y, tk (uY y).length (rY y), tY y, ?_, ?_⟩
    · show enc (tr (kY y)) (enc [] (enc (xsY y) (enc (enc (tbY y) (enc (tsY y) [])) []))) =
        enc (tr (kY y)) (enc [] (enc (xsY y) (enc (enc (tk (uY y).length (rY y)) (enc (tr (tY y)) [])) [])))
      have e1 : tbY y = tk (uY y).length (rY y) := sel_le _ _ _ _ hge
      have e2 : tsY y = tr (tY y) := sel_le _ _ _ _ hge
      rw [e1, e2]
    · rw [tk_ge_len _ _ hge, hU]

theorem cf_fY : CompF T fY := by
  have cO : CompF T (fun y => outer (qY y)) := cf_comp T RO qY outer (cf_qY T) cf_outer (fun y _ => qY_RO y)
  have cB0 : CompF T (fun y => fE (sE (outer (qY y)))) := cf_comp T IsE2 _ (fun z => fE (sE z)) cO
    Found.Owf221.cf_snd (fun y _ => by
      have ⟨k, cur, tab, t, e, _⟩ := qY_RO y
      rw [e]
      obtain ⟨c2, e2, _⟩ := it_st tab t k cur
      show IsE2 (iterL Found.Pnp2441.gO (fE (enc (tr k) (stL [] cur (ctx tab t)))).length (sE (enc (tr k) (stL [] cur (ctx tab t)))))
      rw [fE_enc, sE_enc, tr_len, e2]
      exact ⟨[], c2, _, rfl⟩)
  have cB : CompF T bY := cf_tk2 T _ _ (cf_one T) (cf_app2 T _ _ cB0 (Found.Pnp271.cf_const T [false]))
    (fun _ => 1) (fun _ _ => rfl)
  exact Found.Pnp1010.cf_sel T _ _ _ _ cB (Found.Pnp271.cf_const T [false]) (cf_lenOf T uY (cf_uY T)) (cf_lenOf T rY (cf_rY T))

end

theorem fY_eq (y : List Bool) : fY y = [LF2 y] := by
  show fY y = [lf2B (tY y) (kY y) (rY y)]
  cases Nat.lt_or_ge (rY y).length (pow2 (tY y)) with
  | inl hlt =>
    have hU : (rY y).length < (uY y).length := by
      cases Nat.lt_or_ge (rY y).length (uY y).length with
      | inl h => exact h
      | inr h =>
        have e := uY_bad y h
        rw [e] at h
        exact absurd h (Nat.not_le_of_gt hlt)
    show selE (bY y) [false] (uY y).length (rY y).length = _
    rw [sel_gt _ _ _ _ hU]
    show [false] = [match Nat.ble (pow2 (tY y)) (rY y).length with
      | true => asg (Rr (outer (enc (tr (kY y)) (stL [] (dp (pow2 (tY y)) (rY y)) (ctx (tk (pow2 (tY y)) (rY y)) (tY y)))))) 0
      | false => false]
    rw [lt_ble _ _ hlt]
  | inr hge =>
    have hU : (uY y).length = pow2 (tY y) := uY_good y hge
    have hle : (uY y).length <= (rY y).length := by rw [hU]; exact hge
    show selE (bY y) [false] (uY y).length (rY y).length = _
    rw [sel_le _ _ _ _ hle]
    have eq : qY y = enc (tr (kY y)) (stL [] (dp (pow2 (tY y)) (rY y)) (ctx (tk (pow2 (tY y)) (rY y)) (tY y))) := by
      show enc (tr (kY y)) (enc [] (enc (dp (uY y).length (rY y)) (enc (enc (tbY y) (enc (tsY y) [])) []))) = _
      have e1 : tbY y = tk (uY y).length (rY y) := sel_le _ _ _ _ hle
      have e2 : tsY y = tr (tY y) := sel_le _ _ _ _ hle
      rw [e1, e2, hU]
      rfl
    show tk 1 (fE (sE (outer (qY y))) ++ [false]) = _
    rw [eq, tk1_asg]
    show [asg (Rr (outer (enc (tr (kY y)) (stL [] (dp (pow2 (tY y)) (rY y)) (ctx (tk (pow2 (tY y)) (rY y)) (tY y)))))) 0] =
      [match Nat.ble (pow2 (tY y)) (rY y).length with
      | true => asg (Rr (outer (enc (tr (kY y)) (stL [] (dp (pow2 (tY y)) (rY y)) (ctx (tk (pow2 (tY y)) (rY y)) (tY y)))))) 0
      | false => false]
    rw [Found.Pnp2404.le_ble _ _ hge]

theorem cf_LF2 : Found.Pnp1010.BF Found.Pnp267.T LF2 :=
  cf_ext Found.Pnp267.T fY (fun z => [LF2 z]) (cf_fY Found.Pnp267.T) (fun y _ => (fY_eq y).symm)

/-- LF2 is in P_RM. -/
theorem lf2_inP : Found.Owf4.InPrm LF2 := Found.Pnp1062.inP_bf LF2 cf_LF2

end Found.Pnp2442

#print axioms Found.Pnp2442.p2
#print axioms Found.Pnp2442.lt_ble
#print axioms Found.Pnp2442.iter_cap
#print axioms Found.Pnp2442.cap_le
#print axioms Found.Pnp2442.tk_le_id
#print axioms Found.Pnp2442.tk_ge_len
#print axioms Found.Pnp2442.pow2_pos
#print axioms Found.Pnp2442.ar_a
#print axioms Found.Pnp2442.ar_b
#print axioms Found.Pnp2442.cap_len
#print axioms Found.Pnp2442.cap_good
#print axioms Found.Pnp2442.cap_bad
#print axioms Found.Pnp2442.tk1_asg
#print axioms Found.Pnp2442.out_st
#print axioms Found.Pnp2442.lf2_val
#print axioms Found.Pnp2442.restr2
#print axioms Found.Pnp2442.uY_eq
#print axioms Found.Pnp2442.uY_bad
#print axioms Found.Pnp2442.uY_good
#print axioms Found.Pnp2442.rY_le
#print axioms Found.Pnp2442.ar5
#print axioms Found.Pnp2442.cf_capS
#print axioms Found.Pnp2442.cf_rY
#print axioms Found.Pnp2442.cf_kY
#print axioms Found.Pnp2442.cf_uY
#print axioms Found.Pnp2442.cf_qY
#print axioms Found.Pnp2442.qY_RO
#print axioms Found.Pnp2442.cf_fY
#print axioms Found.Pnp2442.fY_eq
#print axioms Found.Pnp2442.cf_LF2
#print axioms Found.Pnp2442.lf2_inP
