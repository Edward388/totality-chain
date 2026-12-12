/-
  T330 piece 622. found/Pnp622 -- the children of a search node under the cell code are computed
  (route W, algorithmic side: Pnp607.kids as a loop on codes).

  A search entry (t, rho) over n variables is coded cE n (t, rho) = enc (1^t) (vC rho n). The loop
  state enc o (enc c (enc x (enc (1^t) []))) holds the entries so far o, the rest c of a clause
  code, the current cell code x and 1^t. One step (gK) on a head literal (s, v) appends the entry
  of t and x with v := s, and sets v := not s in x (Pnp616.wrF with the cells [1, s] and [1, not s],
  negF); past the end of the clause it changes nothing (Pnp241.selE on the end mark). gK is
  computed (cf_gK). Running it |code| times from o = [] gives kdF, computed on all inputs
  enc (cCl C) (enc (vC rho n) (enc (1^t) [])) with the variables of C below n (cf_kdF; the length
  of the states is at most 4 L^2 + L + 2 for inputs of length L, st_bound), and its value is the
  list code of kids t rho C (kdF_val).
    * cE, negF, posF, x2F, kF, hK, xK, tK, gK, stK, SK, P4, RK, tkL, dpL, rhoK, kdF;
    * dp1, tk1, cell_pos, neg_val, gK_gen, gK_nil, gK_cons, hK_st, xK_st, tK_st, dh, sk_e, sk_e2, sk_e3,
      sk_d, p3_of, cf_gK, tkL_nil, dpL_nil, dpL0, tkL0, pref, full, len_kids, m1, e4, e5, e6, len_tkL, len_dpL, st_bound,
      cf_kdF, kdF_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp621

namespace Found.Pnp622

open Found.RootComp (Lit Clause CNF)
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf1 (beqL)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf305 (bitv)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_pair cf_id cf_drop IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (IsE3 cf_third cf_snd)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf229 (cf_iterG)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Owf310 (cf_eq2)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp327 (upd)
open Found.Pnp607 (Asg kids)
open Found.Pnp614 (cList cLit cCl)
open Found.Pnp615 (vC cell wrC len_vC wr_vC dp0)
open Found.Pnp616 (P3 wrF cf_wrC wrF_val)
open Found.Pnp618 (sET sET_val cf_sET)
open Found.Pnp619 (AllB hdC tlC fET_c sET_c len_cCl len_tl)
open Found.Pnp620 (dpn)
open Found.Pnp621 (app_enc dpl)

def cE (n : Nat) (p : Nat × Asg) : List Bool := enc (tr p.1) (vC p.2 n)

def negF (h : List Bool) : List Bool :=
  selE (tr 2) (tr 1 ++ tk 1 (enc (tr 1) [])) (tr (bitv (beqL (tk 1 h) (tr 1)))).length 0

def posF (h x tt : List Bool) : List Bool := enc tt (wrF (enc (dp 1 h) (enc x (enc (tk 2 (tr 1 ++ h)) []))))
def x2F (h x : List Bool) : List Bool := wrF (enc (dp 1 h) (enc x (enc (negF h) [])))
def kF (h : List Bool) : Nat := (dp h.length (tr 1)).length

def hK (z : List Bool) : List Bool := fET (fE (sE z))
def xK (z : List Bool) : List Bool := fE (sE (sE z))
def tK (z : List Bool) : List Bool := fE (sE (sE (sE z)))

def gK (z : List Bool) : List Bool :=
  enc (fE z ++ selE (enc (posF (hK z) (xK z) (tK z)) []) [] (kF (hK z)) 0)
    (enc (sET (fE (sE z))) (enc (selE (x2F (hK z) (xK z)) (xK z) (kF (hK z)) 0) (enc (tK z) [])))

def stK (o : List Bool) (ls : Clause) (x : List Bool) (t : Nat) : List Bool :=
  enc o (enc (cCl ls) (enc x (enc (tr t) [])))

theorem dp1 (s : Bool) (w : List Bool) : dp 1 (s :: w) = w := dp0 w

theorem tk1 (s : Bool) (w : List Bool) : tk 1 (s :: w) = [s] := by
  show s :: tk 0 w = [s]
  rw [Found.Owf282.tk0]

theorem cell_pos (s : Bool) (w : List Bool) : tk 2 (tr 1 ++ (s :: w)) = cell (some s) := by
  show true :: tk 1 (s :: w) = cell (some s)
  rw [tk1]
  cases s with
  | false => rfl
  | true => rfl

theorem neg_val (s : Bool) (w : List Bool) : negF (s :: w) = cell (some (!s)) := by
  show selE (tr 2) (tr 1 ++ tk 1 (enc (tr 1) [])) (tr (bitv (beqL (tk 1 (s :: w)) (tr 1)))).length 0 = _
  rw [tk1]
  cases s with
  | false => exact sel_le _ _ 0 0 (Nat.le_refl 0)
  | true => exact sel_gt _ _ 1 0 (Nat.succ_pos 0)

theorem gK_gen (o c x tt : List Bool) :
    gK (enc o (enc c (enc x (enc tt [])))) =
      enc (o ++ selE (enc (posF (fET c) x tt) []) [] (kF (fET c)) 0)
        (enc (sET c) (enc (selE (x2F (fET c) x) x (kF (fET c)) 0) (enc tt []))) := by
  show enc (fE (enc o (enc c (enc x (enc tt [])))) ++ selE (enc (posF (fET (fE (sE (enc o (enc c (enc x (enc tt []))))))) (fE (sE (sE (enc o (enc c (enc x (enc tt []))))))) (fE (sE (sE (sE (enc o (enc c (enc x (enc tt []))))))))) []) [] (kF (fET (fE (sE (enc o (enc c (enc x (enc tt [])))))))) 0) (enc (sET (fE (sE (enc o (enc c (enc x (enc tt []))))))) (enc (selE (x2F (fET (fE (sE (enc o (enc c (enc x (enc tt []))))))) (fE (sE (sE (enc o (enc c (enc x (enc tt [])))))))) (fE (sE (sE (enc o (enc c (enc x (enc tt []))))))) (kF (fET (fE (sE (enc o (enc c (enc x (enc tt [])))))))) 0) (enc (fE (sE (sE (sE (enc o (enc c (enc x (enc tt [])))))))) []))) = _
  rw [sE_enc, sE_enc, sE_enc, fE_enc, fE_enc, fE_enc, fE_enc]

theorem gK_nil (o x : List Bool) (t : Nat) : gK (stK o [] x t) = stK o [] x t := by
  have e1 : selE (enc (posF (fET []) x (tr t)) []) [] (kF (fET [])) 0 = [] := sel_gt _ _ 1 0 (Nat.succ_pos 0)
  have e2 : selE (x2F (fET []) x) x (kF (fET [])) 0 = x := sel_gt _ _ 1 0 (Nat.succ_pos 0)
  show gK (enc o (enc [] (enc x (enc (tr t) [])))) = enc o (enc (sET []) (enc x (enc (tr t) [])))
  rw [gK_gen, e1, e2, Found.Owf125.app_nil']

theorem gK_cons (o : List Bool) (l : Lit) (ls : Clause) (x : List Bool) (t : Nat) :
    gK (stK o (l :: ls) x t) =
      stK (o ++ enc (enc (tr t) (wrC x l.2 l.1)) []) ls (wrC x l.2 (!l.1)) t := by
  show gK (enc o (enc (enc (cLit l) (cCl ls)) (enc x (enc (tr t) [])))) = _
  rw [gK_gen, fET_enc, sET_val, sE_enc]
  have k0 : kF (cLit l) = 0 := congrArg List.length (dpl l)
  rw [k0, sel_le _ _ 0 0 (Nat.le_refl 0), sel_le _ _ 0 0 (Nat.le_refl 0)]
  show enc (o ++ enc (enc (tr t) (wrF (enc (dp 1 (l.1 :: tr l.2)) (enc x (enc (tk 2 (tr 1 ++ (l.1 :: tr l.2))) [])))))
      []) (enc (cCl ls) (enc (wrF (enc (dp 1 (l.1 :: tr l.2)) (enc x (enc (negF (l.1 :: tr l.2)) [])))) (enc (tr t) []))) = _
  rw [dp1, cell_pos, neg_val, wrF_val, wrF_val]
  try rfl

theorem hK_st (o : List Bool) (ls : Clause) (x : List Bool) (t : Nat) : hK (stK o ls x t) = hdC ls := by
  show fET (fE (sE (enc o (enc (cCl ls) (enc x (enc (tr t) [])))))) = hdC ls
  rw [sE_enc, fE_enc, fET_c]

theorem xK_st (o : List Bool) (ls : Clause) (x : List Bool) (t : Nat) : xK (stK o ls x t) = x := by
  show fE (sE (sE (enc o (enc (cCl ls) (enc x (enc (tr t) [])))))) = x
  rw [sE_enc, sE_enc, fE_enc]

theorem tK_st (o : List Bool) (ls : Clause) (x : List Bool) (t : Nat) : tK (stK o ls x t) = tr t := by
  show fE (sE (sE (sE (enc o (enc (cCl ls) (enc x (enc (tr t) []))))))) = tr t
  rw [sE_enc, sE_enc, sE_enc, fE_enc]

theorem dh : forall ls : Clause, Exists fun v => dp 1 (hdC ls) = tr v
  | [] => ⟨0, rfl⟩
  | l :: _ => ⟨l.2, dp0 (tr l.2)⟩

def SK (z : List Bool) : Prop :=
  Exists fun o => Exists fun ls => Exists fun x => Exists fun t => z = stK o ls x t

theorem sk_e (z : List Bool) (h : SK z) : IsE z := by
  have ⟨o, ls, x, t, hz⟩ := h
  exact ⟨o, _, hz⟩

theorem sk_e2 (z : List Bool) (h : SK z) : IsE2 z := by
  have ⟨o, ls, x, t, hz⟩ := h
  exact ⟨o, cCl ls, _, hz⟩

theorem sk_e3 (z : List Bool) (h : SK z) : IsE3 z := by
  have ⟨o, ls, x, t, hz⟩ := h
  exact ⟨o, cCl ls, x, _, hz⟩

theorem sk_d (z : List Bool) (h : SK z) : IsE3 (sE z) := by
  have ⟨o, ls, x, t, hz⟩ := h
  rw [hz]
  show IsE3 (sE (enc o (enc (cCl ls) (enc x (enc (tr t) [])))))
  rw [sE_enc]
  exact ⟨cCl ls, x, tr t, [], rfl⟩

theorem p3_of (z : List Bool) (h : SK z) (w : List Bool) : P3 (enc (dp 1 (hK z)) (enc (xK z) (enc w []))) := by
  have ⟨o, ls, x, t, hz⟩ := h
  have ⟨v, hv⟩ := dh ls
  refine ⟨v, xK z, w, [], ?_⟩
  rw [hz, hK_st, hv]

theorem cf_gK : CompF SK gK := by
  have cO : CompF SK fE := cf_mono IsE SK fE cf_fst sk_e
  have cC : CompF SK (fun z => fE (sE z)) := cf_mono IsE2 SK _ cf_snd sk_e2
  have cX : CompF SK xK := cf_mono IsE3 SK _ cf_third sk_e3
  have cT : CompF SK tK :=
    cf_comp SK IsE3 sE (fun w => fE (sE (sE w))) (cf_mono IsE SK sE cf_drop sk_e) cf_third sk_d
  have cH : CompF SK hK := cf_comp SK (fun _ => True) (fun z => fE (sE z)) fET cC cf_fET (fun _ _ => True.intro)
  have c2 : CompF SK (fun _ => tr 2) := cf_ext SK _ _ (cf_app2 SK _ _ (cf_one SK) (cf_one SK)) (fun _ _ => rfl)
  have cD1 : CompF SK (fun z => dp 1 (hK z)) :=
    cf_dp2 SK (fun _ => tr 1) hK (cf_one SK) cH (fun _ => 1) (fun _ _ => rfl)
  have cCP : CompF SK (fun z => tk 2 (tr 1 ++ hK z)) :=
    cf_tk2 SK (fun _ => tr 2) (fun z => tr 1 ++ hK z) c2 (cf_app2 SK _ _ (cf_one SK) cH) (fun _ => 2) (fun _ _ => rfl)
  have cW : CompF SK (fun z => wrF (enc (dp 1 (hK z)) (enc (xK z) (enc (tk 2 (tr 1 ++ hK z)) [])))) :=
    cf_comp SK P3 _ wrF (cf_cons2 SK _ _ cD1 (cf_pair SK _ _ cX cCP)) cf_wrC (fun z h => p3_of z h _)
  have cPos : CompF SK (fun z => posF (hK z) (xK z) (tK z)) := cf_cons2 SK _ _ cT cW
  have cLH : CompF SK (fun z => tr (hK z).length) :=
    cf_comp SK (fun _ => True) hK (fun y => tr y.length) cH (cf_len _) (fun _ _ => True.intro)
  have cDE : CompF SK (fun z => dp (hK z).length (tr 1)) :=
    cf_dp2 SK _ (fun _ => tr 1) cLH (cf_one SK) (fun z => (hK z).length) (fun _ _ => rfl)
  have cK : CompF SK (fun z => tr (kF (hK z))) :=
    cf_comp SK (fun _ => True) (fun z => dp (hK z).length (tr 1)) (fun y => tr y.length) cDE (cf_len _)
      (fun _ _ => True.intro)
  have cPiece : CompF SK (fun z => selE (enc (posF (hK z) (xK z) (tK z)) []) [] (kF (hK z)) 0) :=
    cf_selS SK (fun z => enc (posF (hK z) (xK z) (tK z)) []) (fun _ => []) (fun z => kF (hK z)) (fun _ => 0)
      (cf_cons2 SK _ _ cPos (cf_nil SK)) (cf_nil SK) cK (cf_nil SK)
  have cT1 : CompF SK (fun z => tk 1 (hK z)) := cf_tk2 SK (fun _ => tr 1) hK (cf_one SK) cH (fun _ => 1) (fun _ _ => rfl)
  have cBL : CompF SK (fun z => tr (tr (bitv (beqL (tk 1 (hK z)) (tr 1)))).length) :=
    cf_comp SK (fun _ => True) (fun z => tr (bitv (beqL (tk 1 (hK z)) (tr 1)))) (fun y => tr y.length)
      (cf_eq2 SK _ _ cT1 (cf_one SK)) (cf_len _) (fun _ _ => True.intro)
  have cY : CompF SK (fun _ => tr 1 ++ tk 1 (enc (tr 1) [])) :=
    cf_app2 SK _ _ (cf_one SK)
      (cf_tk2 SK (fun _ => tr 1) (fun _ => enc (tr 1) []) (cf_one SK) (cf_cons2 SK _ _ (cf_one SK) (cf_nil SK))
        (fun _ => 1) (fun _ _ => rfl))
  have cNeg : CompF SK (fun z => negF (hK z)) :=
    cf_selS SK (fun _ => tr 2) (fun _ => tr 1 ++ tk 1 (enc (tr 1) []))
      (fun z => (tr (bitv (beqL (tk 1 (hK z)) (tr 1)))).length) (fun _ => 0) c2 cY cBL (cf_nil SK)
  have cX2 : CompF SK (fun z => x2F (hK z) (xK z)) :=
    cf_comp SK P3 _ wrF (cf_cons2 SK _ _ cD1 (cf_pair SK _ _ cX cNeg)) cf_wrC (fun z h => p3_of z h _)
  have cXS : CompF SK (fun z => selE (x2F (hK z) (xK z)) (xK z) (kF (hK z)) 0) :=
    cf_selS SK (fun z => x2F (hK z) (xK z)) xK (fun z => kF (hK z)) (fun _ => 0) cX2 cX cK (cf_nil SK)
  have cTl : CompF SK (fun z => sET (fE (sE z))) :=
    cf_comp SK (fun _ => True) (fun z => fE (sE z)) sET cC cf_sET (fun _ _ => True.intro)
  exact cf_ext SK _ _
    (cf_cons2 SK _ _ (cf_app2 SK _ _ cO cPiece)
      (cf_cons2 SK _ _ cTl (cf_cons2 SK _ _ cXS (cf_cons2 SK _ _ cT (cf_nil SK)))))
    (fun _ _ => rfl)

def tkL : Nat -> Clause -> Clause
  | 0, [] => []
  | 0, _ :: _ => []
  | _ + 1, [] => []
  | i + 1, l :: ls => l :: tkL i ls

def dpL : Nat -> Clause -> Clause
  | 0, [] => []
  | 0, l :: ls => l :: ls
  | _ + 1, [] => []
  | i + 1, _ :: ls => dpL i ls

def rhoK (rho : Asg) : Clause -> Asg
  | [] => rho
  | l :: ls => rhoK (upd rho l.2 (!l.1)) ls

theorem tkL_nil : forall i : Nat, tkL i [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem dpL_nil : forall i : Nat, dpL i [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem dpL0 : forall ls : Clause, dpL 0 ls = ls
  | [] => rfl
  | _ :: _ => rfl

theorem tkL0 : forall ls : Clause, tkL 0 ls = []
  | [] => rfl
  | _ :: _ => rfl

/-- The loop after i steps. -/
theorem pref (n : Nat) (t : Nat) : forall (i : Nat) (ls : Clause), AllB n ls -> forall (rho : Asg) (o : List Bool),
    iterL gK i (stK o ls (vC rho n) t) =
      stK (o ++ cList (cE n) (kids t rho (tkL i ls))) (dpL i ls) (vC (rhoK rho (tkL i ls)) n) t
  | 0, ls, _, rho, o => by
    rw [tkL0, dpL0]
    exact congrArg (fun u => stK u ls (vC rho n) t) (Found.Owf125.app_nil' o).symm
  | i + 1, [], _, rho, o => by
    show iterL gK i (gK (stK o [] (vC rho n) t)) = _
    rw [gK_nil, pref n t i [] True.intro rho o, tkL_nil i, dpL_nil i]
    try rfl
  | i + 1, l :: ls, h, rho, o => by
    show iterL gK i (gK (stK o (l :: ls) (vC rho n) t)) =
      stK (o ++ enc (cE n (t, upd rho l.2 l.1)) (cList (cE n) (kids t (upd rho l.2 (!l.1)) (tkL i ls)))) (dpL i ls)
        (vC (rhoK (upd rho l.2 (!l.1)) (tkL i ls)) n) t
    rw [gK_cons, (wr_vC rho l.1 n l.2 h.1).symm, (wr_vC rho (!l.1) n l.2 h.1).symm,
      pref n t i ls h.2 (upd rho l.2 (!l.1)) (o ++ enc (enc (tr t) (vC (upd rho l.2 l.1) n)) [])]
    exact congrArg (fun u => stK u (dpL i ls) (vC (rhoK (upd rho l.2 (!l.1)) (tkL i ls)) n) t)
      (app_enc o (cE n (t, upd rho l.2 l.1)) _)

theorem full : forall (i : Nat) (ls : Clause), ls.length <= i -> tkL i ls = ls /\ dpL i ls = []
  | i, [], _ => ⟨tkL_nil i, dpL_nil i⟩
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, l :: ls, h => by
    have ⟨a, b⟩ := full i ls (Nat.le_of_succ_le_succ h)
    refine ⟨?_, b⟩
    show l :: tkL i ls = l :: ls
    rw [a]

theorem m1 (a M : Nat) : (a + 1) * M = M + a * M := by lib_nat

theorem len_kids (n t : Nat) : forall (ls : Clause) (rho : Asg),
    (cList (cE n) (kids t rho ls)).length = ls.length * (t + t + 2 + (n + n) + (t + t + 2 + (n + n)) + 2)
  | [], _ => (Nat.zero_mul _).symm
  | l :: ls, rho => by
    show (enc (cE n (t, upd rho l.2 l.1)) (cList (cE n) (kids t (upd rho l.2 (!l.1)) ls))).length = _
    rw [enc_len, len_kids n t ls (upd rho l.2 (!l.1))]
    have e : (cE n (t, upd rho l.2 l.1)).length = t + t + 2 + (n + n) := by
      show (enc (tr t) (vC (upd rho l.2 l.1) n)).length = _
      rw [enc_len, tr_len, len_vC]
    rw [e]
    exact (m1 ls.length _).symm

theorem len_tkL : forall (i : Nat) (ls : Clause), (tkL i ls).length <= ls.length
  | 0, [] => Nat.le_refl 0
  | 0, _ :: _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl 0
  | i + 1, _ :: ls => Nat.succ_le_succ (len_tkL i ls)

theorem len_dpL : forall (i : Nat) (ls : Clause), (cCl (dpL i ls)).length <= (cCl ls).length
  | 0, [] => Nat.le_refl 0
  | 0, _ :: _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl 0
  | i + 1, l :: ls => Nat.le_trans (len_dpL i ls) (len_tl (l :: ls))

theorem e4 (C n t : Nat) :
    C + C + 2 + (n + n + (n + n) + 2 + (t + t + 2 + 0)) + (C + C + 2 + (n + n + (n + n) + 2 + (t + t + 2 + 0))) =
      (t + t + 2 + (n + n) + (t + t + 2 + (n + n)) + 2) + (C + C + C + C + (n + n + n + n) + 6) := by lib_nat

theorem e5 (L : Nat) : L * (L + L) + L * (L + L) = 4 * (L * L) := by lib_nat

theorem e6 (a b : Nat) : a + 2 + b = a + b + 2 := by lib_nat

/-- The states of the loop are at most quadratic in the input. -/
theorem st_bound (n t i : Nat) (ls : Clause) (h : AllB n ls) (rho : Asg) :
    (iterL gK i (stK [] ls (vC rho n) t)).length <=
      pe (.add (.add (.mul (.c 4) (.mul .x .x)) .x) (.c 2)) (enc (cCl ls) (enc (vC rho n) (enc (tr t) []))).length := by
  rw [pref n t i ls h rho []]
  have eL : (enc (cCl ls) (enc (vC rho n) (enc (tr t) []))).length =
      (cCl ls).length + (cCl ls).length + 2 + (n + n + (n + n) + 2 + (t + t + 2 + 0)) := by
    rw [enc_len, enc_len, enc_len, len_vC, tr_len]
    try rfl
  generalize hL : (enc (cCl ls) (enc (vC rho n) (enc (tr t) []))).length = L
  have hCL : (cCl ls).length <= L := by
    rw [← hL, eL]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))
  have hM : t + t + 2 + (n + n) + (t + t + 2 + (n + n)) + 2 <= L + L := by
    rw [← hL, eL, e4]
    exact Nat.le_add_right _ _
  have hm : (tkL i ls).length <= L := Nat.le_trans (len_tkL i ls) (Nat.le_trans (len_cCl ls) hCL)
  have ho : (cList (cE n) (kids t rho (tkL i ls))).length <= L * (L + L) := by
    rw [len_kids]
    exact Nat.mul_le_mul hm hM
  have hR : (enc (cCl (dpL i ls)) (enc (vC (rhoK rho (tkL i ls)) n) (enc (tr t) []))).length <= L := by
    rw [← hL, eL, enc_len, enc_len, enc_len, len_vC, tr_len]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (len_dpL i ls) (len_dpL i ls)) 2) _
  show (enc ([] ++ cList (cE n) (kids t rho (tkL i ls)))
      (enc (cCl (dpL i ls)) (enc (vC (rhoK rho (tkL i ls)) n) (enc (tr t) [])))).length <= 4 * (L * L) + L + 2
  rw [enc_len, ← e6 (4 * (L * L)) L]
  have hoo := Nat.add_le_add ho ho
  rw [e5] at hoo
  exact Nat.add_le_add (Nat.add_le_add_right hoo 2) hR

def RK (z : List Bool) : Prop :=
  Exists fun ls => Exists fun rho => Exists fun n => Exists fun t =>
    AllB n ls /\ z = enc (cCl ls) (enc (vC rho n) (enc (tr t) []))

def kdF (z : List Bool) : List Bool := fE (iterL gK (fE z).length (enc [] z))

theorem rk_e (z : List Bool) (h : RK z) : IsE z := by
  have ⟨ls, rho, n, t, _, hz⟩ := h
  exact ⟨cCl ls, _, hz⟩

theorem cf_kdF : CompF RK kdF := by
  have cI : CompF RK (fun z => iterL gK (fE z).length (enc [] z)) := by
    refine cf_iterG RK SK gK (fun z => enc [] z) (fun z => tr (fE z).length) (fun z => (fE z).length) cf_gK
      (cf_cons2 RK _ _ (cf_nil RK) (cf_id RK))
      (cf_comp RK (fun _ => True) fE (fun y => tr y.length) (cf_mono IsE RK fE cf_fst rk_e) (cf_len _)
        (fun _ _ => True.intro))
      (fun _ _ => rfl) (.add (.add (.mul (.c 4) (.mul .x .x)) .x) (.c 2)) ?_
    intro z hz i _
    have ⟨ls, rho, n, t, h, he⟩ := hz
    have e0 : enc [] z = stK [] ls (vC rho n) t := congrArg (enc []) he
    show SK (iterL gK i (enc [] z)) /\
      (iterL gK i (enc [] z)).length <= pe (.add (.add (.mul (.c 4) (.mul .x .x)) .x) (.c 2)) z.length
    rw [e0]
    refine And.intro ?_ (by rw [he]; exact st_bound n t i ls h rho)
    rw [pref n t i ls h rho []]
    exact ⟨_, _, _, _, rfl⟩
  exact cf_comp RK IsE _ fE cI cf_fst (fun z hz => by
    have ⟨ls, rho, n, t, h, he⟩ := hz
    have e0 : enc [] z = stK [] ls (vC rho n) t := congrArg (enc []) he
    show IsE (iterL gK (fE z).length (enc [] z))
    rw [e0, pref n t _ ls h rho []]
    exact sk_e _ ⟨_, _, _, _, rfl⟩)

/-- The value: the list code of the children of (t, rho) over the clause. -/
theorem kdF_val (rho : Asg) (n t : Nat) (ls : Clause) (h : AllB n ls) :
    kdF (enc (cCl ls) (enc (vC rho n) (enc (tr t) []))) = cList (cE n) (kids t rho ls) := by
  show fE (iterL gK (fE (enc (cCl ls) (enc (vC rho n) (enc (tr t) [])))).length
    (enc [] (enc (cCl ls) (enc (vC rho n) (enc (tr t) []))))) = _
  rw [fE_enc]
  show fE (iterL gK (cCl ls).length (stK [] ls (vC rho n) t)) = _
  rw [pref n t _ ls h rho [], (full _ ls (len_cCl ls)).1]
  exact fE_enc _ _

end Found.Pnp622
#print axioms Found.Pnp622.dp1
#print axioms Found.Pnp622.tk1
#print axioms Found.Pnp622.cell_pos
#print axioms Found.Pnp622.neg_val
#print axioms Found.Pnp622.gK_gen
#print axioms Found.Pnp622.gK_nil
#print axioms Found.Pnp622.gK_cons
#print axioms Found.Pnp622.hK_st
#print axioms Found.Pnp622.xK_st
#print axioms Found.Pnp622.tK_st
#print axioms Found.Pnp622.dh
#print axioms Found.Pnp622.sk_e
#print axioms Found.Pnp622.sk_e2
#print axioms Found.Pnp622.sk_e3
#print axioms Found.Pnp622.sk_d
#print axioms Found.Pnp622.p3_of
#print axioms Found.Pnp622.cf_gK
#print axioms Found.Pnp622.tkL_nil
#print axioms Found.Pnp622.dpL_nil
#print axioms Found.Pnp622.dpL0
#print axioms Found.Pnp622.tkL0
#print axioms Found.Pnp622.pref
#print axioms Found.Pnp622.full
#print axioms Found.Pnp622.m1
#print axioms Found.Pnp622.len_kids
#print axioms Found.Pnp622.len_tkL
#print axioms Found.Pnp622.len_dpL
#print axioms Found.Pnp622.e4
#print axioms Found.Pnp622.e5
#print axioms Found.Pnp622.e6
#print axioms Found.Pnp622.st_bound
#print axioms Found.Pnp622.rk_e
#print axioms Found.Pnp622.cf_kdF
#print axioms Found.Pnp622.kdF_val
