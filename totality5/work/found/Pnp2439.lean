/-
  T330 piece 2439. found/Pnp2439 -- one step of the layer loop of LF (item (iv), step (c)).

  The loop state stL o r c holds the output bits o so far, the rest r of the current layer and the context
  c = ctx tab t (the table and t in unary). One step gL reads the block tk t r, computes its index val as a unary
  number (Owf305.cf_val on the block with the clock 2^|block|), looks the bit up in the table and appends it, and drops
  the block. On the empty rest the appended part is tk 0 _ = [] and the state does not change (gL_nil); on a rest of
  length at least t >= 1 it appends tabF tab (tk t r) (gL_cons). gL is computed on the states whose table has length
  2^t (cf_gL).
    * ctx, stL, Rr, Cc, Tab, Tt, Blk, Idx, Bit, Gd, gL, SL, tk0, dp_nil, binV_val, tk1_dp, tr_tr, pj, gL_nil, gL_cons,
      cf_gL.
  CIC dependence: none.
-/
import found.Pnp2438
import found.Owf305
import found.Pnp1020
import found.Pnp265
import lib.Semi

namespace Found.Pnp2439

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf295 (val)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE IsE2 fE sE fE_enc sE_enc cf_fst)
open Found.Owf221 (IsE3 cf_snd cf_third)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Pnp191 (asg)
open Found.Pnp2435 (tabF binV)

def ctx (tab : List Bool) (t : Nat) : List Bool := enc tab (enc (tr t) [])
def stL (o r c : List Bool) : List Bool := enc o (enc r (enc c []))

def Rr (z : List Bool) : List Bool := fE (sE z)
def Cc (z : List Bool) : List Bool := fE (sE (sE z))
def Tab (z : List Bool) : List Bool := fE (Cc z)
def Tt (z : List Bool) : List Bool := fE (sE (Cc z))
def Blk (z : List Bool) : List Bool := tk (Tt z).length (Rr z)
def Idx (z : List Bool) : List Bool := tr (val (fE (enc (Blk z) (tr (pow2 (Blk z).length)))))
def Bit (z : List Bool) : List Bool := tk 1 (dp (Idx z).length (Tab z))
def Gd (z : List Bool) : List Bool := tk (tk 1 (Rr z)).length (Bit z)
def gL (z : List Bool) : List Bool := enc (fE z ++ Gd z) (enc (dp (Tt z).length (Rr z)) (enc (Cc z) []))

/-- The loop states: the table has length 2^t. -/
def SL (z : List Bool) : Prop :=
  Exists fun o => Exists fun r => Exists fun tab => Exists fun t => z = stL o r (ctx tab t) /\ tab.length = pow2 t

theorem tk0 : forall l : List Bool, tk 0 l = []
  | [] => rfl
  | _ :: _ => rfl

theorem dp_nil : forall n : Nat, dp n [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem binV_val : forall l : List Bool, binV l = val l
  | [] => rfl
  | false :: l => by
    show 2 * binV l = val l + val l
    rw [binV_val l, Nat.mul_comm, Found.Pnp2438.ar_dbl]
  | true :: l => by
    show 2 * binV l + 1 = val l + val l + 1
    rw [binV_val l, Nat.mul_comm, Found.Pnp2438.ar_dbl]

theorem tk1_dp : forall (i : Nat) (l : List Bool), i < l.length -> tk 1 (dp i l) = [asg l i]
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, b :: l, _ => by
    show tk 1 (b :: l) = [b]
    show b :: tk 0 l = [b]
    rw [tk0]
  | i + 1, _ :: l, h => tk1_dp i l (Nat.lt_of_succ_lt_succ h)

theorem tr_tr (n : Nat) : tr (tr n).length = tr n := by rw [tr_len]

theorem pj (o r tab : List Bool) (t : Nat) : fE (stL o r (ctx tab t)) = o /\ Rr (stL o r (ctx tab t)) = r /\
    Cc (stL o r (ctx tab t)) = ctx tab t /\ Tab (stL o r (ctx tab t)) = tab /\ Tt (stL o r (ctx tab t)) = tr t := by
  have e1 : fE (stL o r (ctx tab t)) = o := fE_enc _ _
  have e2 : Rr (stL o r (ctx tab t)) = r := by
    show fE (sE (enc o (enc r (enc (ctx tab t) [])))) = r
    rw [sE_enc, fE_enc]
  have e3 : Cc (stL o r (ctx tab t)) = ctx tab t := by
    show fE (sE (sE (enc o (enc r (enc (ctx tab t) []))))) = ctx tab t
    rw [sE_enc, sE_enc, fE_enc]
  refine ⟨e1, e2, e3, ?_, ?_⟩
  · show fE (Cc (stL o r (ctx tab t))) = tab
    rw [e3]
    exact fE_enc _ _
  · show fE (sE (Cc (stL o r (ctx tab t)))) = tr t
    rw [e3]
    show fE (sE (enc tab (enc (tr t) []))) = tr t
    rw [sE_enc, fE_enc]

theorem gL_nil (o tab : List Bool) (t : Nat) : gL (stL o [] (ctx tab t)) = stL o [] (ctx tab t) := by
  have ⟨p1, p2, p3, _, _⟩ := pj o [] tab t
  show enc (fE (stL o [] (ctx tab t)) ++ tk (tk 1 (Rr (stL o [] (ctx tab t)))).length (Bit (stL o [] (ctx tab t))))
    (enc (dp (Tt (stL o [] (ctx tab t))).length (Rr (stL o [] (ctx tab t)))) (enc (Cc (stL o [] (ctx tab t))) [])) = _
  rw [p1, p2, p3, dp_nil]
  show enc (o ++ tk 0 _) _ = _
  rw [tk0, Found.Owf125.app_nil']
  rfl

theorem gL_cons (o r tab : List Bool) (t : Nat) (ht : 1 <= t) (hr : t <= r.length) (hT : tab.length = pow2 t) :
    gL (stL o r (ctx tab t)) = stL (o ++ [tabF tab (tk t r)]) (dp t r) (ctx tab t) := by
  have ⟨p1, p2, p3, p4, p5⟩ := pj o r tab t
  obtain ⟨c, hc⟩ := Found.Pnp2413.le_split t r.length hr
  have hb : (tk t r).length = t := Found.Owf37.len_tk t c r (by rw [hc, Nat.add_comm])
  have h1 : (tk 1 r).length = 1 := by
    cases r with
    | nil => exact absurd hr (Nat.not_le_of_gt ht)
    | cons b l => show (b :: tk 0 l).length = 1; rw [tk0]; rfl
  have hv : val (tk t r) < tab.length := by
    rw [hT]
    have a := Found.Pnp265.val_lt (tk t r)
    rw [hb] at a
    exact a
  show enc (fE (stL o r (ctx tab t)) ++ tk (tk 1 (Rr (stL o r (ctx tab t)))).length
      (tk 1 (dp (tr (val (fE (enc (tk (Tt (stL o r (ctx tab t))).length (Rr (stL o r (ctx tab t))))
        (tr (pow2 (tk (Tt (stL o r (ctx tab t))).length (Rr (stL o r (ctx tab t)))).length)))))).length
        (Tab (stL o r (ctx tab t))))))
    (enc (dp (Tt (stL o r (ctx tab t))).length (Rr (stL o r (ctx tab t)))) (enc (Cc (stL o r (ctx tab t))) [])) = _
  rw [p1, p2, p3, p4, p5, tr_len, fE_enc, tr_len, h1, tk1_dp _ tab hv]
  show enc (o ++ tk 1 [asg tab (val (tk t r))]) _ = enc (o ++ [asg tab (binV (tk t r))]) _
  rw [binV_val]
  rfl

theorem le_encL (x y : List Bool) : x.length <= (enc x y).length := by
  rw [enc_len]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))

theorem le_encR (x y : List Bool) : y.length <= (enc x y).length := by
  rw [enc_len]
  exact Nat.le_add_left _ _

theorem tab_le (o r tab : List Bool) (t : Nat) : tab.length <= (stL o r (ctx tab t)).length :=
  Nat.le_trans (le_encL tab _) (Nat.le_trans (le_encL (ctx tab t) [])
    (Nat.le_trans (le_encR r _) (le_encR o _)))

theorem tkL : forall (n : Nat) (l : List Bool), (tk n l).length <= n
  | 0, [] => Nat.le_refl 0
  | 0, _ :: _ => Nat.le_refl 0
  | _ + 1, [] => Nat.zero_le _
  | n + 1, _ :: l => Nat.succ_le_succ (tkL n l)

theorem cf_lenOf (R : List Bool -> Prop) (X : List Bool -> List Bool) (cX : CompF R X) :
    CompF R (fun z => tr (X z).length) :=
  cf_comp R (fun _ => True) X _ cX (Found.Owf222.cf_len _) (fun _ _ => True.intro)

theorem cf_gL : CompF SL gL := by
  have h1 : forall z, SL z -> IsE z := fun z ⟨o, _, _, _, e, _⟩ => ⟨o, _, e⟩
  have h2 : forall z, SL z -> IsE2 z := fun z ⟨o, r, _, _, e, _⟩ => ⟨o, r, _, e⟩
  have h3 : forall z, SL z -> IsE3 z := fun z ⟨o, r, tab, t, e, _⟩ => ⟨o, r, ctx tab t, [], e⟩
  have cO : CompF SL fE := cf_mono IsE SL fE cf_fst h1
  have cR : CompF SL Rr := cf_ext SL _ Rr (cf_mono IsE2 SL _ cf_snd h2) (fun _ _ => rfl)
  have cC : CompF SL Cc := cf_ext SL _ Cc (cf_mono IsE3 SL _ cf_third h3) (fun _ _ => rfl)
  have cTab : CompF SL Tab := cf_comp SL IsE Cc fE cC cf_fst (fun z hz => by
    have ⟨o, r, tab, t, e, _⟩ := hz
    rw [e, (pj o r tab t).2.2.1]
    exact ⟨tab, _, rfl⟩)
  have cTt : CompF SL Tt := cf_comp SL IsE2 Cc (fun z => fE (sE z)) cC cf_snd (fun z hz => by
    have ⟨o, r, tab, t, e, _⟩ := hz
    rw [e, (pj o r tab t).2.2.1]
    exact ⟨tab, tr t, [], rfl⟩)
  have hk : forall z, SL z -> Tt z = tr (Tt z).length := fun z hz => by
    have ⟨o, r, tab, t, e, _⟩ := hz
    rw [e, (pj o r tab t).2.2.2.2, tr_tr]
  have cBlk : CompF SL Blk :=
    cf_ext SL _ _ (cf_tk2 SL Tt Rr cTt cR (fun z => (Tt z).length) hk) (fun _ _ => rfl)
  have cLB : CompF SL (fun z => tr (Blk z).length) := cf_lenOf SL Blk cBlk
  have cClk : CompF SL (fun z => tr (pow2 (Blk z).length)) :=
    Found.Pnp1020.cf_pow2 SL (fun z => (Blk z).length) cLB .x (fun z hz => by
      have ⟨o, r, tab, t, e, hT⟩ := hz
      rw [e]
      show pow2 (tk (Tt (stL o r (ctx tab t))).length (Rr (stL o r (ctx tab t)))).length <= (stL o r (ctx tab t)).length
      rw [(pj o r tab t).2.2.2.2, (pj o r tab t).2.1, tr_len]
      refine Nat.le_trans (Found.Owf46.pow2_mono _ _ (tkL t r)) ?_
      rw [← hT]
      exact tab_le o r tab t)
  have cQ : CompF SL (fun z => enc (Blk z) (tr (pow2 (Blk z).length))) := cf_cons2 SL _ _ cBlk cClk
  have cIdx : CompF SL Idx :=
    cf_ext SL _ _ (cf_comp SL Found.Owf305.IsQ _ (fun w => tr (val (fE w))) cQ Found.Owf305.cf_val
      (fun z _ => ⟨Blk z, rfl⟩)) (fun _ _ => rfl)
  have cDI : CompF SL (fun z => dp (Idx z).length (Tab z)) :=
    cf_dp2 SL Idx Tab cIdx cTab (fun z => (Idx z).length) (fun z _ => (tr_tr _).symm)
  have cBit : CompF SL Bit :=
    cf_ext SL _ _ (cf_tk2 SL (fun _ => tr 1) _ (cf_one SL) cDI (fun _ => 1) (fun _ _ => rfl)) (fun _ _ => rfl)
  have cT1 : CompF SL (fun z => tk 1 (Rr z)) := cf_tk2 SL (fun _ => tr 1) Rr (cf_one SL) cR (fun _ => 1) (fun _ _ => rfl)
  have cGd : CompF SL Gd :=
    cf_ext SL _ _ (cf_tk2 SL (fun z => tr (tk 1 (Rr z)).length) Bit (cf_lenOf SL _ cT1) cBit
      (fun z => (tk 1 (Rr z)).length) (fun _ _ => rfl)) (fun _ _ => rfl)
  have cDp : CompF SL (fun z => dp (Tt z).length (Rr z)) := cf_dp2 SL Tt Rr cTt cR (fun z => (Tt z).length) hk
  exact cf_ext SL _ gL (cf_cons2 SL _ _ (cf_app2 SL _ _ cO cGd) (cf_cons2 SL _ _ cDp (cf_cons2 SL _ _ cC (cf_nil SL))))
    (fun _ _ => rfl)

end Found.Pnp2439

#print axioms Found.Pnp2439.tk0
#print axioms Found.Pnp2439.dp_nil
#print axioms Found.Pnp2439.binV_val
#print axioms Found.Pnp2439.tk1_dp
#print axioms Found.Pnp2439.tr_tr
#print axioms Found.Pnp2439.pj
#print axioms Found.Pnp2439.gL_nil
#print axioms Found.Pnp2439.gL_cons
#print axioms Found.Pnp2439.le_encL
#print axioms Found.Pnp2439.le_encR
#print axioms Found.Pnp2439.tab_le
#print axioms Found.Pnp2439.tkL
#print axioms Found.Pnp2439.cf_lenOf
#print axioms Found.Pnp2439.cf_gL
