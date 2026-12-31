/-
  T330 piece 255. found/Pnp255 -- the lenient interpreted step (route W, W3 step U4 (b)).

  The step of Pnp249 depends on the state only through its parts and the code at pc. Written
  with the code as an argument (stepK), it is the step of Pnp249 for the code codeE, and the
  lenient step for the lenient code codeL (Pnp254.fetchL). The lenient step is computed on every
  state SL whose register list is longer than its (arbitrary) code string, and equals the step
  of Pnp249 on coded states with pc <= |P|.
    * SL, sl_vals, codeL, stepK, stepE_K, stepL, stepL_eq;
    * rdL, wrL, cf_stepL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp254

namespace Found.Pnp255

open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf308 (lead cf_lead)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_mono cf_comp)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf274 (cf_cons2 cf_app2 cf_one)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Pnp238 (readUn encP)
open Found.Pnp240 (cf_ru2)
open Found.Pnp241 (selE wF bitA bitB)
open Found.Pnp243 (encR RR readF cf_read)
open Found.Pnp244 (WR writeF cf_write)
open Found.Pnp246 (SE pcE pE rE codeE se_vals dp_len lead_le ru2_len)
open Found.Pnp249 (stepE)
open Found.Pnp254 (FL fetchL fetchL_val fetchL_len cf_fetchL len_wF)

def SL (z : List Bool) : Prop :=
  Exists fun pc : Nat => Exists fun c : List Bool => Exists fun rs : List (List Bool) =>
    c.length < rs.length /\ z = enc (tr pc) (enc c (encR rs))

theorem sl_vals (pc : Nat) (c : List Bool) (rs : List (List Bool)) :
    pcE (enc (tr pc) (enc c (encR rs))) = tr pc /\ pE (enc (tr pc) (enc c (encR rs))) = c /\
    rE (enc (tr pc) (enc c (encR rs))) = encR rs := by
  refine And.intro (fE_enc _ _) (And.intro ?_ ?_)
  · show fE (sE (enc (tr pc) (enc c (encR rs)))) = c
    rw [sE_enc, fE_enc]
  · show sE (sE (enc (tr pc) (enc c (encR rs)))) = encR rs
    rw [sE_enc, sE_enc]

def codeL (z : List Bool) : List Bool := fetchL (enc (pcE z) (pE z))

theorem codeL_len (pc : Nat) (c : List Bool) (rs : List (List Bool)) :
    (codeL (enc (tr pc) (enc c (encR rs)))).length <= c.length := by
  show (fetchL (enc (pcE _) (pE _))).length <= _
  rw [(sl_vals pc c rs).1, (sl_vals pc c rs).2.1]
  exact fetchL_len pc c

def curK (z k : List Bool) : List Bool := readF (enc (tr (lead (wF k))) (rE z))
def w1K (k : List Bool) : List Bool := (readUn (wF k)).2
def w2K (k : List Bool) : List Bool := (readUn (w1K k)).2
def w3K (k : List Bool) : List Bool := (readUn (w2K k)).2
def pushK (z k : List Bool) : List Bool :=
  enc (true :: pcE z) (writeF (enc (tr (lead (wF k))) (enc (tk 1 (readUn (wF k)).2 ++ curK z k) (rE z))))
def popK (z k : List Bool) : List Bool :=
  enc (selE (tr (lead (w1K k))) (selE (tr (lead (w2K k))) (tr (lead (w3K k))) (lead (tk 1 (curK z k))) 0)
      (tk 1 (curK z k)).length 0)
    (writeF (enc (tr (lead (wF k))) (enc (dp 1 (curK z k)) (rE z))))
def jmpK (z k : List Bool) : List Bool := enc (tr (lead (wF k))) (rE z)
def haltK (z : List Bool) : List Bool := enc (pcE z) (rE z)
def stepK (z k : List Bool) : List Bool :=
  selE (selE (pushK z k) (popK z k) (bitB k) 0) (selE (jmpK z k) (haltK z) (bitB k) 0) (bitA k) 0

theorem stepE_K (z : List Bool) : stepE z = stepK z (codeE z) := rfl

def stepL (z : List Bool) : List Bool := stepK z (codeL z)

theorem stepL_eq (pc : Nat) (P : List Ins) (rs : List (List Bool)) (h : pc <= P.length) :
    stepL (SE pc P rs) = stepE (SE pc P rs) := by
  have e : codeL (SE pc P rs) = codeE (SE pc P rs) := by
    show fetchL (enc (pcE (SE pc P rs)) (pE (SE pc P rs))) = _
    rw [(se_vals pc P rs h).1, (se_vals pc P rs h).2.1, (se_vals pc P rs h).2.2.2]
    exact fetchL_val pc P h
  show stepK (SE pc P rs) (codeL (SE pc P rs)) = stepK (SE pc P rs) (codeE (SE pc P rs))
  rw [e]

theorem sl_isE (z : List Bool) (h : SL z) : IsE z :=
  match h with
  | Exists.intro pc (Exists.intro _ (Exists.intro _ hr)) => Exists.intro (tr pc) (Exists.intro _ hr.2)

theorem sl_isE2 (z : List Bool) (h : SL z) : IsE (sE z) :=
  match h with
  | Exists.intro pc (Exists.intro c (Exists.intro rs hr)) => by
    rw [hr.2, sE_enc]; exact Exists.intro c (Exists.intro _ rfl)

theorem cf_pcL : CompF SL pcE := cf_mono IsE SL fE cf_fst sl_isE
theorem cf_sL : CompF SL sE := cf_mono IsE SL sE cf_drop sl_isE
theorem cf_pL : CompF SL pE := cf_comp SL IsE sE fE cf_sL cf_fst sl_isE2
theorem cf_rL : CompF SL rE := cf_comp SL IsE sE sE cf_sL cf_drop sl_isE2

theorem cf_codeL : CompF SL codeL :=
  cf_comp SL FL (fun z => enc (pcE z) (pE z)) fetchL (cf_cons2 SL pcE pE cf_pcL cf_pL) cf_fetchL
    (fun z hz =>
      match hz with
      | Exists.intro pc (Exists.intro c (Exists.intro rs hr)) => by
        rw [hr.2, (sl_vals pc c rs).1, (sl_vals pc c rs).2.1]
        exact Exists.intro pc (Exists.intro c rfl))

/-- A part of the lenient code no longer than the code string names an existing register. -/
def Short (f : List Bool -> List Bool) : Prop :=
  forall pc c rs, (f (enc (tr pc) (enc c (encR rs)))).length <= c.length

theorem rdL (f : List Bool -> List Bool) (hf : Short f) :
    forall z, SL z -> RR (enc (tr (lead (f z))) (rE z)) := fun z hz =>
  match hz with
  | Exists.intro pc (Exists.intro c (Exists.intro rs hr)) => by
    rw [hr.2, (sl_vals pc c rs).2.2]
    exact Exists.intro _ (Exists.intro rs (And.intro
      (Nat.lt_of_le_of_lt (Nat.le_trans (lead_le _) (hf pc c rs)) hr.1) rfl))

theorem wrL (f v : List Bool -> List Bool) (hf : Short f) :
    forall z, SL z -> WR (enc (tr (lead (f z))) (enc (v z) (rE z))) := fun z hz =>
  match hz with
  | Exists.intro pc (Exists.intro c (Exists.intro rs hr)) => by
    rw [hr.2, (sl_vals pc c rs).2.2]
    exact Exists.intro _ (Exists.intro _ (Exists.intro rs (And.intro
      (Nat.lt_of_le_of_lt (Nat.le_trans (lead_le _) (hf pc c rs)) hr.1) rfl)))

theorem cf_lfL (f : List Bool -> List Bool) (cf : CompF SL f) : CompF SL (fun z => tr (lead (f z))) :=
  cf_comp SL (fun _ => True) f (fun y => tr (lead y)) cf (cf_lead _) (fun _ _ => True.intro)

theorem sh_w : Short (fun z => wF (codeL z)) := fun pc c rs =>
  Nat.le_trans (len_wF _) (codeL_len pc c rs)

theorem sh_r (f : List Bool -> List Bool) (hf : Short f) : Short (fun z => (readUn (f z)).2) := fun pc c rs =>
  Nat.le_trans (ru2_len _) (hf pc c rs)

theorem cf_stepL : CompF SL stepL := by
  have cK : CompF SL codeL := cf_codeL
  have cW : CompF SL (fun z => wF (codeL z)) :=
    cf_dp2 SL (fun _ => tr 1) _ (cf_one SL)
      (cf_dp2 SL (fun _ => tr 1) codeL (cf_one SL) cK (fun _ => 1) (fun _ _ => rfl)) (fun _ => 1) (fun _ _ => rfl)
  have c1 : CompF SL (fun z => w1K (codeL z)) :=
    cf_comp SL (fun _ => True) (fun z => wF (codeL z)) (fun y => (readUn y).2) cW (cf_ru2 _) (fun _ _ => True.intro)
  have c2 : CompF SL (fun z => w2K (codeL z)) :=
    cf_comp SL (fun _ => True) (fun z => w1K (codeL z)) (fun y => (readUn y).2) c1 (cf_ru2 _) (fun _ _ => True.intro)
  have c3 : CompF SL (fun z => w3K (codeL z)) :=
    cf_comp SL (fun _ => True) (fun z => w2K (codeL z)) (fun y => (readUn y).2) c2 (cf_ru2 _) (fun _ _ => True.intro)
  have cR : CompF SL (fun z => tr (lead (wF (codeL z)))) := cf_lfL _ cW
  have cCur : CompF SL (fun z => curK z (codeL z)) :=
    cf_comp SL RR (fun z => enc (tr (lead (wF (codeL z)))) (rE z)) readF (cf_cons2 SL _ rE cR cf_rL) cf_read
      (rdL _ sh_w)
  have cV : CompF SL (fun z => tk 1 (readUn (wF (codeL z))).2 ++ curK z (codeL z)) :=
    cf_app2 SL _ _ (cf_tk2 SL (fun _ => tr 1) (fun z => w1K (codeL z)) (cf_one SL) c1 (fun _ => 1) (fun _ _ => rfl)) cCur
  have cT : CompF SL (fun z => true :: pcE z) :=
    Found.Owf219.cf_ext SL _ _ (cf_app2 SL (fun _ => tr 1) pcE (cf_one SL) cf_pcL) (fun _ _ => rfl)
  have cPush : CompF SL (fun z => pushK z (codeL z)) :=
    cf_cons2 SL _ _ cT (cf_comp SL WR _ writeF (cf_cons2 SL _ _ cR (cf_cons2 SL _ rE cV cf_rL)) cf_write
      (wrL _ _ sh_w))
  have cH : CompF SL (fun z => tk 1 (curK z (codeL z))) :=
    cf_tk2 SL (fun _ => tr 1) _ (cf_one SL) cCur (fun _ => 1) (fun _ _ => rfl)
  have c0 : CompF SL (fun _ => tr 0) := cf_nil SL
  have cIn : CompF SL (fun z => selE (tr (lead (w2K (codeL z)))) (tr (lead (w3K (codeL z))))
      (lead (tk 1 (curK z (codeL z)))) 0) :=
    cf_selS SL _ _ (fun z => lead (tk 1 (curK z (codeL z)))) (fun _ => 0) (cf_lfL _ c2) (cf_lfL _ c3) (cf_lfL _ cH) c0
  have cN : CompF SL (fun z => tr (tk 1 (curK z (codeL z))).length) :=
    cf_comp SL (fun _ => True) (fun z => tk 1 (curK z (codeL z))) (fun y => tr y.length) cH (cf_len _) (fun _ _ => True.intro)
  have cPc : CompF SL (fun z => selE (tr (lead (w1K (codeL z))))
      (selE (tr (lead (w2K (codeL z)))) (tr (lead (w3K (codeL z)))) (lead (tk 1 (curK z (codeL z)))) 0)
      (tk 1 (curK z (codeL z))).length 0) :=
    cf_selS SL _ _ (fun z => (tk 1 (curK z (codeL z))).length) (fun _ => 0) (cf_lfL _ c1) cIn cN c0
  have cD : CompF SL (fun z => dp 1 (curK z (codeL z))) :=
    cf_dp2 SL (fun _ => tr 1) _ (cf_one SL) cCur (fun _ => 1) (fun _ _ => rfl)
  have cPop : CompF SL (fun z => popK z (codeL z)) :=
    cf_cons2 SL _ _ cPc (cf_comp SL WR _ writeF (cf_cons2 SL _ _ cR (cf_cons2 SL _ rE cD cf_rL)) cf_write
      (wrL _ _ sh_w))
  have cJ : CompF SL (fun z => jmpK z (codeL z)) := cf_cons2 SL _ rE cR cf_rL
  have cHalt : CompF SL haltK := cf_cons2 SL pcE rE cf_pcL cf_rL
  have t1 : CompF SL (fun z => tk 1 (codeL z)) :=
    cf_tk2 SL (fun _ => tr 1) codeL (cf_one SL) cK (fun _ => 1) (fun _ _ => rfl)
  have t2 : CompF SL (fun z => tk 1 (dp 1 (codeL z))) :=
    cf_tk2 SL (fun _ => tr 1) _ (cf_one SL)
      (cf_dp2 SL (fun _ => tr 1) codeL (cf_one SL) cK (fun _ => 1) (fun _ _ => rfl)) (fun _ => 1) (fun _ _ => rfl)
  have cA : CompF SL (fun z => tr (bitA (codeL z))) := cf_lfL _ t1
  have cB : CompF SL (fun z => tr (bitB (codeL z))) := cf_lfL _ t2
  have i1 : CompF SL (fun z => selE (pushK z (codeL z)) (popK z (codeL z)) (bitB (codeL z)) 0) :=
    cf_selS SL _ _ (fun z => bitB (codeL z)) (fun _ => 0) cPush cPop cB c0
  have i2 : CompF SL (fun z => selE (jmpK z (codeL z)) (haltK z) (bitB (codeL z)) 0) :=
    cf_selS SL _ _ (fun z => bitB (codeL z)) (fun _ => 0) cJ cHalt cB c0
  exact cf_selS SL _ _ (fun z => bitA (codeL z)) (fun _ => 0) i1 i2 cA c0

end Found.Pnp255

#print axioms Found.Pnp255.sl_vals
#print axioms Found.Pnp255.codeL_len
#print axioms Found.Pnp255.stepE_K
#print axioms Found.Pnp255.stepL_eq
#print axioms Found.Pnp255.cf_codeL
#print axioms Found.Pnp255.rdL
#print axioms Found.Pnp255.wrL
#print axioms Found.Pnp255.cf_stepL
#print axioms Found.Pnp255.sl_isE
#print axioms Found.Pnp255.sl_isE2
#print axioms Found.Pnp255.cf_pcL
#print axioms Found.Pnp255.cf_sL
#print axioms Found.Pnp255.cf_pL
#print axioms Found.Pnp255.cf_rL
#print axioms Found.Pnp255.cf_lfL
#print axioms Found.Pnp255.sh_w
#print axioms Found.Pnp255.sh_r
