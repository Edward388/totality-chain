/-
  T330 piece 619. found/Pnp619 -- the truth of a clause under the cell code is computed (route W,
  algorithmic side: the clause test of the search step as a loop on codes).

  A clause is coded by Pnp614.cCl. The loop state enc (1^b) (enc c (enc x [])) holds the bit b so
  far, the rest c of the clause code and the cell code x. One step (gC) ors b with the truth of
  the first literal of c (Pnp617.litF on the head of c, read by Pnp261.fET) and drops it
  (Pnp618.sET); past the end of the clause the state is unchanged when x is a cell code (litF_nil).
  gC is computed (cf_gC); running it |code| times from b = 0 gives clF, computed on all inputs
  enc (cCl C) (enc x []) (cf_clF), and on the cell code of rho over n > all variables of C its
  value is 1^(clSat rho C) (clF_val).
    * hdC, tlC, litB, accF, gC, st, SC, RC, AllB, clF;
    * or_tk, or_assoc', or_false', fET_c, sET_c, gC_val, gC_st, len_tl, iter_form, st_len, lit_hd,
      cf_gC, cf_clF, tb_inj, litB_val, litB_nil, nil_fix, iter_val, len_cCl, clF_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp618
import found.Pnp614

namespace Found.Pnp619

open Found.RootComp (Lit Clause CNF)
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf1 (beqL)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf215 (iterL)
open Found.Owf305 (bitv)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_pair cf_id IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (IsE3 cf_third cf_snd)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf229 (cf_iterG)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2)
open Found.Pnp242 (len_enc)
open Found.Pnp261 (fET fET_val fET_enc cf_fET)
open Found.Pnp327 (litTrue clSat)
open Found.Pnp614 (cLit cCl)
open Found.Pnp615 (vC)
open Found.Pnp616 (rdF)
open Found.Pnp617 (LitC PL litF prF sgF cf_litF litF_val litF_nil)
open Found.Pnp618 (sET sET_val cf_sET)

def hdC : Clause -> List Bool
  | [] => []
  | l :: _ => cLit l

def tlC : Clause -> Clause
  | [] => []
  | _ :: c => c

def litB (lc x : List Bool) : Bool :=
  beqL (rdF (prF (enc lc (enc x [])))) (tr 1 ++ sgF (enc lc (enc x [])))

def accF (z : List Bool) : List Bool :=
  tk 1 (fE z ++ litF (enc (fET (fE (sE z))) (enc (fE (sE (sE z))) [])))

def gC (z : List Bool) : List Bool :=
  enc (accF z) (enc (sET (fE (sE z))) (enc (fE (sE (sE z))) []))

def st (b : Bool) (ls : Clause) (x : List Bool) : List Bool := enc (tr (bitv b)) (enc (cCl ls) (enc x []))

theorem or_tk (b c : Bool) : tk 1 (tr (bitv b) ++ tr (bitv c)) = tr (bitv (b || c)) := by
  cases b with
  | false => cases c with
    | false => rfl
    | true => rfl
  | true => cases c with
    | false => rfl
    | true => rfl

theorem or_assoc' (a b c : Bool) : ((a || b) || c) = (a || (b || c)) := by
  cases a with
  | false => rfl
  | true => rfl

theorem or_false' (b : Bool) : (b || false) = b := by
  cases b with
  | false => rfl
  | true => rfl

theorem fET_c : forall ls : Clause, fET (cCl ls) = hdC ls
  | [] => fET_val []
  | l :: ls => fET_enc (cLit l) (cCl ls)

theorem sET_c (ls : Clause) : sET (cCl ls) = cCl (tlC ls) := by
  rw [sET_val]
  cases ls with
  | nil => rfl
  | cons l ls => exact sE_enc (cLit l) (cCl ls)

theorem gC_val (A R x : List Bool) :
    gC (enc A (enc R (enc x []))) = enc (tk 1 (A ++ litF (enc (fET R) (enc x [])))) (enc (sET R) (enc x [])) := by
  show enc (tk 1 (fE (enc A (enc R (enc x []))) ++ litF (enc (fET (fE (sE (enc A (enc R (enc x []))))))
      (enc (fE (sE (sE (enc A (enc R (enc x [])))))) []))))
    (enc (sET (fE (sE (enc A (enc R (enc x [])))))) (enc (fE (sE (sE (enc A (enc R (enc x [])))))) [])) = _
  rw [sE_enc, sE_enc, fE_enc, fE_enc, fE_enc]

theorem gC_st (b : Bool) (ls : Clause) (x : List Bool) :
    gC (st b ls x) = st (b || litB (hdC ls) x) (tlC ls) x := by
  show gC (enc (tr (bitv b)) (enc (cCl ls) (enc x []))) = _
  rw [gC_val, fET_c, sET_c]
  exact congrArg (fun a => enc a (enc (cCl (tlC ls)) (enc x []))) (or_tk b (litB (hdC ls) x))

theorem len_tl : forall ls : Clause, (cCl (tlC ls)).length <= (cCl ls).length
  | [] => Nat.le_refl _
  | l :: ls => len_enc (cLit l) (cCl ls)

theorem iter_form (x : List Bool) : forall (i : Nat) (b : Bool) (ls : Clause),
    Exists fun b' => Exists fun ls' => iterL gC i (st b ls x) = st b' ls' x /\ (cCl ls').length <= (cCl ls).length
  | 0, b, ls => ⟨b, ls, rfl, Nat.le_refl _⟩
  | i + 1, b, ls => by
    have ⟨b', ls', e, h⟩ := iter_form x i (b || litB (hdC ls) x) (tlC ls)
    refine ⟨b', ls', ?_, Nat.le_trans h (len_tl ls)⟩
    show iterL gC i (gC (st b ls x)) = _
    rw [gC_st]
    exact e

theorem st_len (b : Bool) (ls ls0 : Clause) (x : List Bool) (h : (cCl ls).length <= (cCl ls0).length) :
    (st b ls x).length <= pe (.add .x (.c 4)) (enc (cCl ls0) (enc x [])).length := by
  have e1 : (st b ls x).length = (tr (bitv b)).length + (tr (bitv b)).length + 2 + (enc (cCl ls) (enc x [])).length :=
    enc_len _ _
  have e2 : (enc (cCl ls) (enc x [])).length = (cCl ls).length + (cCl ls).length + 2 + (enc x []).length := enc_len _ _
  have e3 : (enc (cCl ls0) (enc x [])).length = (cCl ls0).length + (cCl ls0).length + 2 + (enc x []).length :=
    enc_len _ _
  have hb : (tr (bitv b)).length <= 1 := by
    cases b with
    | false => exact Nat.zero_le 1
    | true => exact Nat.le_refl 1
  have hE : (enc (cCl ls) (enc x [])).length <= (enc (cCl ls0) (enc x [])).length := by
    rw [e2, e3]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h h) 2) _
  rw [e1]
  show _ <= (enc (cCl ls0) (enc x [])).length + 4
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hb hb) 2) hE)
    (Nat.le_of_eq (Nat.add_comm 4 _))

def SC (z : List Bool) : Prop := Exists fun b => Exists fun ls => Exists fun x => z = st b ls x

theorem sc_e3 (z : List Bool) (h : SC z) : IsE3 z := by
  have ⟨b, ls, x, hz⟩ := h
  exact ⟨tr (bitv b), cCl ls, x, [], hz⟩

theorem sc_e2 (z : List Bool) (h : SC z) : IsE2 z := by
  have ⟨b, ls, x, hz⟩ := h
  exact ⟨tr (bitv b), cCl ls, enc x [], hz⟩

theorem sc_e (z : List Bool) (h : SC z) : IsE z := by
  have ⟨b, ls, x, hz⟩ := h
  exact ⟨tr (bitv b), enc (cCl ls) (enc x []), hz⟩

theorem lit_hd : forall ls : Clause, LitC (hdC ls)
  | [] => Or.inl rfl
  | l :: _ => Or.inr ⟨l.1, l.2, rfl⟩

theorem cf_gC : CompF SC gC := by
  have cA : CompF SC fE := cf_mono IsE SC fE cf_fst sc_e
  have cR : CompF SC (fun z => fE (sE z)) := cf_mono IsE2 SC _ cf_snd sc_e2
  have cX : CompF SC (fun z => fE (sE (sE z))) := cf_mono IsE3 SC _ cf_third sc_e3
  have cH : CompF SC (fun z => fET (fE (sE z))) :=
    cf_comp SC (fun _ => True) (fun z => fE (sE z)) fET cR cf_fET (fun _ _ => True.intro)
  have cT : CompF SC (fun z => sET (fE (sE z))) :=
    cf_comp SC (fun _ => True) (fun z => fE (sE z)) sET cR cf_sET (fun _ _ => True.intro)
  have cL : CompF SC (fun z => litF (enc (fET (fE (sE z))) (enc (fE (sE (sE z))) []))) :=
    cf_comp SC PL _ litF (cf_pair SC _ _ cH cX) cf_litF (fun z h => by
      have ⟨b, ls, x, hz⟩ := h
      refine ⟨hdC ls, x, [], lit_hd ls, ?_⟩
      show enc (fET (fE (sE z))) (enc (fE (sE (sE z))) []) = enc (hdC ls) (enc x [])
      rw [hz]
      show enc (fET (fE (sE (enc (tr (bitv b)) (enc (cCl ls) (enc x []))))))
        (enc (fE (sE (sE (enc (tr (bitv b)) (enc (cCl ls) (enc x [])))))) []) = _
      rw [sE_enc, sE_enc, fE_enc, fE_enc, fET_c])
  have cAcc : CompF SC accF :=
    cf_tk2 SC _ _ (cf_one SC) (cf_app2 SC _ _ cA cL) (fun _ => 1) (fun _ _ => rfl)
  exact cf_ext SC _ _ (cf_cons2 SC _ _ cAcc (cf_cons2 SC _ _ cT (cf_cons2 SC _ _ cX (cf_nil SC))))
    (fun _ _ => rfl)

def RC (z : List Bool) : Prop := Exists fun ls => Exists fun x => z = enc (cCl ls) (enc x [])

def clF (z : List Bool) : List Bool := fE (iterL gC (fE z).length (enc [] z))

theorem rc_e (z : List Bool) (h : RC z) : IsE z := by
  have ⟨ls, x, hz⟩ := h
  exact ⟨cCl ls, enc x [], hz⟩

theorem cf_clF : CompF RC clF := by
  have cI : CompF RC (fun z => iterL gC (fE z).length (enc [] z)) := by
    refine cf_iterG RC SC gC (fun z => enc [] z) (fun z => tr (fE z).length) (fun z => (fE z).length) cf_gC
      (cf_cons2 RC _ _ (cf_nil RC) (cf_id RC))
      (cf_comp RC (fun _ => True) fE (fun y => tr y.length) (cf_mono IsE RC fE cf_fst rc_e) (cf_len _)
        (fun _ _ => True.intro))
      (fun _ _ => rfl) (.add .x (.c 4)) ?_
    intro z hz i _
    have ⟨ls, x, he⟩ := hz
    have ⟨b', ls', e, hl⟩ := iter_form x i false ls
    have e0 : enc [] z = st false ls x := congrArg (enc []) he
    show SC (iterL gC i (enc [] z)) /\ (iterL gC i (enc [] z)).length <= pe (.add .x (.c 4)) z.length
    rw [e0, e]
    exact And.intro ⟨b', ls', x, rfl⟩ (by rw [he]; exact st_len b' ls' ls x hl)
  exact cf_comp RC IsE _ fE cI cf_fst (fun z hz => by
    have ⟨ls, x, he⟩ := hz
    have ⟨b', ls', e, _⟩ := iter_form x (fE z).length false ls
    have e0 : enc [] z = st false ls x := congrArg (enc []) he
    show IsE (iterL gC (fE z).length (enc [] z))
    rw [e0, e]
    exact sc_e _ ⟨b', ls', x, rfl⟩)

theorem tb_inj (a b : Bool) (h : tr (bitv a) = tr (bitv b)) : a = b := by
  cases a with
  | false => cases b with
    | false => rfl
    | true => cases h
  | true => cases b with
    | false => cases h
    | true => rfl

def AllB (n : Nat) : Clause -> Prop
  | [] => True
  | l :: c => l.2 < n /\ AllB n c

theorem litB_val (rho : Found.Pnp607.Asg) (n : Nat) (l : Lit) (hv : l.2 < n) :
    litB (cLit l) (vC rho n) = litTrue rho l :=
  tb_inj _ _ (litF_val rho n l.1 l.2 hv [])

theorem litB_nil (rho : Found.Pnp607.Asg) (n : Nat) : litB [] (vC rho n) = false :=
  tb_inj _ false (litF_nil rho n [])

theorem nil_fix (rho : Found.Pnp607.Asg) (n : Nat) :
    forall (i : Nat) (b : Bool), iterL gC i (st b [] (vC rho n)) = st b [] (vC rho n)
  | 0, _ => rfl
  | i + 1, b => by
    show iterL gC i (gC (st b [] (vC rho n))) = _
    rw [gC_st]
    show iterL gC i (st (b || litB [] (vC rho n)) [] (vC rho n)) = _
    rw [litB_nil, or_false']
    exact nil_fix rho n i b

theorem iter_val (rho : Found.Pnp607.Asg) (n : Nat) : forall (ls : Clause), AllB n ls -> forall (i : Nat),
    ls.length <= i -> forall b : Bool, iterL gC i (st b ls (vC rho n)) = st (b || clSat rho ls) [] (vC rho n)
  | [], _, i, _, b => by
    rw [nil_fix]
    show st b [] (vC rho n) = st (b || false) [] (vC rho n)
    rw [or_false']
  | _ :: _, _, 0, hi, _ => absurd hi (Nat.not_succ_le_zero _)
  | l :: ls, h, i + 1, hi, b => by
    show iterL gC i (gC (st b (l :: ls) (vC rho n))) = st (b || (litTrue rho l || clSat rho ls)) [] (vC rho n)
    rw [gC_st]
    show iterL gC i (st (b || litB (cLit l) (vC rho n)) ls (vC rho n)) = _
    rw [litB_val rho n l h.1, iter_val rho n ls h.2 i (Nat.le_of_succ_le_succ hi), or_assoc']

theorem len_cCl : forall ls : Clause, ls.length <= (cCl ls).length
  | [] => Nat.le_refl 0
  | l :: ls => by
    show ls.length + 1 <= (enc (cLit l) (cCl ls)).length
    rw [enc_len]
    have h2 : 1 <= (cLit l).length + (cLit l).length + 2 :=
      Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _)
    rw [Nat.add_comm ((cLit l).length + (cLit l).length + 2)]
    exact Nat.add_le_add (len_cCl ls) h2

/-- The value: 1 exactly when the clause is satisfied under rho. -/
theorem clF_val (rho : Found.Pnp607.Asg) (n : Nat) (ls : Clause) (h : AllB n ls) :
    clF (enc (cCl ls) (enc (vC rho n) [])) = tr (bitv (clSat rho ls)) := by
  show fE (iterL gC (fE (enc (cCl ls) (enc (vC rho n) []))).length (enc [] (enc (cCl ls) (enc (vC rho n) [])))) = _
  rw [fE_enc]
  show fE (iterL gC (cCl ls).length (st false ls (vC rho n))) = _
  rw [iter_val rho n ls h (cCl ls).length (len_cCl ls) false]
  exact fE_enc _ _

end Found.Pnp619

#print axioms Found.Pnp619.or_tk
#print axioms Found.Pnp619.or_assoc'
#print axioms Found.Pnp619.or_false'
#print axioms Found.Pnp619.fET_c
#print axioms Found.Pnp619.sET_c
#print axioms Found.Pnp619.gC_val
#print axioms Found.Pnp619.gC_st
#print axioms Found.Pnp619.len_tl
#print axioms Found.Pnp619.iter_form
#print axioms Found.Pnp619.st_len
#print axioms Found.Pnp619.sc_e3
#print axioms Found.Pnp619.sc_e2
#print axioms Found.Pnp619.sc_e
#print axioms Found.Pnp619.lit_hd
#print axioms Found.Pnp619.cf_gC
#print axioms Found.Pnp619.rc_e
#print axioms Found.Pnp619.cf_clF
#print axioms Found.Pnp619.tb_inj
#print axioms Found.Pnp619.litB_val
#print axioms Found.Pnp619.litB_nil
#print axioms Found.Pnp619.nil_fix
#print axioms Found.Pnp619.iter_val
#print axioms Found.Pnp619.len_cCl
#print axioms Found.Pnp619.clF_val
