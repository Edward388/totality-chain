/-
  T330 piece 621. found/Pnp621 -- the open literals of a clause under the cell code are computed
  (route W, algorithmic side: Pnp327.uns as a loop on codes).

  asF reads the first bit of the cell of a literal's variable (0: unassigned); it is computed on
  literal codes (cf_asF, asF_val). The loop state enc o (enc c (enc x [])) holds the open literals
  so far o (a clause code), the rest c of the clause code and the cell code x. One step (gU)
  appends enc (head literal) [] to o exactly when the head exists and its variable is unassigned
  (Pnp241.selE), and drops the head. gU is computed (cf_gU); running it |code| times from o = []
  gives unF, computed on all inputs enc (cCl C) (enc x []) (cf_unF), and on the cell code of rho
  over n > all variables of C its value is cCl (uns rho C) (unF_val).
    * asF, hU, aU, xU, pU, gU, stU, SU, unF;
    * cf_rdP, cf_asF, asF_val, enc_app, app_enc, dpl, pos2', gU_gen, gU_nil, gU_cons, j1, lenU, iter_form,
      stU_len, su_e, su_e2, su_e3, cf_gU, cf_unF, nil_fixU, iter_val, unF_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp620

namespace Found.Pnp621

open Found.RootComp (Lit Clause CNF)
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc dbl)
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
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Owf310 (cf_eq2)
open Found.Pnp238 (app_assoc' len_app')
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp261 (fET fET_val cf_fET)
open Found.Pnp327 (uns)
open Found.Pnp614 (cLit cCl)
open Found.Pnp615 (vC cell)
open Found.Pnp616 (P2 rdF cf_rdC rdF_val)
open Found.Pnp617 (PL prF vF vF_val vF_lit cf_prF cell_at)
open Found.Pnp618 (sET sET_val cf_sET)
open Found.Pnp619 (RC AllB hdC lit_hd fET_c sET_c rc_e len_cCl)
open Found.Pnp620 (dpn pos2 sel_or i1 i2)

def asF (z : List Bool) : List Bool := tk 1 (rdF (prF z))

theorem cf_rdP : CompF PL (fun z => rdF (prF z)) := cf_comp PL P2 prF rdF cf_prF cf_rdC (fun z h => by
  have ⟨l, x, r, hl, hz⟩ := h
  have ⟨v, hv⟩ := vF_lit l (enc x r) hl
  refine ⟨v, x, [], ?_⟩
  show enc (vF z) (enc (fE (sE z)) []) = _
  rw [hz, hv, sE_enc, fE_enc])

theorem cf_asF : CompF PL asF := cf_tk2 PL _ _ (cf_one PL) cf_rdP (fun _ => 1) (fun _ _ => rfl)

theorem asF_val (rho : Found.Pnp607.Asg) (n : Nat) (l : Lit) (hv : l.2 < n) (r : List Bool) :
    asF (enc (cLit l) (enc (vC rho n) r)) = tk 1 (cell (rho l.2)) := by
  show tk 1 (rdF (enc (vF (enc (l.1 :: tr l.2) (enc (vC rho n) r)))
    (enc (fE (sE (enc (l.1 :: tr l.2) (enc (vC rho n) r)))) []))) = _
  rw [vF_val, sE_enc, fE_enc, rdF_val, cell_at rho n l.2 hv]

theorem enc_app (a w : List Bool) : enc a [] ++ w = enc a w := app_assoc' (dbl a) [true, true] w

theorem app_enc (o a w : List Bool) : (o ++ enc a []) ++ w = o ++ enc a w :=
  (app_assoc' o (enc a []) w).trans (congrArg (fun t => o ++ t) (enc_app a w))

theorem dpl (l : Lit) : dp (cLit l).length (tr 1) = [] := dpn (tr l.2).length

theorem pos2' (b : List Bool) : 0 < (b ++ dp (fET []).length (tr 1)).length := pos2 b

def hU (z : List Bool) : List Bool := fET (fE (sE z))
def aU (z : List Bool) : List Bool := asF (enc (hU z) (enc (fE (sE (sE z))) []))
def xU (z : List Bool) : List Bool := tr (bitv (beqL (aU z) (tr 1))) ++ dp (hU z).length (tr 1)
def pU (z : List Bool) : List Bool := selE (enc (hU z) []) [] (xU z).length 0

def gU (z : List Bool) : List Bool :=
  enc (fE z ++ pU z) (enc (sET (fE (sE z))) (enc (fE (sE (sE z))) []))

def stU (o : List Bool) (ls : Clause) (x : List Bool) : List Bool := enc o (enc (cCl ls) (enc x []))

theorem gU_gen (o c x : List Bool) :
    gU (enc o (enc c (enc x []))) =
      enc (o ++ selE (enc (fET c) []) []
          (tr (bitv (beqL (asF (enc (fET c) (enc x []))) (tr 1))) ++ dp (fET c).length (tr 1)).length 0)
        (enc (sET c) (enc x [])) := by
  show enc (fE (enc o (enc c (enc x []))) ++ selE (enc (fET (fE (sE (enc o (enc c (enc x [])))))) []) []
      (tr (bitv (beqL (asF (enc (fET (fE (sE (enc o (enc c (enc x []))))))
        (enc (fE (sE (sE (enc o (enc c (enc x [])))))) []))) (tr 1))) ++
        dp (fET (fE (sE (enc o (enc c (enc x [])))))).length (tr 1)).length 0)
      (enc (sET (fE (sE (enc o (enc c (enc x [])))))) (enc (fE (sE (sE (enc o (enc c (enc x [])))))) [])) = _
  rw [sE_enc, sE_enc, fE_enc, fE_enc, fE_enc]

theorem gU_nil (o x : List Bool) : gU (stU o [] x) = stU o [] x := by
  show gU (enc o (enc [] (enc x []))) = enc o (enc [] (enc x []))
  rw [gU_gen, sel_gt _ _ _ 0 (pos2' _)]
  exact congrArg (fun t => enc t (enc [] (enc x []))) (Found.Owf125.app_nil' o)

theorem gU_cons (o : List Bool) (l : Lit) (ls : Clause) (x : List Bool) :
    gU (stU o (l :: ls) x) =
      stU (o ++ selE (enc (cLit l) []) [] (tr (bitv (beqL (asF (enc (cLit l) (enc x []))) (tr 1))) ++ []).length 0)
        ls x := by
  have e1 : stU o (l :: ls) x = enc o (enc (enc (cLit l) (cCl ls)) (enc x [])) := rfl
  have e2 : forall o', stU o' ls x = enc o' (enc (cCl ls) (enc x [])) := fun _ => rfl
  rw [e1, e2]
  rw [gU_gen o (enc (cLit l) (cCl ls)) x]
  rw [Found.Pnp261.fET_enc (cLit l) (cCl ls)]
  rw [sET_val (enc (cLit l) (cCl ls))]
  rw [sE_enc (cLit l) (cCl ls)]
  rw [dpl l]

theorem j1 (o c r : Nat) : o + (c + c + 2 + 0) + r = o + (c + c + 2 + r) := by lib_nat

theorem lenU (o : List Bool) (l : Lit) (ls : Clause) (P : List Bool) (hP : P = enc (cLit l) [] \/ P = []) :
    (o ++ P).length + (cCl ls).length <= o.length + (cCl (l :: ls)).length := by
  have e : (cCl (l :: ls)).length = (cLit l).length + (cLit l).length + 2 + (cCl ls).length := enc_len _ _
  rw [len_app', e]
  cases hP with
  | inl h =>
    rw [h, enc_len]
    exact Nat.le_of_eq (j1 _ _ _)
  | inr h =>
    rw [h]
    exact Nat.add_le_add_left (Nat.le_add_left _ _) _

theorem iter_form (x : List Bool) : forall (i : Nat) (o : List Bool) (ls : Clause),
    Exists fun o' => Exists fun ls' => iterL gU i (stU o ls x) = stU o' ls' x /\
      o'.length + (cCl ls').length <= o.length + (cCl ls).length
  | 0, o, ls => ⟨o, ls, rfl, Nat.le_refl _⟩
  | i + 1, o, [] => by
    have ⟨o', ls', e, h⟩ := iter_form x i o []
    refine ⟨o', ls', ?_, h⟩
    show iterL gU i (gU (stU o [] x)) = _
    rw [gU_nil]
    exact e
  | i + 1, o, l :: ls => by
    have ⟨o', ls', e, h⟩ := iter_form x i
      (o ++ selE (enc (cLit l) []) [] (tr (bitv (beqL (asF (enc (cLit l) (enc x []))) (tr 1))) ++ []).length 0) ls
    refine ⟨o', ls', ?_, Nat.le_trans h (lenU o l ls _ (sel_or _ _ _))⟩
    show iterL gU i (gU (stU o (l :: ls) x)) = _
    rw [gU_cons]
    exact e

theorem stU_len (o : List Bool) (ls ls0 : Clause) (x : List Bool)
    (h : o.length + (cCl ls).length <= ([] : List Bool).length + (cCl ls0).length) :
    (stU o ls x).length <= pe (.add .x (.c 2)) (enc (cCl ls0) (enc x [])).length := by
  have e1 : (stU o ls x).length = o.length + o.length + 2 + ((cCl ls).length + (cCl ls).length + 2 + (enc x []).length) := by
    show (enc o (enc (cCl ls) (enc x []))).length = _
    rw [enc_len, enc_len]
  have e2 : (enc (cCl ls0) (enc x [])).length = (cCl ls0).length + (cCl ls0).length + 2 + (enc x []).length := enc_len _ _
  rw [e1, i1]
  show _ <= (enc (cCl ls0) (enc x [])).length + 2
  rw [e2, i2]
  have h' : o.length + (cCl ls).length <= (cCl ls0).length := Nat.le_trans h (Nat.le_of_eq (Nat.zero_add _))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h' h') 4) _

def SU (z : List Bool) : Prop := Exists fun o => Exists fun ls => Exists fun x => z = stU o ls x

theorem su_e (z : List Bool) (h : SU z) : IsE z := by
  have ⟨o, ls, x, hz⟩ := h
  exact ⟨o, enc (cCl ls) (enc x []), hz⟩

theorem su_e2 (z : List Bool) (h : SU z) : IsE2 z := by
  have ⟨o, ls, x, hz⟩ := h
  exact ⟨o, cCl ls, enc x [], hz⟩

theorem su_e3 (z : List Bool) (h : SU z) : IsE3 z := by
  have ⟨o, ls, x, hz⟩ := h
  exact ⟨o, cCl ls, x, [], hz⟩

theorem cf_gU : CompF SU gU := by
  have cO : CompF SU fE := cf_mono IsE SU fE cf_fst su_e
  have cC : CompF SU (fun z => fE (sE z)) := cf_mono IsE2 SU _ cf_snd su_e2
  have cX : CompF SU (fun z => fE (sE (sE z))) := cf_mono IsE3 SU _ cf_third su_e3
  have cH : CompF SU hU := cf_comp SU (fun _ => True) (fun z => fE (sE z)) fET cC cf_fET (fun _ _ => True.intro)
  have cA : CompF SU aU :=
    cf_comp SU PL (fun z => enc (hU z) (enc (fE (sE (sE z))) [])) asF (cf_pair SU _ _ cH cX) cf_asF (fun z h => by
      have ⟨o, ls, x, hz⟩ := h
      refine ⟨hdC ls, x, [], lit_hd ls, ?_⟩
      show enc (fET (fE (sE z))) (enc (fE (sE (sE z))) []) = enc (hdC ls) (enc x [])
      rw [hz]
      show enc (fET (fE (sE (enc o (enc (cCl ls) (enc x []))))))
        (enc (fE (sE (sE (enc o (enc (cCl ls) (enc x [])))))) []) = _
      rw [sE_enc, sE_enc, fE_enc, fE_enc, fET_c])
  have cB : CompF SU (fun z => tr (bitv (beqL (aU z) (tr 1)))) := cf_eq2 SU _ _ cA (cf_one SU)
  have cLH : CompF SU (fun z => tr (hU z).length) :=
    cf_comp SU (fun _ => True) hU (fun y => tr y.length) cH (cf_len _) (fun _ _ => True.intro)
  have cD : CompF SU (fun z => dp (hU z).length (tr 1)) :=
    cf_dp2 SU _ (fun _ => tr 1) cLH (cf_one SU) (fun z => (hU z).length) (fun _ _ => rfl)
  have cXU : CompF SU xU := cf_app2 SU _ _ cB cD
  have cXL : CompF SU (fun z => tr (xU z).length) :=
    cf_comp SU (fun _ => True) xU (fun y => tr y.length) cXU (cf_len _) (fun _ _ => True.intro)
  have cEH : CompF SU (fun z => enc (hU z) []) := cf_cons2 SU _ _ cH (cf_nil SU)
  have cP : CompF SU pU :=
    cf_selS SU (fun z => enc (hU z) []) (fun _ => []) (fun z => (xU z).length) (fun _ => 0) cEH (cf_nil SU) cXL
      (cf_nil SU)
  have cT : CompF SU (fun z => sET (fE (sE z))) :=
    cf_comp SU (fun _ => True) (fun z => fE (sE z)) sET cC cf_sET (fun _ _ => True.intro)
  exact cf_ext SU _ _ (cf_cons2 SU _ _ (cf_app2 SU _ _ cO cP) (cf_cons2 SU _ _ cT (cf_cons2 SU _ _ cX (cf_nil SU))))
    (fun _ _ => rfl)

def unF (z : List Bool) : List Bool := fE (iterL gU (fE z).length (enc [] z))

theorem cf_unF : CompF RC unF := by
  have cI : CompF RC (fun z => iterL gU (fE z).length (enc [] z)) := by
    refine cf_iterG RC SU gU (fun z => enc [] z) (fun z => tr (fE z).length) (fun z => (fE z).length) cf_gU
      (cf_cons2 RC _ _ (cf_nil RC) (cf_id RC))
      (cf_comp RC (fun _ => True) fE (fun y => tr y.length) (cf_mono IsE RC fE cf_fst rc_e) (cf_len _)
        (fun _ _ => True.intro))
      (fun _ _ => rfl) (.add .x (.c 2)) ?_
    intro z hz i _
    have ⟨ls, x, he⟩ := hz
    have ⟨o', ls', e, hl⟩ := iter_form x i [] ls
    have e0 : enc [] z = stU [] ls x := congrArg (enc []) he
    show SU (iterL gU i (enc [] z)) /\ (iterL gU i (enc [] z)).length <= pe (.add .x (.c 2)) z.length
    rw [e0, e]
    exact And.intro ⟨o', ls', x, rfl⟩ (by rw [he]; exact stU_len o' ls' ls x hl)
  exact cf_comp RC IsE _ fE cI cf_fst (fun z hz => by
    have ⟨ls, x, he⟩ := hz
    have ⟨o', ls', e, _⟩ := iter_form x (fE z).length [] ls
    have e0 : enc [] z = stU [] ls x := congrArg (enc []) he
    show IsE (iterL gU (fE z).length (enc [] z))
    rw [e0, e]
    exact su_e _ ⟨o', ls', x, rfl⟩)

theorem nil_fixU (o x : List Bool) : forall i : Nat, iterL gU i (stU o [] x) = stU o [] x
  | 0 => rfl
  | i + 1 => by
    show iterL gU i (gU (stU o [] x)) = _
    rw [gU_nil]
    exact nil_fixU o x i

theorem iter_val (rho : Found.Pnp607.Asg) (n : Nat) : forall (ls : Clause), AllB n ls -> forall (i : Nat),
    ls.length <= i -> forall o : List Bool,
      iterL gU i (stU o ls (vC rho n)) = stU (o ++ cCl (uns rho ls)) [] (vC rho n)
  | [], _, i, _, o => by
    rw [nil_fixU]
    exact congrArg (fun t => stU t [] (vC rho n)) (Found.Owf125.app_nil' o).symm
  | _ :: _, _, 0, hi, _ => absurd hi (Nat.not_succ_le_zero _)
  | l :: ls, h, i + 1, hi, o => by
    show iterL gU i (gU (stU o (l :: ls) (vC rho n))) =
      stU (o ++ cCl (match rho l.2 with | none => l :: uns rho ls | some _ => uns rho ls)) [] (vC rho n)
    rw [gU_cons, asF_val rho n l h.1]
    cases hr : rho l.2 with
    | none =>
      have e : selE (enc (cLit l) []) [] (tr (bitv (beqL (tk 1 (cell none)) (tr 1))) ++ []).length 0 = enc (cLit l) [] :=
        sel_le _ _ 0 0 (Nat.le_refl 0)
      rw [e]
      exact (iter_val rho n ls h.2 i (Nat.le_of_succ_le_succ hi) (o ++ enc (cLit l) [])).trans (congrArg (fun t => stU t [] (vC rho n)) (app_enc o (cLit l) (cCl (uns rho ls))))
    | some b =>
      have e : selE (enc (cLit l) []) [] (tr (bitv (beqL (tk 1 (cell (some b))) (tr 1))) ++ []).length 0 = [] := by
        cases b with
        | false => exact sel_gt _ _ 1 0 (Nat.succ_pos 0)
        | true => exact sel_gt _ _ 1 0 (Nat.succ_pos 0)
      rw [e, Found.Owf125.app_nil']
      exact iter_val rho n ls h.2 i (Nat.le_of_succ_le_succ hi) o

/-- The value: the code of the open literals of C under rho. -/
theorem unF_val (rho : Found.Pnp607.Asg) (n : Nat) (ls : Clause) (h : AllB n ls) :
    unF (enc (cCl ls) (enc (vC rho n) [])) = cCl (uns rho ls) := by
  show fE (iterL gU (fE (enc (cCl ls) (enc (vC rho n) []))).length (enc [] (enc (cCl ls) (enc (vC rho n) [])))) = _
  rw [fE_enc]
  show fE (iterL gU (cCl ls).length (stU [] ls (vC rho n))) = _
  rw [iter_val rho n ls h (cCl ls).length (len_cCl ls) []]
  exact fE_enc _ _

end Found.Pnp621
#print axioms Found.Pnp621.cf_rdP
#print axioms Found.Pnp621.cf_asF
#print axioms Found.Pnp621.asF_val
#print axioms Found.Pnp621.enc_app
#print axioms Found.Pnp621.app_enc
#print axioms Found.Pnp621.dpl
#print axioms Found.Pnp621.pos2'
#print axioms Found.Pnp621.gU_gen
#print axioms Found.Pnp621.gU_nil
#print axioms Found.Pnp621.gU_cons
#print axioms Found.Pnp621.j1
#print axioms Found.Pnp621.lenU
#print axioms Found.Pnp621.iter_form
#print axioms Found.Pnp621.stU_len
#print axioms Found.Pnp621.su_e
#print axioms Found.Pnp621.su_e2
#print axioms Found.Pnp621.su_e3
#print axioms Found.Pnp621.cf_gU
#print axioms Found.Pnp621.cf_unF
#print axioms Found.Pnp621.nil_fixU
#print axioms Found.Pnp621.iter_val
#print axioms Found.Pnp621.unF_val
