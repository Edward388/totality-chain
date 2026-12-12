/-
  T330 piece 648. found/Pnp648 -- one step of the tree loop on codes (route W, algorithmic side:
  Pnp635.stepG as a computed map, for any tree whose node operations are computed on codes).

  The nodes have codes cd x on a domain Dom kept by the children. Given a computed leaf bit lfB
  (lfB (cd x) = 1^(lf x)), a computed binary value vB (val (vB (cd x)) = v x), a computed children
  map kB (kB (enc (1^m) (cd x)) is the code of the list of children with fuel m) and the code d0 of
  one node of Dom, the state enc a (enc (code of the stack) []) with a binary accumulator a is
  stepped by stepK: nothing on the empty stack, a pop on fuel 0, an addition (Pnp640.addBF) of the
  value at a leaf, the children pushed otherwise. stepK follows stepG (step_code) and is computed
  on the states whose stack nodes lie in Dom (cf_stepK).
    * cS, stG, cdS, stepK, SG, PC, PK;
    * tk1_len1, tk1_enc, tk1_tr0, tk1_trs, dp1_tr0, len_t, len_f, cdS_head, cdS_nil, step_parts, nz_addBits, nz_addBF, sg_leaf, sg_inner, step_code, dp1_tr, fET_nil, sg_e, sg_e2, pc_head, cf_stepK.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp640
import found.Pnp635
import found.Pnp628
import found.Pnp631

namespace Found.Pnp648

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf305 (bitv)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id cf_pair IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (cf_snd)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp611 (val)
open Found.Pnp614 (cList)
open Found.Pnp618 (sET sET_val cf_sET)
open Found.Pnp622 (tk1 dp1)
open Found.Pnp628 (cList_app)
open Found.Pnp635 (mapF stepG)
open Found.Pnp640 (RA addBF cf_addBF addBF_val)
open Found.Pnp631 (NZ)

section
variable {α : Type} (cd : α -> List Bool)

/-- The code of a stack entry. -/
def cS (p : Nat × α) : List Bool := enc (tr p.1) (cd p.2)

/-- The code of a state. -/
def stG (a : List Bool) (S : List (Nat × α)) : List Bool := enc a (enc (cList (cS cd) S) [])
end

theorem tk1_len1 : forall l : List Bool, 1 <= l.length -> (tk 1 l).length = 1
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | b :: l, _ => by rw [tk1]; rfl

theorem tk1_enc (u w : List Bool) : (tk 1 (enc u w)).length = 1 := by
  apply tk1_len1
  rw [enc_len]
  exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) (Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_add_right _ _))

theorem tk1_tr0 : (tk 1 (tr 0)).length = 0 := rfl

theorem tk1_trs (m : Nat) : (tk 1 (tr (m + 1))).length = 1 := by
  show (tk 1 (true :: tr m)).length = 1
  rw [tk1]
  rfl

theorem dp1_tr0 : dp 1 (tr 0) = tr 0 := rfl

theorem len_t : (tr (bitv true)).length = 1 := rfl
theorem len_f : (tr (bitv false)).length = 0 := rfl

section
variable {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (cd : α -> List Bool)
  (lfB vB kB : List Bool -> List Bool) (d0 : List Bool)

/-- The guarded head code: the head node code, or d0 on the empty stack. -/
def cdS (s : List Bool) : List Bool := selE d0 (sET (fET s)) (tk 1 s).length 0

/-- One coded step. -/
def stepK (z : List Bool) : List Bool :=
  selE z
    (selE (enc (fE z) (enc (sET (fE (sE z))) []))
      (selE (enc (fE z) (enc (kB (enc (dp 1 (fET (fET (fE (sE z))))) (cdS d0 (fE (sE z)))) ++ sET (fE (sE z))) []))
        (enc (addBF (enc (fE z) (enc (vB (cdS d0 (fE (sE z)))) []))) (enc (sET (fE (sE z))) []))
        (lfB (cdS d0 (fE (sE z)))).length 0)
      (tk 1 (fET (fET (fE (sE z))))).length 0)
    (tk 1 (fE (sE z))).length 0
end

theorem cdS_head {α : Type} (cd : α -> List Bool) (d0 : List Bool) (m : Nat) (x : α) (S : List (Nat × α)) :
    cdS d0 (cList (cS cd) ((m, x) :: S)) = cd x := by
  show selE d0 (sET (fET (enc (enc (tr m) (cd x)) (cList (cS cd) S)))) (tk 1 (enc (enc (tr m) (cd x)) (cList (cS cd) S))).length 0 = _
  rw [tk1_enc, sel_gt _ _ 1 0 (Nat.succ_pos 0), fET_enc, sET_val, sE_enc]

theorem cdS_nil (d0 : List Bool) : cdS d0 [] = d0 := sel_le _ _ 0 0 (Nat.le_refl 0)

theorem step_parts (a s : List Bool) : fE (enc a (enc s [])) = a /\ fE (sE (enc a (enc s []))) = s := by
  rw [sE_enc, fE_enc, fE_enc]
  exact ⟨rfl, rfl⟩

theorem nz_addBits : forall (y a : List Bool) (j : Nat), NZ a -> NZ (Found.Pnp640.addBits a y j)
  | [], _, _, h => h
  | true :: y, a, j, h => nz_addBits y (Found.Pnp611.addP j a) (j + 1) (Found.Pnp631.nz_addP j a h)
  | false :: y, a, j, h => nz_addBits y a (j + 1) h

theorem nz_addBF (x y : List Bool) (h : NZ x) : NZ (addBF (enc x (enc y []))) := by
  rw [Found.Pnp640.addBF_eq]
  exact nz_addBits y x 0 h

theorem sg_leaf {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (a m : Nat) (x : α)
    (S : List (Nat × α)) (h : lf x = true) : stepG lf v kids a ((m + 1, x) :: S) = (a + v x, S) := by
  show (match lf x with
    | true => (a + v x, S)
    | false => (a, mapF m (kids x) ++ S)) = _
  rw [h]

theorem sg_inner {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (a m : Nat) (x : α)
    (S : List (Nat × α)) (h : lf x = false) : stepG lf v kids a ((m + 1, x) :: S) = (a, mapF m (kids x) ++ S) := by
  show (match lf x with
    | true => (a + v x, S)
    | false => (a, mapF m (kids x) ++ S)) = _
  rw [h]

/-- The coded step follows stepG. -/
theorem step_code {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (cd : α -> List Bool)
    (lfB vB kB : List Bool -> List Bool) (d0 : List Bool) (Dom : α -> Prop)
    (hl : forall x, Dom x -> lfB (cd x) = tr (bitv (lf x)))
    (hv : forall x, Dom x -> val (vB (cd x)) = v x)
    (hk : forall m x, Dom x -> kB (enc (tr m) (cd x)) = cList (cS cd) (mapF m (kids x)))
    (a : List Bool) (S : List (Nat × α)) (hS : forall p, p ∈ S -> Dom p.2) :
    Exists fun a' => stepK lfB vB kB d0 (stG cd a S) = stG cd a' (stepG lf v kids (val a) S).2 /\
      val a' = (stepG lf v kids (val a) S).1 /\ (NZ a -> NZ a') := by
  cases S with
  | nil =>
    refine ⟨a, ?_, rfl, fun h => h⟩
    show selE (stG cd a []) _ (tk 1 (fE (sE (enc a (enc [] []))))).length 0 = stG cd a []
    rw [(step_parts a []).2]
    exact sel_le _ _ 0 0 (Nat.le_refl 0)
  | cons p S =>
    obtain ⟨m, x⟩ := p
    have hx : Dom x := hS (m, x) (List.Mem.head S)
    have e1 := (step_parts a (cList (cS cd) ((m, x) :: S))).1
    have e2 := (step_parts a (cList (cS cd) ((m, x) :: S))).2
    have e3 : fET (cList (cS cd) ((m, x) :: S)) = enc (tr m) (cd x) := fET_enc _ _
    have e4 : sET (cList (cS cd) ((m, x) :: S)) = cList (cS cd) S := by rw [sET_val]; exact sE_enc _ _
    have e5 : (tk 1 (cList (cS cd) ((m, x) :: S))).length = 1 := tk1_enc _ _
    have e6 := cdS_head cd d0 m x S
    show Exists fun a' => selE (stG cd a ((m, x) :: S))
      (selE (enc (fE (stG cd a ((m, x) :: S))) (enc (sET (fE (sE (stG cd a ((m, x) :: S))))) []))
        (selE (enc (fE (stG cd a ((m, x) :: S))) (enc (kB (enc (dp 1 (fET (fET (fE (sE (stG cd a ((m, x) :: S)))))))
            (cdS d0 (fE (sE (stG cd a ((m, x) :: S)))))) ++ sET (fE (sE (stG cd a ((m, x) :: S))))) []))
          (enc (addBF (enc (fE (stG cd a ((m, x) :: S))) (enc (vB (cdS d0 (fE (sE (stG cd a ((m, x) :: S)))))) [])))
            (enc (sET (fE (sE (stG cd a ((m, x) :: S))))) []))
          (lfB (cdS d0 (fE (sE (stG cd a ((m, x) :: S)))))).length 0)
        (tk 1 (fET (fET (fE (sE (stG cd a ((m, x) :: S))))))).length 0)
      (tk 1 (fE (sE (stG cd a ((m, x) :: S))))).length 0 = stG cd a' (stepG lf v kids (val a) ((m, x) :: S)).2 /\
      val a' = (stepG lf v kids (val a) ((m, x) :: S)).1 /\ (NZ a -> NZ a')
    have ez : stG cd a ((m, x) :: S) = enc a (enc (cList (cS cd) ((m, x) :: S)) []) := rfl
    rw [ez, e1, e2, e3, e4, e5, e6, fET_enc, sel_gt _ _ 1 0 (Nat.succ_pos 0)]
    cases m with
    | zero =>
      rw [tk1_tr0, sel_le _ _ 0 0 (Nat.le_refl 0)]
      exact ⟨a, rfl, rfl, fun h => h⟩
    | succ m' =>
      rw [tk1_trs, sel_gt _ _ 1 0 (Nat.succ_pos 0), hl x hx]
      cases e : lf x with
      | true =>
        rw [len_t, sel_gt _ _ 1 0 (Nat.succ_pos 0), sg_leaf lf v kids (val a) m' x S e]
        refine ⟨addBF (enc a (enc (vB (cd x)) [])), rfl, ?_, fun h => nz_addBF a _ h⟩
        rw [addBF_val, hv x hx]
      | false =>
        rw [len_f, sel_le _ _ 0 0 (Nat.le_refl 0), sg_inner lf v kids (val a) m' x S e]
        refine ⟨a, ?_, rfl, fun h => h⟩
        show enc a (enc (kB (enc (dp 1 (true :: tr m')) (cd x)) ++ cList (cS cd) S) []) =
          enc a (enc (cList (cS cd) (mapF m' (kids x) ++ S)) [])
        rw [dp1, hk m' x hx, cList_app]

theorem dp1_tr : forall m : Nat, Exists fun m' => dp 1 (tr m) = tr m'
  | 0 => ⟨0, rfl⟩
  | m + 1 => ⟨m, dp1 true (tr m)⟩

theorem fET_nil : fET [] = [] := by rw [Found.Pnp261.fET_val]; rfl

section
variable {α : Type} (cd : α -> List Bool) (Dom : α -> Prop)

/-- The states whose stack nodes lie in Dom. -/
def SG (z : List Bool) : Prop :=
  Exists fun a => Exists fun S => z = stG cd a S /\ forall p : Nat × α, p ∈ S -> Dom p.2

/-- The codes of the nodes of Dom. -/
def PC (c : List Bool) : Prop := Exists fun x => Dom x /\ c = cd x

/-- The fuelled codes of the nodes of Dom. -/
def PK (c : List Bool) : Prop := Exists fun m => Exists fun x => Dom x /\ c = enc (tr m) (cd x)
end

theorem sg_e {α : Type} (cd : α -> List Bool) (Dom : α -> Prop) (z : List Bool) (h : SG cd Dom z) : IsE z := by
  have ⟨a, S, e, _⟩ := h
  exact ⟨a, _, e⟩

theorem sg_e2 {α : Type} (cd : α -> List Bool) (Dom : α -> Prop) (z : List Bool) (h : SG cd Dom z) : IsE2 z := by
  have ⟨a, S, e, _⟩ := h
  exact ⟨a, _, [], e⟩

/-- On a state the guarded head code is a code of Dom, and with the fuel part a fuelled code. -/
theorem pc_head {α : Type} (cd : α -> List Bool) (Dom : α -> Prop) (d0 : List Bool) (hd0 : PC cd Dom d0)
    (z : List Bool) (h : SG cd Dom z) :
    PC cd Dom (cdS d0 (fE (sE z))) /\ PK cd Dom (enc (dp 1 (fET (fET (fE (sE z))))) (cdS d0 (fE (sE z)))) := by
  have ⟨a, S, e, hS⟩ := h
  rw [e]
  show PC cd Dom (cdS d0 (fE (sE (enc a (enc (cList (cS cd) S) []))))) /\
    PK cd Dom (enc (dp 1 (fET (fET (fE (sE (enc a (enc (cList (cS cd) S) []))))))) (cdS d0 (fE (sE (enc a (enc (cList (cS cd) S) []))))))
  rw [(step_parts a _).2]
  cases S with
  | nil =>
    show PC cd Dom (cdS d0 []) /\ PK cd Dom (enc (dp 1 (fET (fET []))) (cdS d0 []))
    rw [cdS_nil]
    have ⟨x0, hx0, e0⟩ := hd0
    refine ⟨hd0, 0, x0, hx0, ?_⟩
    rw [fET_nil, fET_nil, e0]
    try rfl
  | cons p S =>
    obtain ⟨m, x⟩ := p
    have hx : Dom x := hS (m, x) (List.Mem.head S)
    rw [cdS_head]
    have e3 : fET (cList (cS cd) ((m, x) :: S)) = enc (tr m) (cd x) := fET_enc _ _
    rw [e3, fET_enc]
    have ⟨m', em⟩ := dp1_tr m
    rw [em]
    exact ⟨⟨x, hx, rfl⟩, m', x, hx, rfl⟩

/-- The coded step is computed on the states. -/
theorem cf_stepK {α : Type} (cd : α -> List Bool) (Dom : α -> Prop) (lfB vB kB : List Bool -> List Bool) (d0 : List Bool)
    (clf : CompF (PC cd Dom) lfB) (cvB : CompF (PC cd Dom) vB) (ckB : CompF (PK cd Dom) kB)
    (cd0 : CompF (fun _ => True) (fun _ => d0)) (hd0 : PC cd Dom d0) :
    CompF (SG cd Dom) (stepK lfB vB kB d0) := by
  have cA : CompF (SG cd Dom) fE := cf_mono IsE _ fE cf_fst (sg_e cd Dom)
  have cs : CompF (SG cd Dom) (fun z => fE (sE z)) := cf_mono IsE2 _ _ cf_snd (sg_e2 cd Dom)
  have cH : CompF (SG cd Dom) (fun z => fET (fE (sE z))) :=
    cf_comp _ (fun _ => True) _ fET cs cf_fET (fun _ _ => True.intro)
  have cR : CompF (SG cd Dom) (fun z => sET (fE (sE z))) :=
    cf_comp _ (fun _ => True) _ sET cs cf_sET (fun _ _ => True.intro)
  have cM : CompF (SG cd Dom) (fun z => fET (fET (fE (sE z)))) :=
    cf_comp _ (fun _ => True) _ fET cH cf_fET (fun _ _ => True.intro)
  have cHS : CompF (SG cd Dom) (fun z => sET (fET (fE (sE z)))) :=
    cf_comp _ (fun _ => True) _ sET cH cf_sET (fun _ _ => True.intro)
  have cT1 : forall g : List Bool -> List Bool, CompF (SG cd Dom) g -> CompF (SG cd Dom) (fun z => tr (tk 1 (g z)).length) :=
    fun g cg => cf_comp _ (fun _ => True) _ (fun y => tr y.length)
      (cf_tk2 _ (fun _ => tr 1) g (cf_one _) cg (fun _ => 1) (fun _ _ => rfl)) (cf_len _) (fun _ _ => True.intro)
  have cD0 : CompF (SG cd Dom) (fun _ => d0) := cf_mono (fun _ => True) _ _ cd0 (fun _ _ => True.intro)
  have cC : CompF (SG cd Dom) (fun z => cdS d0 (fE (sE z))) :=
    cf_selS _ (fun _ => d0) (fun z => sET (fET (fE (sE z)))) (fun z => (tk 1 (fE (sE z))).length) (fun _ => 0)
      cD0 cHS (cT1 _ cs) (cf_nil _)
  have cLf : CompF (SG cd Dom) (fun z => lfB (cdS d0 (fE (sE z)))) :=
    cf_comp _ (PC cd Dom) _ lfB cC clf (fun z h => (pc_head cd Dom d0 hd0 z h).1)
  have cLfL : CompF (SG cd Dom) (fun z => tr (lfB (cdS d0 (fE (sE z)))).length) :=
    cf_comp _ (fun _ => True) _ (fun y => tr y.length) cLf (cf_len _) (fun _ _ => True.intro)
  have cV : CompF (SG cd Dom) (fun z => vB (cdS d0 (fE (sE z)))) :=
    cf_comp _ (PC cd Dom) _ vB cC cvB (fun z h => (pc_head cd Dom d0 hd0 z h).1)
  have cKi : CompF (SG cd Dom) (fun z => enc (dp 1 (fET (fET (fE (sE z))))) (cdS d0 (fE (sE z)))) :=
    cf_cons2 _ _ _ (cf_dp2 _ (fun _ => tr 1) _ (cf_one _) cM (fun _ => 1) (fun _ _ => rfl)) cC
  have cK : CompF (SG cd Dom) (fun z => kB (enc (dp 1 (fET (fET (fE (sE z))))) (cdS d0 (fE (sE z))))) :=
    cf_comp _ (PK cd Dom) _ kB cKi ckB (fun z h => (pc_head cd Dom d0 hd0 z h).2)
  have cAdd : CompF (SG cd Dom) (fun z => addBF (enc (fE z) (enc (vB (cdS d0 (fE (sE z)))) []))) :=
    cf_comp _ RA _ addBF (cf_pair _ _ _ cA cV) cf_addBF (fun _ _ => ⟨_, _, rfl⟩)
  have oPop : CompF (SG cd Dom) (fun z => enc (fE z) (enc (sET (fE (sE z))) [])) :=
    cf_cons2 _ _ _ cA (cf_cons2 _ _ _ cR (cf_nil _))
  have oKids : CompF (SG cd Dom) (fun z => enc (fE z) (enc (kB (enc (dp 1 (fET (fET (fE (sE z))))) (cdS d0 (fE (sE z)))) ++
      sET (fE (sE z))) [])) :=
    cf_cons2 _ _ _ cA (cf_cons2 _ _ _ (cf_app2 _ _ _ cK cR) (cf_nil _))
  have oLeaf : CompF (SG cd Dom) (fun z => enc (addBF (enc (fE z) (enc (vB (cdS d0 (fE (sE z)))) []))) (enc (sET (fE (sE z))) [])) :=
    cf_cons2 _ _ _ cAdd (cf_cons2 _ _ _ cR (cf_nil _))
  have s3 := cf_selS _ _ _ (fun z => (lfB (cdS d0 (fE (sE z)))).length) (fun _ => 0) oKids oLeaf cLfL (cf_nil _)
  have s2 := cf_selS _ _ _ (fun z => (tk 1 (fET (fET (fE (sE z))))).length) (fun _ => 0) oPop s3 (cT1 _ cM) (cf_nil _)
  exact cf_ext _ _ _ (cf_selS _ _ _ (fun z => (tk 1 (fE (sE z))).length) (fun _ => 0) (cf_id _) s2 (cT1 _ cs) (cf_nil _))
    (fun _ _ => rfl)

end Found.Pnp648

#print axioms Found.Pnp648.tk1_len1
#print axioms Found.Pnp648.tk1_enc
#print axioms Found.Pnp648.tk1_tr0
#print axioms Found.Pnp648.tk1_trs
#print axioms Found.Pnp648.dp1_tr0
#print axioms Found.Pnp648.len_t
#print axioms Found.Pnp648.len_f
#print axioms Found.Pnp648.cdS_head
#print axioms Found.Pnp648.cdS_nil
#print axioms Found.Pnp648.step_parts
#print axioms Found.Pnp648.nz_addBits
#print axioms Found.Pnp648.nz_addBF
#print axioms Found.Pnp648.sg_leaf
#print axioms Found.Pnp648.sg_inner
#print axioms Found.Pnp648.step_code
#print axioms Found.Pnp648.dp1_tr
#print axioms Found.Pnp648.fET_nil
#print axioms Found.Pnp648.sg_e
#print axioms Found.Pnp648.sg_e2
#print axioms Found.Pnp648.pc_head
#print axioms Found.Pnp648.cf_stepK
