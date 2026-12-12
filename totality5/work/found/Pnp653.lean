/-
  T330 piece 653. found/Pnp653 -- the tree loop as a while loop on flagged codes (route W,
  algorithmic side: Pnp629 for any tree whose node operations are computed on codes).

  gK z = stepK z ++ [flag] with the flag of Pnp629 (1 exactly when the new stack is not empty) is
  computed on the states whose stack nodes lie in Dom (cf_gK). The while rounds hK w = gK (dl w)
  follow the binary loop iterB of Pnp652 whatever the flags (iterW_valB). From the one-entry
  stack [(m, x)] the stack becomes empty for the first time at a step K <= nd m x; the while loop
  stops after K rounds with the tree value in binary, without high zeros (stop_runB).
    * gK, hK, NEB;
    * flg_nilK, flg_consK, flg_oneK, stack_ofK, dom_stepB, pair_nil, gK_val, cf_gK, iterW_valB, first_emptyB, stop_runB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp652
import found.Pnp629

namespace Found.Pnp653

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE2 fE sE fE_enc sE_enc)
open Found.Owf221 (cf_snd)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2)
open Found.Owf305 (bitv)
open Found.Pnp611 (val)
open Found.Pnp613 (dl dl_snoc lb lb_snoc)
open Found.Pnp614 (cList)
open Found.Pnp624 (fz)
open Found.Pnp629 (flg tr_s)
open Found.Pnp631 (NZ)
open Found.Pnp635 (mapF stepG iterG tv nd run_tree)
open Found.Pnp648 (cS stG stepK SG PC PK cf_stepK)
open Found.Pnp649 (dom_step)
open Found.Pnp651 (nil_fix)
open Found.Pnp652 (stepB iterB step_codeB stepB_rel iterB_rel shiftB)

theorem flg_nilK {α : Type} (cd : α -> List Bool) : flg (cList (cS cd) ([] : List (Nat × α))) = [false] := rfl

theorem flg_consK {α : Type} (cd : α -> List Bool) (p : Nat × α) (S : List (Nat × α)) :
    flg (cList (cS cd) (p :: S)) = [true] := by
  show tk 1 (tr (enc (cS cd p) (cList (cS cd) S)).length ++ fz) = [true]
  rw [enc_len, tr_s]
  exact Found.Pnp622.tk1 true _

theorem flg_oneK {α : Type} (cd : α -> List Bool) : forall S : List (Nat × α), Exists fun b => flg (cList (cS cd) S) = [b]
  | [] => ⟨false, flg_nilK cd⟩
  | p :: S => ⟨true, flg_consK cd p S⟩

theorem stack_ofK {α : Type} (cd : α -> List Bool) (a : List Bool) (S : List (Nat × α)) :
    fE (sE (stG cd a S)) = cList (cS cd) S := by
  show fE (sE (enc a (enc (cList (cS cd) S) []))) = _
  rw [sE_enc, fE_enc]

section
variable (lfB vB kB : List Bool -> List Bool) (d0 : List Bool)

def gK (z : List Bool) : List Bool := stepK lfB vB kB d0 z ++ flg (fE (sE (stepK lfB vB kB d0 z)))

def hK (w : List Bool) : List Bool := gK lfB vB kB d0 (dl w)
end

theorem dom_stepB {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (cd : α -> List Bool)
    (vB : List Bool -> List Bool) (Dom : α -> Prop) (hv : forall x, Dom x -> val (vB (cd x)) = v x)
    (hD : forall x, Dom x -> lf x = false -> forall y, y ∈ kids x -> Dom y) (a : List Bool) (S : List (Nat × α)) (hS : forall p, p ∈ S -> Dom p.2) :
    forall p, p ∈ (stepB lf kids cd vB a S).2 -> Dom p.2 := by
  rw [(stepB_rel lf v kids cd vB Dom hv a S hS).1]
  exact dom_step lf v kids Dom hD (val a) S hS

theorem pair_nil {α : Type} (q : Nat × List (Nat × α)) (h : q.2 = []) : q = (q.1, []) := by
  cases q with
  | mk a s =>
    have h' : s = [] := h
    rw [h']

section
variable {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (cd : α -> List Bool)
  (lfB vB kB : List Bool -> List Bool) (d0 : List Bool) (Dom : α -> Prop)
  (hl : forall x, Dom x -> lfB (cd x) = tr (bitv (lf x)))
  (hv : forall x, Dom x -> val (vB (cd x)) = v x)
  (hk : forall m x, Dom x -> kB (enc (tr m) (cd x)) = cList (cS cd) (mapF m (kids x)))
  (hD : forall x, Dom x -> lf x = false -> forall y, y ∈ kids x -> Dom y)
include hl hv hk hD

omit hv hD in
theorem gK_val (a : List Bool) (S : List (Nat × α)) (hS : forall p, p ∈ S -> Dom p.2) :
    gK lfB vB kB d0 (stG cd a S) =
      stG cd (stepB lf kids cd vB a S).1 (stepB lf kids cd vB a S).2 ++ flg (cList (cS cd) (stepB lf kids cd vB a S).2) := by
  show stepK lfB vB kB d0 (stG cd a S) ++ flg (fE (sE (stepK lfB vB kB d0 (stG cd a S)))) = _
  rw [step_codeB lf kids cd lfB vB kB d0 Dom hl hk a S hS, stack_ofK]

omit hv hD in
theorem cf_gK (clf : CompF (PC cd Dom) lfB) (cvB : CompF (PC cd Dom) vB) (ckB : CompF (PK cd Dom) kB)
    (cd0 : CompF (fun _ => True) (fun _ => d0)) (hd0 : PC cd Dom d0) : CompF (SG cd Dom) (gK lfB vB kB d0) := by
  have cZ : CompF (SG cd Dom) (stepK lfB vB kB d0) := cf_stepK cd Dom lfB vB kB d0 clf cvB ckB cd0 hd0
  have cS : CompF (SG cd Dom) (fun z => fE (sE (stepK lfB vB kB d0 z))) :=
    cf_comp _ IsE2 _ (fun y => fE (sE y)) cZ cf_snd (fun z h => by
      have ⟨a, S, hz, hS⟩ := h
      rw [hz, step_codeB lf kids cd lfB vB kB d0 Dom hl hk a S hS]
      exact ⟨_, _, _, rfl⟩)
  have cL : CompF (SG cd Dom) (fun z => tr (fE (sE (stepK lfB vB kB d0 z))).length) :=
    cf_comp _ (fun _ => True) _ (fun y => tr y.length) cS (cf_len _) (fun _ _ => True.intro)
  have cFz : CompF (SG cd Dom) (fun _ => fz) :=
    cf_tk2 _ (fun _ => tr 1) (fun _ => enc (tr 1) []) (cf_one _) (cf_cons2 _ _ _ (cf_one _) (cf_nil _))
      (fun _ => 1) (fun _ _ => rfl)
  have cFl : CompF (SG cd Dom) (fun z => flg (fE (sE (stepK lfB vB kB d0 z)))) :=
    cf_tk2 _ (fun _ => tr 1) _ (cf_one _) (cf_app2 _ _ _ cL cFz) (fun _ => 1) (fun _ _ => rfl)
  exact cf_app2 _ _ _ cZ cFl

/-- The while rounds follow the binary loop, whatever the flag. -/
theorem iterW_valB : forall (m : Nat) (a : List Bool) (S : List (Nat × α)) (b : Bool), (forall p, p ∈ S -> Dom p.2) ->
    iterL (hK lfB vB kB d0) (m + 1) (stG cd a S ++ [b]) =
      stG cd (iterB lf kids cd vB (m + 1) (a, S)).1 (iterB lf kids cd vB (m + 1) (a, S)).2 ++
        flg (cList (cS cd) (iterB lf kids cd vB (m + 1) (a, S)).2)
  | 0, a, S, b, hS => by
    show gK lfB vB kB d0 (dl (stG cd a S ++ [b])) = _
    rw [dl_snoc, gK_val lf kids cd lfB vB kB d0 Dom hl hk a S hS]
    try rfl
  | m + 1, a, S, b, hS => by
    show iterL (hK lfB vB kB d0) (m + 1) (gK lfB vB kB d0 (dl (stG cd a S ++ [b]))) = _
    rw [dl_snoc, gK_val lf kids cd lfB vB kB d0 Dom hl hk a S hS]
    have hS1 := dom_stepB lf v kids cd vB Dom hv hD a S hS
    have ⟨c, hc⟩ := flg_oneK cd (stepB lf kids cd vB a S).2
    rw [hc]
    rw [iterW_valB m (stepB lf kids cd vB a S).1 (stepB lf kids cd vB a S).2 c hS1, shiftB]

end

/-- A stack that is not empty. -/
def NEB {α : Type} (S : List (Nat × α)) : Prop := Exists fun p => Exists fun S' => S = p :: S'

theorem first_emptyB {β : Type} (it : Nat -> List (Nat × β)) : forall m : Nat,
    (forall i, i <= m -> NEB (it i)) \/ (Exists fun K => K <= m /\ it K = [] /\ forall i, i < K -> NEB (it i))
  | 0 => by
    cases h : it 0 with
    | nil => exact Or.inr ⟨0, Nat.le_refl 0, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | cons p S' =>
      refine Or.inl (fun i hi => ?_)
      have e : i = 0 := Nat.le_antisymm hi (Nat.zero_le _)
      rw [e]
      exact ⟨p, S', h⟩
  | m + 1 => by
    cases first_emptyB it m with
    | inr h =>
      have ⟨K, hK, h1, h2⟩ := h
      exact Or.inr ⟨K, Nat.le_succ_of_le hK, h1, h2⟩
    | inl h =>
      cases hs : it (m + 1) with
      | nil => exact Or.inr ⟨m + 1, Nat.le_refl _, hs, fun i hi => h i (Nat.le_of_lt_succ hi)⟩
      | cons p S' =>
        refine Or.inl (fun i hi => ?_)
        cases Nat.lt_or_ge i (m + 1) with
        | inl hl => exact h i (Nat.le_of_lt_succ hl)
        | inr hg =>
          have e : i = m + 1 := Nat.le_antisymm hi hg
          rw [e]
          exact ⟨p, S', hs⟩

/-- From [(m, x)] the stack is empty for the first time at some K <= nd m x, with the tree value. -/
theorem stop_runB {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (cd : α -> List Bool)
    (vB : List Bool -> List Bool) (Dom : α -> Prop) (hv : forall x, Dom x -> val (vB (cd x)) = v x)
    (hD : forall x, Dom x -> lf x = false -> forall y, y ∈ kids x -> Dom y)
    (hne : forall x, lf x = false -> Exists fun y => Exists fun ys => kids x = y :: ys) (m : Nat) (x : α) (hx : Dom x) :
    Exists fun K => K <= nd lf kids m x /\ (iterB lf kids cd vB K ([], [(m, x)])).2 = [] /\
      val (iterB lf kids cd vB K ([], [(m, x)])).1 = tv lf v kids m x /\ NZ (iterB lf kids cd vB K ([], [(m, x)])).1 /\
      forall i, i < K -> NEB (iterB lf kids cd vB i ([], [(m, x)])).2 := by
  have hS0 : forall p, p ∈ [(m, x)] -> Dom p.2 := fun p hp => by
    cases hp with
    | head => exact hx
    | tail _ h => cases h
  have rel := iterB_rel lf v kids cd vB Dom hv hD [] [(m, x)] hS0 True.intro
  have r := (run_tree lf v kids hne m x).1
  have rN : (iterB lf kids cd vB (nd lf kids m x) ([], [(m, x)])).2 = [] := by
    rw [(rel (nd lf kids m x)).1]
    have r' : iterG lf v kids (nd lf kids m x) (val [], [(m, x)]) = (tv lf v kids m x, []) := r
    rw [r']
  have pick : Exists fun K => K <= nd lf kids m x /\ (iterB lf kids cd vB K ([], [(m, x)])).2 = [] /\
      forall i, i < K -> NEB (iterB lf kids cd vB i ([], [(m, x)])).2 := by
    cases first_emptyB (fun i => (iterB lf kids cd vB i ([], [(m, x)])).2) (nd lf kids m x) with
    | inr h => exact h
    | inl h =>
      have ⟨p, S', e⟩ := h (nd lf kids m x) (Nat.le_refl _)
      have e' : (iterB lf kids cd vB (nd lf kids m x) ([], [(m, x)])).2 = p :: S' := e
      rw [rN] at e'
      cases e'
  have ⟨K, hK, hE, hN⟩ := pick
  refine ⟨K, hK, hE, ?_, (rel K).2.2.1, hN⟩
  rw [(rel K).2.1]
  have ⟨j, ej⟩ := Found.Pnp636.le_ex hK
  have hG : (iterG lf v kids K (val [], [(m, x)])).2 = [] := by rw [← (rel K).1]; exact hE
  have fx : iterG lf v kids (K + j) (val [], [(m, x)]) = iterG lf v kids K (val [], [(m, x)]) := by
    rw [Found.Pnp635.iter_add]
    rw [pair_nil _ hG, nil_fix]
  rw [← ej] at fx
  have r' : iterG lf v kids (nd lf kids m x) (val [], [(m, x)]) = (tv lf v kids m x, []) := r
  rw [r'] at fx
  rw [← fx]

end Found.Pnp653

#print axioms Found.Pnp653.flg_nilK
#print axioms Found.Pnp653.flg_consK
#print axioms Found.Pnp653.flg_oneK
#print axioms Found.Pnp653.stack_ofK
#print axioms Found.Pnp653.dom_stepB
#print axioms Found.Pnp653.pair_nil
#print axioms Found.Pnp653.gK_val
#print axioms Found.Pnp653.cf_gK
#print axioms Found.Pnp653.iterW_valB
#print axioms Found.Pnp653.first_emptyB
#print axioms Found.Pnp653.stop_runB
