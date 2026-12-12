/-
  T330 piece 628. found/Pnp628 -- one step of the search loop is computed on codes (route W,
  algorithmic side: Pnp623.stepC as a computed map).

  The loop state is enc a (enc S (enc f [])): the binary accumulator a, the stack S coded as the
  list of entries cE n (t, rho) = enc (1^t) (vC rho n) (Pnp622), and the CNF code f = cF F. The
  step stepZ reads the head entry (Pnp261.fET, Pnp618.sET; nothing when the stack is empty), the
  first open clause (Pnp620.foF), and chooses (Pnp241.selE) between: popping an entry with t = 0
  or the empty stack; at a satisfied node adding 2^(free) (Pnp624.frF, Pnp627.addF); at an open
  node pushing the children (Pnp621.unF, Pnp622.kdF). On every state of the search with the
  variables of F below n it equals stepC (step_val), and it is computed there (cf_stepZ).
    * stS, oC, stepV, stepZ, SS;
    * cList_app, enc_app', fo_form, fo_shape, dp_oC, dps, fl, firstOpen_mem, uns_all, stepZ_gen, sv_zero,
      sv_leaf, sv_branch, ent_fET, ent_sET, step_val, tk1tr, dp1tr, parts, dom_RF, dom_RC, dom_PA, dom_RK, ss_e, ss_e2,
      ss_e3, cf_stepZ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp627
import found.Pnp623

namespace Found.Pnp628

open Found.RootComp (Lit Clause CNF)
open Found.Pnp4 (enc dbl)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_pair IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (IsE3 cf_snd cf_third)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Pnp238 (app_assoc')
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp327 (uns firstOpen clSat free upd)
open Found.Pnp607 (Asg kids)
open Found.Pnp611 (addP)
open Found.Pnp614 (cList cLit cCl cF)
open Found.Pnp615 (vC)
open Found.Pnp618 (sET sET_val cf_sET)
open Found.Pnp619 (AllB RC)
open Found.Pnp620 (foC gF stF gF_nil gF_cons sel_or foF cf_foF foF_val AllF RF dpn len_cF)
open Found.Pnp621 (unF cf_unF unF_val)
open Found.Pnp622 (cE kdF cf_kdF kdF_val RK tk1 dp1)
open Found.Pnp623 (stepC)
open Found.Pnp624 (frF cf_frF frF_val)
open Found.Pnp627 (PA addF cf_addF addF_val)

def stS (n : Nat) (a : List Bool) (S : List (Nat × Asg)) (F : CNF) : List Bool :=
  enc a (enc (cList (cE n) S) (enc (cF F) []))

def oC : Option Clause -> Clause
  | none => []
  | some C => C

/-- The step on the parts: accumulator, head count tt, head cells x, rest r, CNF code f. -/
def stepV (a tt x r f : List Bool) : List Bool :=
  enc (selE (addF (enc (frF x) (enc a []))) a ((dp (tk 1 tt).length (tr 1) ++ foF (enc f (enc x []))).length) 0)
    (enc (selE (kdF (enc (selE (unF (enc (dp 1 (foF (enc f (enc x [])))) (enc x []))) []
        ((dp (tk 1 tt).length (tr 1) ++ dp (foF (enc f (enc x []))).length (tr 1)).length) 0)
        (enc x (enc (dp 1 tt) []))) ++ r) r
      ((dp (tk 1 tt).length (tr 1) ++ dp (foF (enc f (enc x []))).length (tr 1)).length) 0) (enc f []))

def stepZ (z : List Bool) : List Bool :=
  stepV (fE z) (fET (fET (fE (sE z)))) (sET (fET (fE (sE z)))) (sET (fE (sE z))) (fE (sE (sE z)))

theorem enc_app' (a w v : List Bool) : enc a (w ++ v) = enc a w ++ v :=
  (app_assoc' (dbl a) (true :: true :: w) v).symm

theorem cList_app {α : Type} (f : α -> List Bool) : forall l1 l2 : List α, cList f (l1 ++ l2) = cList f l1 ++ cList f l2
  | [], _ => rfl
  | a :: l1, l2 => by
    show enc (f a) (cList f (l1 ++ l2)) = enc (f a) (cList f l1) ++ cList f l2
    rw [cList_app f l1 l2, enc_app']

/-- The answer of the first-open loop is always the code of an optional clause. -/
theorem fo_form (x : List Bool) : forall (i : Nat) (o : Option Clause) (Fs : CNF),
    Exists fun o' => Exists fun Fs' => iterL gF i (stF (foC o) Fs x) = stF (foC o') Fs' x
  | 0, o, Fs => ⟨o, Fs, rfl⟩
  | i + 1, o, [] => by
    have ⟨o', Fs', e⟩ := fo_form x i o []
    refine ⟨o', Fs', ?_⟩
    show iterL gF i (gF (stF (foC o) [] x)) = _
    rw [gF_nil]
    exact e
  | i + 1, o, C :: Fs => by
    show Exists fun o' => Exists fun Fs' => iterL gF i (gF (stF (foC o) (C :: Fs) x)) = stF (foC o') Fs' x
    rw [gF_cons]
    cases sel_or (true :: cCl C) (foC o) ((foC o) ++ (Found.Pnp619.clF (enc (cCl C) (enc x [])) ++ [])).length with
    | inl h =>
      rw [h]
      exact fo_form x i (some C) Fs
    | inr h =>
      rw [h]
      exact fo_form x i o Fs

theorem fo_shape (Fs : CNF) (x : List Bool) : Exists fun o => foF (enc (cF Fs) (enc x [])) = foC o := by
  have ⟨o', Fs', e⟩ := fo_form x (cF Fs).length none Fs
  refine ⟨o', ?_⟩
  show fE (iterL gF (fE (enc (cF Fs) (enc x []))).length (enc [] (enc (cF Fs) (enc x [])))) = _
  rw [fE_enc]
  show fE (iterL gF (cF Fs).length (stF (foC none) Fs x)) = _
  rw [e]
  exact fE_enc _ _

theorem dp_oC : forall o : Option Clause, dp 1 (foC o) = cCl (oC o)
  | none => rfl
  | some C => dp1 true (cCl C)

theorem dps (C : Clause) : dp 1 (foC (some C)) = cCl C := dp1 true (cCl C)

theorem fl (w : List Bool) : dp (true :: w).length (tr 1) = [] := dpn w.length

theorem firstOpen_mem (rho : Asg) (n : Nat) (C : Clause) : forall F : CNF, AllF n F -> firstOpen rho F = some C -> AllB n C
  | [], _, h => by cases h
  | D :: F, hF, h => by
    have h' : (match clSat rho D with | true => firstOpen rho F | false => some D) = some C := h
    cases hc : clSat rho D with
    | true =>
      rw [hc] at h'
      exact firstOpen_mem rho n C F hF.2 h'
    | false =>
      rw [hc] at h'
      cases h'
      exact hF.1

theorem uns_all (rho : Asg) (n : Nat) : forall C : Clause, AllB n C -> AllB n (uns rho C)
  | [], _ => True.intro
  | l :: C, h => by
    show AllB n (match rho l.2 with | none => l :: uns rho C | some _ => uns rho C)
    cases rho l.2 with
    | none => exact ⟨h.1, uns_all rho n C h.2⟩
    | some _ => exact uns_all rho n C h.2

theorem stepZ_gen (a s f : List Bool) :
    stepZ (enc a (enc s (enc f []))) = stepV a (fET (fET s)) (sET (fET s)) (sET s) f := by
  show stepV (fE (enc a (enc s (enc f [])))) (fET (fET (fE (sE (enc a (enc s (enc f []))))))) (sET (fET (fE (sE (enc a (enc s (enc f []))))))) (sET (fE (sE (enc a (enc s (enc f [])))))) (fE (sE (sE (enc a (enc s (enc f [])))))) = _
  rw [sE_enc, sE_enc, fE_enc, fE_enc, fE_enc]

/-- An entry with t = 0, or the empty stack: pop. -/
theorem sv_zero (a x r f : List Bool) : stepV a [] x r f = enc a (enc r (enc f [])) := by
  have h1 : selE (addF (enc (frF x) (enc a []))) a ((dp (tk 1 []).length (tr 1) ++ foF (enc f (enc x []))).length) 0 = a :=
    sel_gt _ _ _ 0 (Nat.succ_pos _)
  have h2 : forall K : List Bool,
      selE K r ((dp (tk 1 ([] : List Bool)).length (tr 1) ++ dp (foF (enc f (enc x []))).length (tr 1)).length) 0 = r :=
    fun K => sel_gt _ _ _ 0 (Nat.succ_pos _)
  show enc (selE (addF (enc (frF x) (enc a []))) a ((dp (tk 1 []).length (tr 1) ++ foF (enc f (enc x []))).length) 0)
    (enc (selE _ r ((dp (tk 1 ([] : List Bool)).length (tr 1) ++ dp (foF (enc f (enc x []))).length (tr 1)).length) 0)
      (enc f [])) = _
  rw [h1, h2]

theorem sv_leaf (a : List Bool) (t : Nat) (rho : Asg) (n : Nat) (r : List Bool) (F : CNF) (hF : AllF n F)
    (hf : firstOpen rho F = none) :
    stepV a (tr (t + 1)) (vC rho n) r (cF F) = enc (addP (free rho n) a) (enc r (enc (cF F) [])) := by
  show enc (selE (addF (enc (frF (vC rho n)) (enc a []))) a
      ((dp (tk 1 (true :: tr t)).length (tr 1) ++ foF (enc (cF F) (enc (vC rho n) []))).length) 0)
    (enc (selE _ r ((dp (tk 1 (true :: tr t)).length (tr 1) ++
      dp (foF (enc (cF F) (enc (vC rho n) []))).length (tr 1)).length) 0) (enc (cF F) [])) = _
  rw [tk1, foF_val rho n F hF, hf, frF_val, addF_val]
  have h1 : selE (addP (free rho n) a) a ((dp [true].length (tr 1) ++ foC none).length) 0 = addP (free rho n) a :=
    sel_le _ _ 0 0 (Nat.le_refl 0)
  have h2 : forall K : List Bool, selE K r ((dp [true].length (tr 1) ++ dp (foC none).length (tr 1)).length) 0 = r :=
    fun K => sel_gt _ _ 1 0 (Nat.succ_pos 0)
  rw [h1, h2]

theorem sv_branch (a : List Bool) (t : Nat) (rho : Asg) (n : Nat) (S0 : List (Nat × Asg)) (F : CNF) (hF : AllF n F)
    (C : Clause) (hf : firstOpen rho F = some C) :
    stepV a (tr (t + 1)) (vC rho n) (cList (cE n) S0) (cF F) =
      enc a (enc (cList (cE n) (kids t rho (uns rho C) ++ S0)) (enc (cF F) [])) := by
  have hC : AllB n C := firstOpen_mem rho n C F hF hf
  show enc (selE (addF (enc (frF (vC rho n)) (enc a []))) a
      ((dp (tk 1 (true :: tr t)).length (tr 1) ++ foF (enc (cF F) (enc (vC rho n) []))).length) 0)
    (enc (selE (kdF (enc (selE (unF (enc (dp 1 (foF (enc (cF F) (enc (vC rho n) [])))) (enc (vC rho n) []))) []
        ((dp (tk 1 (true :: tr t)).length (tr 1) ++ dp (foF (enc (cF F) (enc (vC rho n) []))).length (tr 1)).length) 0)
        (enc (vC rho n) (enc (dp 1 (true :: tr t)) []))) ++ cList (cE n) S0) (cList (cE n) S0)
      ((dp (tk 1 (true :: tr t)).length (tr 1) ++ dp (foF (enc (cF F) (enc (vC rho n) []))).length (tr 1)).length) 0)
      (enc (cF F) [])) = _
  rw [tk1, dp1, foF_val rho n F hF, hf]
  have e0 : dp (foC (some C)).length (tr 1) = [] := fl (cCl C)
  rw [e0]
  have h1 : selE (addF (enc (frF (vC rho n)) (enc a []))) a ((dp [true].length (tr 1) ++ foC (some C)).length) 0 = a :=
    sel_gt _ _ _ 0 (Nat.succ_pos _)
  have h2 : forall K L : List Bool, selE K L ((dp [true].length (tr 1) ++ ([] : List Bool)).length) 0 = K :=
    fun K L => sel_le _ _ 0 0 (Nat.le_refl 0)
  rw [h1, h2, h2, dps C, unF_val rho n C hC, kdF_val rho n t (uns rho C) (uns_all rho n C hC), cList_app]
  try rfl

theorem ent_fET (n t : Nat) (rho : Asg) (S0 : List (Nat × Asg)) :
    fET (cList (cE n) ((t, rho) :: S0)) = enc (tr t) (vC rho n) := fET_enc _ _

theorem ent_sET (n t : Nat) (rho : Asg) (S0 : List (Nat × Asg)) :
    sET (cList (cE n) ((t, rho) :: S0)) = cList (cE n) S0 := by
  rw [sET_val]
  exact sE_enc _ _

/-- The computed step is the search step on every state. -/
theorem step_val (n : Nat) (F : CNF) (hF : AllF n F) (a : List Bool) :
    forall S : List (Nat × Asg), stepZ (stS n a S F) = stS n (stepC F n a S).1 (stepC F n a S).2 F
  | [] => by
    show stepZ (enc a (enc [] (enc (cF F) []))) = enc a (enc [] (enc (cF F) []))
    rw [stepZ_gen]
    exact sv_zero a _ _ _
  | (0, rho) :: S0 => by
    show stepZ (enc a (enc (cList (cE n) ((0, rho) :: S0)) (enc (cF F) []))) = enc a (enc (cList (cE n) S0) (enc (cF F) []))
    rw [stepZ_gen, ent_fET, ent_sET, fET_enc, sET_val, sE_enc]
    exact sv_zero a _ _ _
  | (t + 1, rho) :: S0 => by
    show stepZ (enc a (enc (cList (cE n) ((t + 1, rho) :: S0)) (enc (cF F) []))) =
      stS n (match firstOpen rho F with
        | none => (addP (free rho n) a, S0)
        | some C => (a, kids t rho (uns rho C) ++ S0)).1 (match firstOpen rho F with
        | none => (addP (free rho n) a, S0)
        | some C => (a, kids t rho (uns rho C) ++ S0)).2 F
    rw [stepZ_gen, ent_fET, ent_sET, fET_enc, sET_val, sE_enc]
    cases hf : firstOpen rho F with
    | none => exact sv_leaf a t rho n _ F hF hf
    | some C => exact sv_branch a t rho n S0 F hF C hf

def SS (z : List Bool) : Prop :=
  Exists fun n => Exists fun a => Exists fun S => Exists fun F => AllF n F /\ z = stS n a S F

theorem ss_e (z : List Bool) (h : SS z) : IsE z := by
  have ⟨n, a, S, F, _, hz⟩ := h
  exact ⟨a, _, hz⟩

theorem ss_e2 (z : List Bool) (h : SS z) : IsE2 z := by
  have ⟨n, a, S, F, _, hz⟩ := h
  exact ⟨a, _, _, hz⟩

theorem ss_e3 (z : List Bool) (h : SS z) : IsE3 z := by
  have ⟨n, a, S, F, _, hz⟩ := h
  exact ⟨a, _, _, [], hz⟩

theorem tk1tr (t : Nat) : tk 1 (tr (t + 1)) = [true] := tk1 true (tr t)
theorem dp1tr (t : Nat) : dp 1 (tr (t + 1)) = tr t := dp1 true (tr t)

/-- The parts read from a state: count, cells, CNF code, accumulator. -/
theorem parts (n : Nat) (a : List Bool) (S : List (Nat × Asg)) (F : CNF) :
    Exists fun t => Exists fun rho => Exists fun m =>
      fET (fET (fE (sE (stS n a S F)))) = tr t /\ sET (fET (fE (sE (stS n a S F)))) = vC rho m /\
      fE (sE (sE (stS n a S F))) = cF F /\ fE (stS n a S F) = a /\
      ((S = [] /\ t = 0) \/ (m = n /\ Exists fun S0 => S = (t, rho) :: S0)) := by
  have e1 : fE (sE (stS n a S F)) = cList (cE n) S := by
    show fE (sE (enc a (enc (cList (cE n) S) (enc (cF F) [])))) = _
    rw [sE_enc, fE_enc]
  have e2 : fE (sE (sE (stS n a S F))) = cF F := by
    show fE (sE (sE (enc a (enc (cList (cE n) S) (enc (cF F) []))))) = _
    rw [sE_enc, sE_enc, fE_enc]
  have e3 : fE (stS n a S F) = a := fE_enc _ _
  rw [e1, e2, e3]
  cases S with
  | nil => exact ⟨0, fun _ => none, 0, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | cons p S0 =>
    cases p with
    | mk t rho =>
      refine ⟨t, rho, n, ?_, ?_, rfl, rfl, Or.inr ⟨rfl, S0, rfl⟩⟩
      · rw [ent_fET]
        exact fET_enc _ _
      · rw [ent_fET, sET_val]
        exact sE_enc _ _

theorem dom_RF (z : List Bool) (h : SS z) : RF (enc (fE (sE (sE z))) (enc (sET (fET (fE (sE z)))) [])) := by
  have ⟨n, a, S, F, _, hz⟩ := h
  have ⟨t, rho, m, _, h2, h3, _⟩ := parts n a S F
  rw [hz, h2, h3]
  exact ⟨F, vC rho m, rfl⟩

theorem dom_RC (z : List Bool) (h : SS z) :
    RC (enc (dp 1 (foF (enc (fE (sE (sE z))) (enc (sET (fET (fE (sE z)))) [])))) (enc (sET (fET (fE (sE z)))) [])) := by
  have ⟨n, a, S, F, _, hz⟩ := h
  have ⟨t, rho, m, _, h2, h3, _⟩ := parts n a S F
  rw [hz, h2, h3]
  have ⟨o, ho⟩ := fo_shape F (vC rho m)
  rw [ho, dp_oC]
  exact ⟨oC o, vC rho m, rfl⟩

theorem dom_PA (z : List Bool) (h : SS z) : PA (enc (frF (sET (fET (fE (sE z))))) (enc (fE z) [])) := by
  have ⟨n, a, S, F, _, hz⟩ := h
  have ⟨t, rho, m, _, h2, _, h4, _⟩ := parts n a S F
  rw [hz, h2, frF_val, h4]
  exact ⟨free rho m, a, rfl⟩

theorem dom_RK (z : List Bool) (h : SS z) :
    RK (enc (selE (unF (enc (dp 1 (foF (enc (fE (sE (sE z))) (enc (sET (fET (fE (sE z)))) []))))
        (enc (sET (fET (fE (sE z)))) []))) []
      ((dp (tk 1 (fET (fET (fE (sE z))))).length (tr 1) ++
        dp (foF (enc (fE (sE (sE z))) (enc (sET (fET (fE (sE z)))) []))).length (tr 1)).length) 0)
      (enc (sET (fET (fE (sE z)))) (enc (dp 1 (fET (fET (fE (sE z))))) []))) := by
  have ⟨n, a, S, F, hF, hz⟩ := h
  have ⟨t, rho, m, h1, h2, h3, _, hc⟩ := parts n a S F
  rw [hz, h1, h2, h3]
  cases hc with
  | inl hc =>
    rw [hc.2]
    refine ⟨[], rho, m, 0, True.intro, ?_⟩
    exact congrArg (fun w => enc w (enc (vC rho m) (enc (tr 0) []))) (sel_gt _ _ _ 0 (Nat.succ_pos _))
  | inr hc =>
    have ⟨hm, _, _⟩ := hc
    rw [hm]
    cases t with
    | zero =>
      refine ⟨[], rho, n, 0, True.intro, ?_⟩
      exact congrArg (fun w => enc w (enc (vC rho n) (enc (tr 0) []))) (sel_gt _ _ _ 0 (Nat.succ_pos _))
    | succ t' =>
      rw [tk1tr, dp1tr, foF_val rho n F hF]
      cases hf : firstOpen rho F with
      | none =>
        refine ⟨[], rho, n, t', True.intro, ?_⟩
        exact congrArg (fun w => enc w (enc (vC rho n) (enc (tr t') []))) (sel_gt _ _ 1 0 (Nat.succ_pos 0))
      | some C =>
        have hC : AllB n C := firstOpen_mem rho n C F hF hf
        have e0 : dp (foC (some C)).length (tr 1) = [] := fl (cCl C)
        rw [e0]
        have e1 : selE (unF (enc (dp 1 (foC (some C))) (enc (vC rho n) []))) []
            ((dp [true].length (tr 1) ++ ([] : List Bool)).length) 0 = cCl (uns rho C) := by
          refine (sel_le (unF (enc (dp 1 (foC (some C))) (enc (vC rho n) []))) [] 0 0 (Nat.le_refl 0)).trans ?_
          rw [dps C, unF_val rho n C hC]
        rw [e1]
        exact ⟨uns rho C, rho, n, t', uns_all rho n C hC, rfl⟩

theorem cf_stepZ : CompF SS stepZ := by
  have cA : CompF SS fE := cf_mono IsE SS fE cf_fst ss_e
  have cS : CompF SS (fun z => fE (sE z)) := cf_mono IsE2 SS _ cf_snd ss_e2
  have cFc : CompF SS (fun z => fE (sE (sE z))) := cf_mono IsE3 SS _ cf_third ss_e3
  have cH : CompF SS (fun z => fET (fE (sE z))) := cf_comp SS (fun _ => True) _ fET cS cf_fET (fun _ _ => True.intro)
  have cTT : CompF SS (fun z => fET (fET (fE (sE z)))) := cf_comp SS (fun _ => True) _ fET cH cf_fET (fun _ _ => True.intro)
  have cX : CompF SS (fun z => sET (fET (fE (sE z)))) := cf_comp SS (fun _ => True) _ sET cH cf_sET (fun _ _ => True.intro)
  have cR : CompF SS (fun z => sET (fE (sE z))) := cf_comp SS (fun _ => True) _ sET cS cf_sET (fun _ _ => True.intro)
  have cFo : CompF SS (fun z => foF (enc (fE (sE (sE z))) (enc (sET (fET (fE (sE z)))) []))) :=
    cf_comp SS RF _ foF (cf_pair SS _ _ cFc cX) cf_foF dom_RF
  have cU1 : CompF SS (fun z => tk 1 (fET (fET (fE (sE z))))) :=
    cf_tk2 SS (fun _ => tr 1) _ (cf_one SS) cTT (fun _ => 1) (fun _ _ => rfl)
  have cU1L : CompF SS (fun z => tr (tk 1 (fET (fET (fE (sE z))))).length) :=
    cf_comp SS (fun _ => True) _ (fun y => tr y.length) cU1 (cf_len _) (fun _ _ => True.intro)
  have cDu : CompF SS (fun z => dp (tk 1 (fET (fET (fE (sE z))))).length (tr 1)) :=
    cf_dp2 SS _ (fun _ => tr 1) cU1L (cf_one SS) (fun z => (tk 1 (fET (fET (fE (sE z))))).length) (fun _ _ => rfl)
  have cC1 : CompF SS (fun z => tr (dp (tk 1 (fET (fET (fE (sE z))))).length (tr 1) ++
      foF (enc (fE (sE (sE z))) (enc (sET (fET (fE (sE z)))) []))).length) :=
    cf_comp SS (fun _ => True) _ (fun y => tr y.length) (cf_app2 SS _ _ cDu cFo) (cf_len _) (fun _ _ => True.intro)
  have cFoL : CompF SS (fun z => tr (foF (enc (fE (sE (sE z))) (enc (sET (fET (fE (sE z)))) []))).length) :=
    cf_comp SS (fun _ => True) _ (fun y => tr y.length) cFo (cf_len _) (fun _ _ => True.intro)
  have cDfo : CompF SS (fun z => dp (foF (enc (fE (sE (sE z))) (enc (sET (fET (fE (sE z)))) []))).length (tr 1)) :=
    cf_dp2 SS _ (fun _ => tr 1) cFoL (cf_one SS) _ (fun _ _ => rfl)
  have cC2 : CompF SS (fun z => tr (dp (tk 1 (fET (fET (fE (sE z))))).length (tr 1) ++
      dp (foF (enc (fE (sE (sE z))) (enc (sET (fET (fE (sE z)))) []))).length (tr 1)).length) :=
    cf_comp SS (fun _ => True) _ (fun y => tr y.length) (cf_app2 SS _ _ cDu cDfo) (cf_len _) (fun _ _ => True.intro)
  have cUn : CompF SS (fun z => unF (enc (dp 1 (foF (enc (fE (sE (sE z))) (enc (sET (fET (fE (sE z)))) []))))
      (enc (sET (fET (fE (sE z)))) []))) :=
    cf_comp SS RC _ unF (cf_pair SS _ _ (cf_dp2 SS (fun _ => tr 1) _ (cf_one SS) cFo (fun _ => 1) (fun _ _ => rfl)) cX)
      cf_unF dom_RC
  have cLs := cf_selS SS _ (fun _ => []) _ (fun _ => 0) cUn (cf_nil SS) cC2 (cf_nil SS)
  have cD1 : CompF SS (fun z => dp 1 (fET (fET (fE (sE z))))) :=
    cf_dp2 SS (fun _ => tr 1) _ (cf_one SS) cTT (fun _ => 1) (fun _ _ => rfl)
  have cKd := cf_comp SS RK _ kdF (cf_cons2 SS _ _ cLs (cf_pair SS _ _ cX cD1)) cf_kdF dom_RK
  have cFr : CompF SS (fun z => frF (sET (fET (fE (sE z))))) :=
    cf_comp SS (fun _ => True) _ frF cX cf_frF (fun _ _ => True.intro)
  have cAd := cf_comp SS PA _ addF (cf_pair SS _ _ cFr cA) cf_addF dom_PA
  have cA' := cf_selS SS _ fE _ (fun _ => 0) cAd cA cC1 (cf_nil SS)
  have cS' := cf_selS SS _ _ _ (fun _ => 0) (cf_app2 SS _ _ cKd cR) cR cC2 (cf_nil SS)
  exact cf_ext SS _ _ (cf_cons2 SS _ _ cA' (cf_cons2 SS _ _ cS' (cf_cons2 SS _ _ cFc (cf_nil SS)))) (fun _ _ => rfl)

end Found.Pnp628
#print axioms Found.Pnp628.enc_app'
#print axioms Found.Pnp628.cList_app
#print axioms Found.Pnp628.fo_form
#print axioms Found.Pnp628.fo_shape
#print axioms Found.Pnp628.dp_oC
#print axioms Found.Pnp628.dps
#print axioms Found.Pnp628.fl
#print axioms Found.Pnp628.firstOpen_mem
#print axioms Found.Pnp628.uns_all
#print axioms Found.Pnp628.stepZ_gen
#print axioms Found.Pnp628.sv_zero
#print axioms Found.Pnp628.sv_leaf
#print axioms Found.Pnp628.sv_branch
#print axioms Found.Pnp628.ent_fET
#print axioms Found.Pnp628.ent_sET
#print axioms Found.Pnp628.step_val
#print axioms Found.Pnp628.tk1tr
#print axioms Found.Pnp628.dp1tr
#print axioms Found.Pnp628.parts
#print axioms Found.Pnp628.dom_RF
#print axioms Found.Pnp628.dom_RC
#print axioms Found.Pnp628.dom_PA
#print axioms Found.Pnp628.dom_RK
#print axioms Found.Pnp628.ss_e
#print axioms Found.Pnp628.ss_e2
#print axioms Found.Pnp628.ss_e3
#print axioms Found.Pnp628.cf_stepZ
