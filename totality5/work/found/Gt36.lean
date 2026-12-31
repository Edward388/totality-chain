/-
  T194 (classifying topos), part 36. found/Gt36 — toward the universal
  model: the generic sort [y : ⊤], elements at a stage A are arrows
  A → [y : ⊤]; the graph formula of k elements (context v̄, x̄) and its
  reading; locally, every tuple of elements has values (graph totality).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt35

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

/-- the generic sort -/
def U1 : SObj := ⟨1, .top, trivial⟩

/-- renaming for the i-th element: y ↦ v_i, x_j ↦ position j + k -/
def gσ (k i : Nat) : Nat → Nat
  | 0 => i
  | j + 1 => j + k

/-- the graph of k elements of A -/
def grK {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) : GFm :=
  conjG (lmapG (fun i => renG (gσ k i) (ρ i).1) (rangeG k))

theorem fv_gσ (A : SObj) (k i : Nat) (hi : i < k) : ∀ j, j < 1 + A.n → gσ k i j < k + A.n
  | 0, _ => Nat.lt_of_lt_of_le hi (Nat.le_add_right k A.n)
  | j + 1, h => by
    show j + k < k + A.n
    have h' : j + 1 < A.n + 1 := by rw [Nat.add_comm A.n 1]; exact h
    rw [Nat.add_comm j k]
    exact Nat.add_lt_add_left (Nat.lt_of_succ_lt_succ h') k

theorem fv_grK {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) : FVg (k + A.n) (grK T ρ k) :=
  fv_conjG _ _ (fun x hx => match mem_lmapG _ hx with
    | ⟨i, hi, e⟩ => by
      rw [e]
      exact fv_ren _ (fv_gσ A k i (mem_rangeG k i hi)) (ρ i).2.1)

section R

variable {C : ECat.{0, 0}} (J : GTop C) (M : @GStr C)

theorem force_grK {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) {c : C.Ob} (W : Nat → (M.P.obj c).car) :
    force J M c W (grK T ρ k) ↔ ∀ i, i < k → force J M c (extV M (fun j => W (j + k)) (W i)) (ρ i).1 :=
  (force_conjG J M W _).trans
    ⟨fun h i hi => force_eqval J M (ρ := fun n => W (gσ k i n)) (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl) _ ((force_ren J M (ρ i).1 (gσ k i) W).1 (h _ (lmapG_mem _ _ (rangeG_mem k i hi)))),
     fun h x hx => match mem_lmapG _ hx with
      | ⟨i, hi, e⟩ => by
        rw [e]
        exact (force_ren J M (ρ i).1 (gσ k i) W).2 (force_eqval J M (ρ' := fun n => W (gσ k i n)) (fun n => match n with
          | 0 => rfl
          | _ + 1 => rfl) _ (h i (mem_rangeG k i hi)))⟩

end R

/-- extend k values by one more -/
def pickV {X : Type} (k : Nat) (w : Nat → X) (y : X) (i : Nat) : X :=
  match Nat.decLt i k with
  | isTrue _ => w i
  | isFalse _ => y

theorem pick_lt {X : Type} {k i : Nat} (w : Nat → X) (y : X) (h : i < k) : pickV k w y i = w i := by
  unfold pickV
  match Nat.decLt i k with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem pick_eq {X : Type} (k : Nat) (w : Nat → X) (y : X) : pickV k w y k = y := by
  unfold pickV
  match Nat.decLt k k with
  | isTrue h' => exact absurd h' (Nat.lt_irrefl k)
  | isFalse _ => rfl

section Tot

variable (N : SModel T) {A : SObj} (ρ : Nat → (SynCat T).Hom A U1)

theorem ext_resR {c d e : N.D.Ob} (g : N.D.Hom d c) (h : N.D.Hom e d) (σ : Nat → (N.M.P.obj c).car)
    (y : (N.M.P.obj d).car) :
    ∀ n, (N.M.P.obj e).eqv (resV N.M h (extV N.M (resV N.M g σ) y) n) (extV N.M (resV N.M (N.D.comp h g) σ) (N.M.P.map h y) n)
  | 0 => (N.M.P.obj e).refl _
  | n + 1 => res_comp N.M g h σ n

theorem ext_comp {c d e : N.D.Ob} (g : N.D.Hom d c) (h : N.D.Hom e d) (σ : Nat → (N.M.P.obj c).car)
    (y : (N.M.P.obj e).car) :
    ∀ n, (N.M.P.obj e).eqv (extV N.M (resV N.M h (resV N.M g σ)) y n) (extV N.M (resV N.M (N.D.comp h g) σ) y n)
  | 0 => (N.M.P.obj e).refl _
  | n + 1 => res_comp N.M g h σ n

/-- stages where all k elements have values -/
def TotS (k : Nat) {c : N.D.Ob} (σ : Nat → (N.M.P.obj c).car) : Sieve N.D c where
  S := fun {d} g => ∃ w : Nat → (N.M.P.obj d).car, ∀ i, i < k → force N.K N.M d (extV N.M (resV N.M g σ) (w i)) (ρ i).1
  resp := fun {_} {g g'} e ⟨w, hw⟩ => ⟨w, fun i hi => force_resp N.K N.M _
    (ρ := extV N.M (resV N.M g σ) (w i)) (ρ' := extV N.M (resV N.M g' σ) (w i)) (fun n => match n with
    | 0 => (N.M.P.obj _).refl _
    | n + 1 => N.M.P.map_resp (σ n) e) (hw i hi)⟩
  stable := fun {_ _} {g} ⟨w, hw⟩ h => ⟨fun i => N.M.P.map h (w i), fun i hi =>
    force_resp N.K N.M _ (ext_resR T N g h σ (w i)) (force_stable N.K N.M _ h _ (hw i hi))⟩

theorem cov_tot {c : N.D.Ob} (σ : Nat → (N.M.P.obj c).car) (hφ : force N.K N.M c σ A.φ) :
    (k : Nat) → N.K.cov (TotS T N ρ k σ)
  | 0 => cov_mono N.K (N.K.top c) (fun _ g _ => ⟨resV N.M g σ, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩)
  | k + 1 => N.K.trans (cov_tot σ hφ k) (fun d g ⟨w, hw⟩ => by
    have hT := (ρ k).2.2.2.1 N d (resV N.M g σ) (force_stable N.K N.M A.φ g σ hφ)
    refine cov_mono N.K (exN_wit N.K N.M _ 1 _ hT) (fun e h ⟨ds, hl, f⟩ => ?_)
    match ds, hl with
    | [], hl => exact Nat.noConfusion hl
    | _ :: _ :: l, hl => exact Nat.noConfusion (Nat.succ.inj hl)
    | [y], _ =>
      refine ⟨pickV k (fun i => N.M.P.map h (w i)) y, fun i hi => ?_⟩
      match Nat.decLt i k with
      | isTrue h' =>
        rw [pick_lt _ y h']
        exact force_resp N.K N.M _ (ext_resR T N g h σ (w i)) (force_stable N.K N.M _ h _ (hw i h'))
      | isFalse h' =>
        have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt h')
        subst e
        rw [pick_eq]
        exact force_resp N.K N.M _ (ext_comp T N g h σ y) f)

end Tot

end Gt

end Found

#print axioms Found.Gt.fv_grK
#print axioms Found.Gt.force_grK
#print axioms Found.Gt.TotS
#print axioms Found.Gt.cov_tot
#print axioms Found.Gt.fv_gσ
#print axioms Found.Gt.pick_lt
#print axioms Found.Gt.pick_eq
#print axioms Found.Gt.ext_resR
#print axioms Found.Gt.ext_comp
