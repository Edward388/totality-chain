/-
  T194 (classifying topos), part 41. found/Gt41 — the truth lemma for the
  universal model, first cases. Sem k A ρ φ: in every sheaf model, values
  of the k elements ρ over A satisfy φ. Forcing in the universal model is
  Sem for atomic formulas, equalities, ⊤ and conjunctions.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt40

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

/-- semantic truth of φ for k elements over A -/
def Sem (k : Nat) (A : SObj) (ρ : Nat → (SynCat T).Hom A U1) (φ : GFm) : Prop :=
  ∀ (N : SModel T) c (σ : Nat → (N.M.P.obj c).car) (v : Nat → (N.M.P.obj c).car), force N.K N.M c σ A.φ →
    (∀ i, i < k → force N.K N.M c (extV N.M σ (v i)) (ρ i).1) → force N.K N.M c v φ

theorem lr_map (N : SModel T) {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) {c : N.D.Ob}
    (σ v : Nat → (N.M.P.obj c).car) (hv : ∀ i, i < k → force N.K N.M c (extV N.M σ (v i)) (ρ i).1) :
    (l : List Nat) → AllLtG k l → LR T N σ (lmapG ρ l) (lmapG v l)
  | [], _ => trivial
  | j :: l, ⟨hj, hl⟩ => ⟨hv j hj, lr_map N ρ k σ v hv l hl⟩

theorem leq_of_lr (N : SModel T) {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) {c : N.D.Ob}
    (τ w : Nat → (N.M.P.obj c).car) (hw : ∀ i, i < k → force N.K N.M c (extV N.M τ (w i)) (ρ i).1) :
    (l : List Nat) → AllLtG k l → (vs : List (N.M.P.obj c).car) → LR T N τ (lmapG ρ l) vs →
      LEq N.M.P c (lmapG w l) vs
  | [], _, [], _ => trivial
  | j :: l, ⟨hj, hl⟩, v :: vs, ⟨h1, h2⟩ =>
    ⟨(ρ j).2.2.2.2 N c τ [w j] [v] rfl rfl (hw j hj) h1 0 (Nat.zero_lt_one), leq_of_lr N ρ k τ w hw l hl vs h2⟩
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim

variable (K : CP.Classical')

theorem tl_atom (k : Nat) (R : Nat) (l : List Nat) (hl : AllLtG k l) (A : SObj) (ρ : Nat → (SynCat T).Hom A U1) :
    force (JTc T K) (UStr T) A ρ (.atom R l) ↔ Sem T k A ρ (.atom R l) := by
  constructor
  · intro h N c σ v hφ hv
    exact h N c σ (lmapG v l) hφ (lr_map T N ρ k σ v hv l hl)
  · intro h N c σ vs hφ hr
    refine N.closed.rel_loc R c vs _ (cov_tot T N ρ σ hφ k) (fun d g ⟨w, hw⟩ => ?_)
    exact N.M.rel_resp R d _ _ (leq_of_lr T N ρ k (resV N.M g σ) w hw l hl _ (lr_res T N g σ _ vs hr))
      (h N d (resV N.M g σ) w (force_stable N.K N.M A.φ g σ hφ) hw)

theorem tl_eq_dir (k i j : Nat) (hi : i < k) (hj : j < k) (A : SObj) (ρ : Nat → (SynCat T).Hom A U1)
    (h : Sem T k A ρ (.eq i j)) (N : SModel T) {c : N.D.Ob} (σ : Nat → (N.M.P.obj c).car) (y : (N.M.P.obj c).car)
    (fi : force N.K N.M c (extV N.M σ y) (ρ i).1) : force N.K N.M c (extV N.M σ y) (ρ j).1 := by
  have hφ := ((ρ i).2.2.1 N c σ [y] rfl fi).1
  refine force_local N.K N.M N.closed _ _ _ (cov_tot T N ρ σ hφ k) (fun d g ⟨w, hw⟩ => ?_)
  have e : (N.M.P.obj d).eqv (w i) (w j) := h N d (resV N.M g σ) w (force_stable N.K N.M A.φ g σ hφ) hw
  have fi' := force_resp N.K N.M _ (ext_res N.M g σ y) (force_stable N.K N.M _ g _ fi)
  have ey : (N.M.P.obj d).eqv (N.M.P.map g y) (w i) :=
    (ρ i).2.2.2.2 N d (resV N.M g σ) [N.M.P.map g y] [w i] rfl rfl fi' (hw i hi) 0 (Nat.zero_lt_one)
  refine force_resp N.K N.M _ (fun n => (N.M.P.obj d).symm (ext_res N.M g σ y n)) ?_
  exact force_resp N.K N.M _ (ρ := extV N.M (resV N.M g σ) (w j))
    (ρ' := extV N.M (resV N.M g σ) (N.M.P.map g y)) (fun n => match n with
    | 0 => (N.M.P.obj d).symm ((N.M.P.obj d).trans ey e)
    | _ + 1 => (N.M.P.obj d).refl _) (hw j hj)

theorem tl_eq (k i j : Nat) (hi : i < k) (hj : j < k) (A : SObj) (ρ : Nat → (SynCat T).Hom A U1) :
    force (JTc T K) (UStr T) A ρ (.eq i j) ↔ Sem T k A ρ (.eq i j) := by
  constructor
  · intro h N c σ v _ hv
    have fj : force N.K N.M c (extV N.M σ (v i)) (ρ j).1 := (h N c σ [v i] rfl).1 (hv i hi)
    exact (ρ j).2.2.2.2 N c σ [v i] [v j] rfl rfl fj (hv j hj) 0 (Nat.zero_lt_one)
  · intro h N c σ ys hl
    match ys, hl with
    | [y], _ =>
      have h' : Sem T k A ρ (.eq j i) := fun N c σ v hφ hv => (N.M.P.obj c).symm (h N c σ v hφ hv)
      exact ⟨tl_eq_dir T k i j hi hj A ρ h N σ y, tl_eq_dir T k j i hj hi A ρ h' N σ y⟩
    | [], hl => exact Nat.noConfusion hl
    | _ :: _ :: _, hl => exact Nat.noConfusion (Nat.succ.inj hl)

theorem tl_top (k : Nat) (A : SObj) (ρ : Nat → (SynCat T).Hom A U1) :
    force (JTc T K) (UStr T) A ρ .top ↔ Sem T k A ρ .top :=
  ⟨fun _ _ _ _ _ _ _ => trivial, fun _ => trivial⟩

theorem tl_conj (k : Nat) (a b : GFm) (A : SObj) (ρ : Nat → (SynCat T).Hom A U1)
    (ha : force (JTc T K) (UStr T) A ρ a ↔ Sem T k A ρ a) (hb : force (JTc T K) (UStr T) A ρ b ↔ Sem T k A ρ b) :
    force (JTc T K) (UStr T) A ρ (.conj a b) ↔ Sem T k A ρ (.conj a b) :=
  ⟨fun ⟨h1, h2⟩ N c σ v hφ hv => ⟨ha.1 h1 N c σ v hφ hv, hb.1 h2 N c σ v hφ hv⟩,
   fun h => ⟨ha.2 (fun N c σ v hφ hv => (h N c σ v hφ hv).1), hb.2 (fun N c σ v hφ hv => (h N c σ v hφ hv).2)⟩⟩

end Gt

end Found

#print axioms Found.Gt.tl_atom
#print axioms Found.Gt.tl_eq
#print axioms Found.Gt.tl_top
#print axioms Found.Gt.tl_conj
#print axioms Found.Gt.lr_map
#print axioms Found.Gt.leq_of_lr
#print axioms Found.Gt.tl_eq_dir
