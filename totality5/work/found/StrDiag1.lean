/-
  T193, string diagrams, part 1. found/StrDiag1 — the combinatorial
  Joyal–Street theorem, soundness half:
  * a monoidal signature (generators with lists of input and output wires);
    terms of the free strict monoidal category (identities, generators,
    composition, tensor) with their typing and the equational theory ≈
    (category laws, strict associativity and unit of ⊗, id ⊗ id = id,
    interchange);
  * string diagrams: lists of layers (wires on the left, one box, wires on
    the right), typed by their wires; the interchange move swaps two
    adjacent boxes lying side by side, and diagram equivalence is generated
    by these moves (the combinatorial form of planar deformation);
  * the diagram of a term; equal terms have equivalent diagrams.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace SD

abbrev Ob := List Nat

theorem app_assoc : (a b c : Ob) → (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc a b c)

theorem eqL (C L d R : Ob) : C ++ ((L ++ d) ++ R) = ((C ++ L) ++ d) ++ R := by
  rw [app_assoc (C ++ L) d R, app_assoc C L, app_assoc L d R]

theorem app_nil : (a : Ob) → a ++ [] = a
  | [] => rfl
  | x :: a => congrArg (List.cons x) (app_nil a)

structure Sig where
  G : Type
  dom : G → Ob
  cod : G → Ob

variable {S : Sig}

inductive Tm (S : Sig) where
  | id : Ob → Tm S
  | gen : S.G → Tm S
  | comp : Tm S → Tm S → Tm S
  | tens : Tm S → Tm S → Tm S

inductive Ty : Tm S → Ob → Ob → Prop where
  | id (A : Ob) : Ty (.id A) A A
  | gen (g : S.G) : Ty (.gen g) (S.dom g) (S.cod g)
  | comp {f g : Tm S} {A B C : Ob} : Ty f A B → Ty g B C → Ty (.comp f g) A C
  | tens {f g : Tm S} {A B C D : Ob} : Ty f A B → Ty g C D → Ty (.tens f g) (A ++ C) (B ++ D)

/-- the equational theory of free strict monoidal categories -/
inductive Eqv : Tm S → Tm S → Prop where
  | refl (t : Tm S) : Eqv t t
  | symm {t u : Tm S} : Eqv t u → Eqv u t
  | trans {t u v : Tm S} : Eqv t u → Eqv u v → Eqv t v
  | compC {f f' g g' : Tm S} : Eqv f f' → Eqv g g' → Eqv (.comp f g) (.comp f' g')
  | tensC {f f' g g' : Tm S} : Eqv f f' → Eqv g g' → Eqv (.tens f g) (.tens f' g')
  | idL {f : Tm S} {A B : Ob} : Ty f A B → Eqv (.comp (.id A) f) f
  | idR {f : Tm S} {A B : Ob} : Ty f A B → Eqv (.comp f (.id B)) f
  | assoc (f g h : Tm S) : Eqv (.comp (.comp f g) h) (.comp f (.comp g h))
  | tassoc (f g h : Tm S) : Eqv (.tens (.tens f g) h) (.tens f (.tens g h))
  | tunitL (f : Tm S) : Eqv (.tens (.id []) f) f
  | tunitR (f : Tm S) : Eqv (.tens f (.id [])) f
  | tid (A B : Ob) : Eqv (.tens (.id A) (.id B)) (.id (A ++ B))
  | inter {f f' g g' : Tm S} {A B C D E F : Ob} : Ty f A B → Ty f' B C → Ty g D E → Ty g' E F →
      Eqv (.comp (.tens f g) (.tens f' g')) (.tens (.comp f f') (.comp g g'))

def dom : Tm S → Ob
  | .id A => A
  | .gen g => S.dom g
  | .comp f _ => dom f
  | .tens f g => dom f ++ dom g

def cod : Tm S → Ob
  | .id A => A
  | .gen g => S.cod g
  | .comp _ g => cod g
  | .tens f g => cod f ++ cod g

theorem ty_dc {t : Tm S} {A B : Ob} (h : Ty t A B) : dom t = A ∧ cod t = B := by
  induction h with
  | id => exact ⟨rfl, rfl⟩
  | gen => exact ⟨rfl, rfl⟩
  | comp _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | tens _ _ ih1 ih2 =>
    show dom _ ++ dom _ = _ ∧ cod _ ++ cod _ = _
    rw [ih1.1, ih1.2, ih2.1, ih2.2]
    exact ⟨rfl, rfl⟩

theorem eqv_dc {t u : Tm S} (h : Eqv t u) : dom t = dom u ∧ cod t = cod u := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
  | compC _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | tensC _ _ ih1 ih2 =>
    show dom _ ++ dom _ = dom _ ++ dom _ ∧ cod _ ++ cod _ = cod _ ++ cod _
    rw [ih1.1, ih1.2, ih2.1, ih2.2]
    exact ⟨rfl, rfl⟩
  | idL h => exact ⟨(ty_dc h).1.symm, rfl⟩
  | idR h => exact ⟨rfl, (ty_dc h).2.symm⟩
  | assoc => exact ⟨rfl, rfl⟩
  | tassoc f g h => exact ⟨app_assoc _ _ _, app_assoc _ _ _⟩
  | tunitL => exact ⟨rfl, rfl⟩
  | tunitR f => exact ⟨app_nil _, app_nil _⟩
  | tid => exact ⟨rfl, rfl⟩
  | inter => exact ⟨rfl, rfl⟩

/-! ## string diagrams -/

/-- a layer: wires L, one box g, wires R -/
structure Ly (S : Sig) where
  L : Ob
  g : S.G
  R : Ob

/-- typing of diagrams by their wires -/
inductive DTy : List (Ly S) → Ob → Ob → Prop where
  | nil (A : Ob) : DTy [] A A
  | cons {L R : Ob} {g : S.G} {D : List (Ly S)} {A B : Ob} :
      A = L ++ S.dom g ++ R → DTy D (L ++ S.cod g ++ R) B → DTy (⟨L, g, R⟩ :: D) A B

/-- the interchange move: two boxes side by side (left box first) swap -/
inductive IStep : List (Ly S) → List (Ly S) → Prop where
  | here {X M Y R1 L2 L2' R1' : Ob} {g1 g2 : S.G} {Q : List (Ly S)}
      (e1 : R1 = M ++ S.dom g2 ++ Y) (e2 : L2 = X ++ S.cod g1 ++ M)
      (e3 : L2' = X ++ S.dom g1 ++ M) (e4 : R1' = M ++ S.cod g2 ++ Y) :
      IStep (⟨X, g1, R1⟩ :: ⟨L2, g2, Y⟩ :: Q) (⟨L2', g2, Y⟩ :: ⟨X, g1, R1'⟩ :: Q)
  | cons (l : Ly S) {D D' : List (Ly S)} : IStep D D' → IStep (l :: D) (l :: D')

/-- diagram equivalence: generated by interchange moves -/
inductive DEq : List (Ly S) → List (Ly S) → Prop where
  | refl (D : List (Ly S)) : DEq D D
  | step {D D' : List (Ly S)} : IStep D D' → DEq D D'
  | symm {D D' : List (Ly S)} : DEq D D' → DEq D' D
  | trans {D D' D'' : List (Ly S)} : DEq D D' → DEq D' D'' → DEq D D''

theorem deq_of_eq {D D' : List (Ly S)} (e : D = D') : DEq D D' := e ▸ .refl D

def wR (C : Ob) : List (Ly S) → List (Ly S)
  | [] => []
  | l :: D => ⟨l.L, l.g, l.R ++ C⟩ :: wR C D

def wL (B : Ob) : List (Ly S) → List (Ly S)
  | [] => []
  | l :: D => ⟨B ++ l.L, l.g, l.R⟩ :: wL B D

/-- the diagram of a term -/
def diag : Tm S → List (Ly S)
  | .id _ => []
  | .gen g => [⟨[], g, []⟩]
  | .comp f g => diag f ++ diag g
  | .tens f g => wR (dom g) (diag f) ++ wL (cod f) (diag g)

/-! ## list facts -/

theorem lapp_assoc : (a b c : List (Ly S)) → (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (lapp_assoc a b c)

theorem lapp_nil : (a : List (Ly S)) → a ++ [] = a
  | [] => rfl
  | x :: a => congrArg (List.cons x) (lapp_nil a)

theorem wR_app (C : Ob) : (D E : List (Ly S)) → wR C (D ++ E) = wR C D ++ wR C E
  | [], _ => rfl
  | _ :: D, E => congrArg (List.cons _) (wR_app C D E)

theorem wL_app (B : Ob) : (D E : List (Ly S)) → wL B (D ++ E) = wL B D ++ wL B E
  | [], _ => rfl
  | _ :: D, E => congrArg (List.cons _) (wL_app B D E)

theorem wR_wR (C C' : Ob) : (D : List (Ly S)) → wR C (wR C' D) = wR (C' ++ C) D
  | [] => rfl
  | l :: D => by
    show (⟨l.L, l.g, (l.R ++ C') ++ C⟩ : Ly S) :: wR C (wR C' D) = ⟨l.L, l.g, l.R ++ (C' ++ C)⟩ :: wR (C' ++ C) D
    rw [app_assoc, wR_wR C C' D]

theorem wL_wL (B B' : Ob) : (D : List (Ly S)) → wL B (wL B' D) = wL (B ++ B') D
  | [] => rfl
  | l :: D => by
    show (⟨B ++ (B' ++ l.L), l.g, l.R⟩ : Ly S) :: wL B (wL B' D) = ⟨(B ++ B') ++ l.L, l.g, l.R⟩ :: wL (B ++ B') D
    rw [app_assoc, wL_wL B B' D]

theorem wR_wL (B C : Ob) : (D : List (Ly S)) → wR C (wL B D) = wL B (wR C D)
  | [] => rfl
  | _ :: D => congrArg (List.cons _) (wR_wL B C D)

theorem wR_nil : (D : List (Ly S)) → wR [] D = D
  | [] => rfl
  | l :: D => by
    show (⟨l.L, l.g, l.R ++ []⟩ : Ly S) :: wR [] D = l :: D
    rw [app_nil, wR_nil D]

theorem wL_nil : (D : List (Ly S)) → wL [] D = D
  | [] => rfl
  | l :: D => congrArg (List.cons l) (wL_nil D)

/-! ## congruences of diagram equivalence -/

theorem istep_appR (E : List (Ly S)) {D D' : List (Ly S)} (h : IStep D D') : IStep (D ++ E) (D' ++ E) := by
  induction h with
  | here e1 e2 e3 e4 => exact .here e1 e2 e3 e4
  | cons l _ ih => exact .cons l ih

theorem deq_appR (E : List (Ly S)) {D D' : List (Ly S)} (h : DEq D D') : DEq (D ++ E) (D' ++ E) := by
  induction h with
  | refl => exact .refl _
  | step s => exact .step (istep_appR E s)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem deq_cons (l : Ly S) {D D' : List (Ly S)} (h : DEq D D') : DEq (l :: D) (l :: D') := by
  induction h with
  | refl => exact .refl _
  | step s => exact .step (.cons l s)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem deq_appL : (P : List (Ly S)) → {D D' : List (Ly S)} → DEq D D' → DEq (P ++ D) (P ++ D')
  | [], _, _, h => h
  | l :: P, _, _, h => deq_cons l (deq_appL P h)

theorem deq_app {D D' E E' : List (Ly S)} (h1 : DEq D D') (h2 : DEq E E') : DEq (D ++ E) (D' ++ E') :=
  .trans (deq_appR E h1) (deq_appL D' h2)

theorem istep_wR (C : Ob) {D D' : List (Ly S)} (h : IStep D D') : IStep (wR C D) (wR C D') := by
  induction h with
  | here e1 e2 e3 e4 =>
    exact .here (by rw [e1]; exact app_assoc _ _ _) e2 e3 (by rw [e4]; exact app_assoc _ _ _)
  | cons l _ ih => exact .cons _ ih

theorem istep_wL (B : Ob) {D D' : List (Ly S)} (h : IStep D D') : IStep (wL B D) (wL B D') := by
  induction h with
  | here e1 e2 e3 e4 =>
    exact .here (X := B ++ _) e1 (by rw [e2]; exact eqL _ _ _ _) (by rw [e3]; exact eqL _ _ _ _) e4
  | cons l _ ih => exact .cons _ ih

theorem deq_wR (C : Ob) {D D' : List (Ly S)} (h : DEq D D') : DEq (wR C D) (wR C D') := by
  induction h with
  | refl => exact .refl _
  | step s => exact .step (istep_wR C s)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem deq_wL (B : Ob) {D D' : List (Ly S)} (h : DEq D D') : DEq (wL B D) (wL B D') := by
  induction h with
  | refl => exact .refl _
  | step s => exact .step (istep_wL B s)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-! ## blocks side by side commute -/

/-- one left box moves before a block of right boxes -/
theorem one_left {X R' : Ob} (k : S.G) : {Dg : List (Ly S)} → {D E : Ob} → DTy Dg D E →
    DEq (wL (X ++ S.dom k ++ R') Dg ++ [⟨X, k, R' ++ E⟩]) ([⟨X, k, R' ++ D⟩] ++ wL (X ++ S.cod k ++ R') Dg)
  | _, _, _, .nil _ => .refl _
  | _, _, _, @DTy.cons _ L R h Dg' D E eD hrest =>
    have ih := one_left k hrest
    .trans (deq_cons ⟨(X ++ S.dom k ++ R') ++ L, h, R⟩ ih)
      (.symm (.step (.here (X := X) (M := R' ++ L) (Y := R)
        (by rw [eD]; exact eqL R' L _ R)
        (app_assoc (X ++ S.cod k) R' L)
        (app_assoc (X ++ S.dom k) R' L)
        (eqL R' L _ R))))

theorem block {Dg : List (Ly S)} {D E : Ob} (hg : DTy Dg D E) : {Dp : List (Ly S)} → {B C : Ob} → DTy Dp B C →
    DEq (wL B Dg ++ wR E Dp) (wR D Dp ++ wL C Dg)
  | _, _, _, .nil B => deq_of_eq (lapp_nil _)
  | _, _, _, @DTy.cons _ X R' k Dp' B C eB hrest => by
    subst eB
    have ih := block hg hrest
    show DEq (wL (X ++ S.dom k ++ R') Dg ++ (⟨X, k, R' ++ E⟩ :: wR E Dp'))
      (⟨X, k, R' ++ D⟩ :: (wR D Dp' ++ wL C Dg))
    have s1 : wL (X ++ S.dom k ++ R') Dg ++ (⟨X, k, R' ++ E⟩ :: wR E Dp') =
        (wL (X ++ S.dom k ++ R') Dg ++ [⟨X, k, R' ++ E⟩]) ++ wR E Dp' :=
      (lapp_assoc (wL (X ++ S.dom k ++ R') Dg) [⟨X, k, R' ++ E⟩] (wR E Dp')).symm
    rw [s1]
    exact .trans (deq_appR _ (one_left k hg)) (deq_cons _ ih)

/-! ## soundness: equal terms have equivalent diagrams -/

theorem diag_ty {t : Tm S} {A B : Ob} (h : Ty t A B) : DTy (diag t) A B := by
  induction h with
  | id A => exact .nil A
  | gen g => exact .cons (app_nil _).symm (by rw [app_nil]; exact .nil _)
  | comp _ _ ih1 ih2 => exact dty_app ih1 ih2
  | tens hf hg ih1 ih2 =>
    show DTy (wR (dom _) _ ++ wL (cod _) _) _ _
    rw [(ty_dc hg).1, (ty_dc hf).2]
    exact dty_app (dty_wR _ ih1) (dty_wL _ ih2)
where
  dty_app {D E : List (Ly S)} {A B C : Ob} (h1 : DTy D A B) (h2 : DTy E B C) : DTy (D ++ E) A C := by
    induction h1 with
    | nil => exact h2
    | cons e _ ih => exact .cons e (ih h2)
  dty_wR (C : Ob) : {D : List (Ly S)} → {A B : Ob} → DTy D A B → DTy (wR C D) (A ++ C) (B ++ C)
    | _, _, _, .nil _ => .nil _
    | _, _, _, @DTy.cons _ L R g _ _ _ e h => .cons (by rw [e]; exact app_assoc _ _ _) (by
        have ih := dty_wR C h
        rw [app_assoc (L ++ S.cod g) R C] at ih
        exact ih)
  dty_wL (C : Ob) : {D : List (Ly S)} → {A B : Ob} → DTy D A B → DTy (wL C D) (C ++ A) (C ++ B)
    | _, _, _, .nil _ => .nil _
    | _, _, _, @DTy.cons _ L R g _ _ _ e h => .cons (by rw [e]; exact eqL C L _ R) (by
        have ih := dty_wL C h
        rw [eqL C L (S.cod g) R] at ih
        exact ih)

theorem sound {t u : Tm S} (h : Eqv t u) : DEq (diag t) (diag u) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | compC _ _ ih1 ih2 => exact deq_app ih1 ih2
  | @tensC f f' g g' e1 e2 ih1 ih2 =>
    show DEq (wR (dom g) (diag f) ++ wL (cod f) (diag g)) (wR (dom g') (diag f') ++ wL (cod f') (diag g'))
    rw [(eqv_dc e2).1, (eqv_dc e1).2]
    exact deq_app (deq_wR _ ih1) (deq_wL _ ih2)
  | idL _ => exact .refl _
  | idR _ => exact deq_of_eq (lapp_nil _)
  | assoc f g h => exact deq_of_eq (lapp_assoc _ _ _)
  | tassoc f g h =>
    show DEq (wR (dom h) (wR (dom g) (diag f) ++ wL (cod f) (diag g)) ++ wL (cod f ++ cod g) (diag h))
      (wR (dom g ++ dom h) (diag f) ++ wL (cod f) (wR (dom h) (diag g) ++ wL (cod g) (diag h)))
    rw [wR_app, wR_wR, wR_wL, wL_app, wL_wL, lapp_assoc]
    exact .refl _
  | tunitL f =>
    show DEq ([] ++ wL [] (diag f)) (diag f)
    exact deq_of_eq (wL_nil _)
  | tunitR f =>
    show DEq (wR [] (diag f) ++ []) (diag f)
    rw [lapp_nil, wR_nil]
    exact .refl _
  | tid => exact .refl _
  | @inter f f' g g' A B C D E F hf hf' hg hg' =>
    show DEq ((wR (dom g) (diag f) ++ wL (cod f) (diag g)) ++ (wR (dom g') (diag f') ++ wL (cod f') (diag g')))
      (wR (dom g) (diag f ++ diag f') ++ wL (cod f') (diag g ++ diag g'))
    rw [(ty_dc hg).1, (ty_dc hf).2, (ty_dc hg').1, (ty_dc hf').2, wR_app, wL_app]
    rw [lapp_assoc, lapp_assoc]
    refine deq_appL _ ?_
    rw [← lapp_assoc, ← lapp_assoc (wR D (diag f')) (wL C (diag g)) _]
    exact deq_appR _ (block (diag_ty hg) (diag_ty hf'))

end SD

end Found

#print axioms Found.SD.app_assoc
#print axioms Found.SD.ty_dc
#print axioms Found.SD.eqv_dc
#print axioms Found.SD.deq_app
#print axioms Found.SD.deq_wR
#print axioms Found.SD.deq_wL
#print axioms Found.SD.one_left
#print axioms Found.SD.block
#print axioms Found.SD.diag_ty
#print axioms Found.SD.sound
#print axioms Found.SD.eqL
#print axioms Found.SD.app_nil
#print axioms Found.SD.deq_of_eq
#print axioms Found.SD.lapp_assoc
#print axioms Found.SD.lapp_nil
#print axioms Found.SD.wR_app
#print axioms Found.SD.wL_app
#print axioms Found.SD.wR_wR
#print axioms Found.SD.wL_wL
#print axioms Found.SD.wR_wL
#print axioms Found.SD.wR_nil
#print axioms Found.SD.wL_nil
#print axioms Found.SD.istep_appR
#print axioms Found.SD.deq_appR
#print axioms Found.SD.deq_cons
#print axioms Found.SD.deq_appL
#print axioms Found.SD.istep_wR
#print axioms Found.SD.istep_wL
