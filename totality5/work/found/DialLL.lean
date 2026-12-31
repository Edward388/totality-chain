/-
  T180, line Dialectica <-> linear logic. found/DialLL — de Paiva's
  Dialectica category Dial (found/Dialectica) is a model of intuitionistic
  linear logic:
  * tensor A ⊗ B = (U × V, X × Y, α ∧ β), unit I = (1, 1, True), a
    bifunctor (identities and composites preserved);
  * associator, unitors and symmetry are isomorphisms (both composites are
    identities), the symmetry is involutive;
  * closed: A ⊸ B = ((U → V) × (U → Y → X), U × Y, α(u, F u y) → β(f u, y)),
    and Hom(A ⊗ B, C) ≅ Hom(A, B ⊸ C), both round trips identities,
    natural in A; evaluation (A ⊸ B) ⊗ A → B;
  * additive conjunction A & B = (U × V, X ⊕ Y) is a cartesian product
    (projections, pairing, uniqueness);
  * the exponential !A = (U, U → X, α(u, φ u)) is a comonad (counit,
    comultiplication, the three comonad laws) and !A → !A ⊗ !A (copy) and
    !A → I (discard) exist — contraction and weakening for ! formulas.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Dialectica

namespace Found

namespace DialLL

open Dial

universe u

abbrev H (A B : Obj.{u}) : Type u := Hom A B

/-- equality of Dial morphisms (pointwise) -/
def E {A B : Obj.{u}} (h k : H A B) : Prop := Dial.{u}.heq h k

def cmp {A B C : Obj.{u}} (h : H A B) (k : H B C) : H A C := Dial.{u}.comp h k
def idh (A : Obj.{u}) : H A A := Dial.{u}.id A

/-! ## tensor and unit -/

def tens (A B : Obj.{u}) : Obj.{u} := ⟨A.U × B.U, A.X × B.X, fun p x => A.α p.1 x.1 ∧ B.α p.2 x.2⟩

def unit : Obj.{u} := ⟨PUnit, PUnit, fun _ _ => True⟩

def tmap {A A' B B' : Obj.{u}} (h : H A A') (k : H B B') : H (tens A B) (tens A' B') :=
  ⟨fun p => (h.f p.1, k.f p.2), fun p x => (h.F p.1 x.1, k.F p.2 x.2),
   fun p x c => ⟨h.cond p.1 x.1 c.1, k.cond p.2 x.2 c.2⟩⟩

theorem tmap_id (A B : Obj.{u}) : E (tmap (idh A) (idh B)) (idh (tens A B)) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem tmap_comp {A A' A'' B B' B'' : Obj.{u}} (h : H A A') (h' : H A' A'') (k : H B B') (k' : H B' B'') :
    E (tmap (cmp h h') (cmp k k')) (cmp (tmap h k) (tmap h' k')) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem tmap_resp {A A' B B' : Obj.{u}} {h h' : H A A'} {k k' : H B B'} (eh : E h h') (ek : E k k') :
    E (tmap h k) (tmap h' k') :=
  ⟨fun p => by
    show (h.f p.1, k.f p.2) = (h'.f p.1, k'.f p.2)
    rw [eh.1, ek.1],
   fun p x => by
    show (h.F p.1 x.1, k.F p.2 x.2) = (h'.F p.1 x.1, k'.F p.2 x.2)
    rw [eh.2, ek.2]⟩

/-! ## coherence isomorphisms -/

def assoc (A B C : Obj.{u}) : H (tens (tens A B) C) (tens A (tens B C)) :=
  ⟨fun p => (p.1.1, (p.1.2, p.2)), fun _ x => ((x.1, x.2.1), x.2.2), fun _ _ c => ⟨c.1.1, c.1.2, c.2⟩⟩

def assocInv (A B C : Obj.{u}) : H (tens A (tens B C)) (tens (tens A B) C) :=
  ⟨fun p => ((p.1, p.2.1), p.2.2), fun _ x => (x.1.1, (x.1.2, x.2)), fun _ _ c => ⟨⟨c.1, c.2.1⟩, c.2.2⟩⟩

theorem assoc_iso1 (A B C : Obj.{u}) : E (cmp (assoc A B C) (assocInv A B C)) (idh _) := ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem assoc_iso2 (A B C : Obj.{u}) : E (cmp (assocInv A B C) (assoc A B C)) (idh _) := ⟨fun _ => rfl, fun _ _ => rfl⟩

def lunit (A : Obj.{u}) : H (tens unit A) A := ⟨fun p => p.2, fun _ x => (PUnit.unit, x), fun _ _ c => c.2⟩
def lunitInv (A : Obj.{u}) : H A (tens unit A) := ⟨fun u => (PUnit.unit, u), fun _ x => x.2, fun _ _ c => ⟨trivial, c⟩⟩

theorem lunit_iso1 (A : Obj.{u}) : E (cmp (lunit A) (lunitInv A)) (idh _) := ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem lunit_iso2 (A : Obj.{u}) : E (cmp (lunitInv A) (lunit A)) (idh _) := ⟨fun _ => rfl, fun _ _ => rfl⟩

def runit (A : Obj.{u}) : H (tens A unit) A := ⟨fun p => p.1, fun _ x => (x, PUnit.unit), fun _ _ c => c.1⟩
def runitInv (A : Obj.{u}) : H A (tens A unit) := ⟨fun u => (u, PUnit.unit), fun _ x => x.1, fun _ _ c => ⟨c, trivial⟩⟩

theorem runit_iso1 (A : Obj.{u}) : E (cmp (runit A) (runitInv A)) (idh _) := ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem runit_iso2 (A : Obj.{u}) : E (cmp (runitInv A) (runit A)) (idh _) := ⟨fun _ => rfl, fun _ _ => rfl⟩

def swap (A B : Obj.{u}) : H (tens A B) (tens B A) :=
  ⟨fun p => (p.2, p.1), fun _ x => (x.2, x.1), fun _ _ c => ⟨c.2, c.1⟩⟩

theorem swap_invol (A B : Obj.{u}) : E (cmp (swap A B) (swap B A)) (idh _) := ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- the symmetry is natural -/
theorem swap_nat {A A' B B' : Obj.{u}} (h : H A A') (k : H B B') :
    E (cmp (tmap h k) (swap A' B')) (cmp (swap A B) (tmap k h)) := ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- the pentagon-free part of coherence: the triangle identity -/
theorem triangle (A B : Obj.{u}) :
    E (cmp (assoc A unit B) (tmap (idh A) (lunit B))) (tmap (runit A) (idh B)) := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem pentagon (A B C D : Obj.{u}) :
    E (cmp (cmp (tmap (assoc A B C) (idh D)) (assoc A (tens B C) D)) (tmap (idh A) (assoc B C D)))
      (cmp (assoc (tens A B) C D) (assoc A B (tens C D))) := ⟨fun _ => rfl, fun _ _ => rfl⟩

/-! ## closed structure -/

def lolli (A B : Obj.{u}) : Obj.{u} :=
  ⟨(A.U → B.U) × (A.U → B.X → A.X), A.U × B.X, fun g p => A.α p.1 (g.2 p.1 p.2) → B.α (g.1 p.1) p.2⟩

def curry {A B C : Obj.{u}} (h : H (tens A B) C) : H A (lolli B C) :=
  ⟨fun u => (fun v => h.f (u, v), fun v z => (h.F (u, v) z).2), fun u p => (h.F (u, p.1) p.2).1,
   fun u p a b => h.cond (u, p.1) p.2 ⟨a, b⟩⟩

def uncurry {A B C : Obj.{u}} (g : H A (lolli B C)) : H (tens A B) C :=
  ⟨fun p => (g.f p.1).1 p.2, fun p z => (g.F p.1 (p.2, z), (g.f p.1).2 p.2 z),
   fun p z c => g.cond p.1 (p.2, z) c.1 c.2⟩

theorem uncurry_curry {A B C : Obj.{u}} (h : H (tens A B) C) : E (uncurry (curry h)) h :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem curry_uncurry {A B C : Obj.{u}} (g : H A (lolli B C)) : E (curry (uncurry g)) g :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- naturality of currying in A -/
theorem curry_nat {A' A B C : Obj.{u}} (a : H A' A) (h : H (tens A B) C) :
    E (curry (cmp (tmap a (idh B)) h)) (cmp a (curry h)) := ⟨fun _ => rfl, fun _ _ => rfl⟩

def ev (A B : Obj.{u}) : H (tens (lolli A B) A) B := uncurry (idh (lolli A B))

/-- every morphism factors through evaluation -/
theorem ev_universal {A B C : Obj.{u}} (h : H (tens C A) B) : E (cmp (tmap (curry h) (idh A)) (ev A B)) h :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-! ## with (&): cartesian product -/

def wth (A B : Obj.{u}) : Obj.{u} :=
  ⟨A.U × B.U, A.X ⊕ B.X, fun p x => match x with | .inl a => A.α p.1 a | .inr b => B.α p.2 b⟩

def fst (A B : Obj.{u}) : H (wth A B) A := ⟨fun p => p.1, fun _ x => .inl x, fun _ _ c => c⟩
def snd (A B : Obj.{u}) : H (wth A B) B := ⟨fun p => p.2, fun _ x => .inr x, fun _ _ c => c⟩

def pairH {C A B : Obj.{u}} (h : H C A) (k : H C B) : H C (wth A B) :=
  ⟨fun w => (h.f w, k.f w), fun w x => match x with | .inl a => h.F w a | .inr b => k.F w b,
   fun w x c => match x, c with
     | .inl a, c => h.cond w a c
     | .inr b, c => k.cond w b c⟩

theorem fst_pair {C A B : Obj.{u}} (h : H C A) (k : H C B) : E (cmp (pairH h k) (fst A B)) h :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem snd_pair {C A B : Obj.{u}} (h : H C A) (k : H C B) : E (cmp (pairH h k) (snd A B)) k :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem pair_unique {C A B : Obj.{u}} (m : H C (wth A B)) :
    E (pairH (cmp m (fst A B)) (cmp m (snd A B))) m :=
  ⟨fun _ => rfl, fun _ x => match x with
    | .inl _ => rfl
    | .inr _ => rfl⟩

/-! ## the exponential ! (finite lists of counterexamples) -/

def All {X : Type u} (p : X → Prop) : List X → Prop
  | [] => True
  | x :: l => p x ∧ All p l

def app {X : Type u} : List X → List X → List X
  | [], m => m
  | x :: l, m => x :: app l m

theorem app_nil {X : Type u} : (l : List X) → app l [] = l
  | [] => rfl
  | x :: l => congrArg (List.cons x) (app_nil l)

theorem app_assoc {X : Type u} : (l m n : List X) → app (app l m) n = app l (app m n)
  | [], _, _ => rfl
  | x :: l, m, n => congrArg (List.cons x) (app_assoc l m n)

theorem all_app {X : Type u} (p : X → Prop) : (l m : List X) → All p (app l m) → All p l ∧ All p m
  | [], _, h => ⟨trivial, h⟩
  | _ :: l, m, h => match all_app p l m h.2 with
    | ⟨a, b⟩ => ⟨⟨h.1, a⟩, b⟩

def lmap {X Y : Type u} (g : X → Y) : List X → List Y
  | [] => []
  | x :: l => g x :: lmap g l

theorem all_map {X Y : Type u} (p : Y → Prop) (q : X → Prop) (g : X → Y) (hg : ∀ x, p (g x) → q x) :
    (l : List X) → All p (lmap g l) → All q l
  | [], _ => trivial
  | _ :: l, h => ⟨hg _ h.1, all_map p q g hg l h.2⟩

theorem lmap_id {X : Type u} : (l : List X) → lmap (fun x => x) l = l
  | [] => rfl
  | x :: l => congrArg (List.cons x) (lmap_id l)

theorem lmap_comp {X Y Z : Type u} (g : X → Y) (k : Y → Z) : (l : List X) → lmap k (lmap g l) = lmap (fun x => k (g x)) l
  | [] => rfl
  | x :: l => congrArg (List.cons (k (g x))) (lmap_comp g k l)

/-- !A = (U, U → X*, α(u, x) for every x in the list at u) -/
def bang (A : Obj.{u}) : Obj.{u} := ⟨A.U, A.U → List A.X, fun u φ => All (A.α u) (φ u)⟩

def bmap {A B : Obj.{u}} (h : H A B) : H (bang A) (bang B) :=
  ⟨h.f, fun _ ψ v => lmap (h.F v) (ψ (h.f v)), fun u _ c => all_map _ _ (h.F u) (h.cond u) _ c⟩

/-- equality of morphisms out of a ! object, pointwise in the list component -/
def EB {A B : Obj.{u}} (h k : H (bang A) B) : Prop := (∀ u, h.f u = k.f u) ∧ ∀ u y v, h.F u y v = k.F u y v

theorem bmap_id (A : Obj.{u}) : (∀ u, (bmap (idh A)).f u = u) ∧ ∀ u ψ v, (bmap (idh A)).F u ψ v = ψ v :=
  ⟨fun _ => rfl, fun _ ψ v => lmap_id (ψ v)⟩

theorem bmap_comp {A B C : Obj.{u}} (h : H A B) (k : H B C) :
    (∀ u, (bmap (cmp h k)).f u = (cmp (bmap h) (bmap k)).f u) ∧
    ∀ u ψ v, (bmap (cmp h k)).F u ψ v = (cmp (bmap h) (bmap k)).F u ψ v :=
  ⟨fun _ => rfl, fun _ ψ v => (lmap_comp (k.F (h.f v)) (h.F v) (ψ (k.f (h.f v)))).symm⟩

def counit (A : Obj.{u}) : H (bang A) A := ⟨fun u => u, fun _ x _ => [x], fun _ _ c => c.1⟩

def joinMap {U X : Type u} (v : U) : List (U → List X) → List X
  | [] => []
  | φ :: L => app (φ v) (joinMap v L)

theorem all_join {U X : Type u} (p : X → Prop) (v : U) :
    (L : List (U → List X)) → All p (joinMap v L) → All (fun φ => All p (φ v)) L
  | [], _ => trivial
  | φ :: L, h => match all_app p (φ v) (joinMap v L) h with
    | ⟨a, b⟩ => ⟨a, all_join p v L b⟩

theorem join_app {U X : Type u} (v : U) : (L M : List (U → List X)) →
    joinMap v (app L M) = app (joinMap v L) (joinMap v M)
  | [], _ => rfl
  | φ :: L, M => by
    show app (φ v) (joinMap v (app L M)) = app (app (φ v) (joinMap v L)) (joinMap v M)
    rw [join_app v L M, app_assoc]

def comult (A : Obj.{u}) : H (bang A) (bang (bang A)) :=
  ⟨fun u => u, fun _ Φ v => joinMap v (Φ v), fun u Φ c => all_join (A.α u) u (Φ u) c⟩

theorem comonad_left (A : Obj.{u}) : EB (cmp (comult A) (counit (bang A))) (idh (bang A)) :=
  ⟨fun _ => rfl, fun _ x v => app_nil (x v)⟩

theorem join_single {U X : Type u} (v : U) : (l : List X) → joinMap v (lmap (fun x (_ : U) => [x]) l) = l
  | [] => rfl
  | x :: l => congrArg (List.cons x) (join_single v l)

theorem comonad_right (A : Obj.{u}) : EB (cmp (comult A) (bmap (counit A))) (idh (bang A)) :=
  ⟨fun _ => rfl, fun _ x v => join_single v (x v)⟩

theorem join_join {U X : Type u} (v : U) : (L : List (U → List (U → List X))) →
    joinMap v (joinMap v L) = joinMap v (lmap (fun Φ (w : U) => joinMap w (Φ w)) L)
  | [] => rfl
  | Φ :: L => by
    show joinMap v (app (Φ v) (joinMap v L)) = app (joinMap v (Φ v)) (joinMap v (lmap (fun Φ (w : U) => joinMap w (Φ w)) L))
    rw [join_app, join_join v L]

theorem comonad_assoc (A : Obj.{u}) :
    (∀ u, (cmp (comult A) (comult (bang A))).f u = (cmp (comult A) (bmap (comult A))).f u) ∧
    ∀ u Ψ v, (cmp (comult A) (comult (bang A))).F u Ψ v = (cmp (comult A) (bmap (comult A))).F u Ψ v :=
  ⟨fun _ => rfl, fun _ Ψ v => join_join v (Ψ v)⟩

/-- contraction for ! formulas -/
def copy (A : Obj.{u}) : H (bang A) (tens (bang A) (bang A)) :=
  ⟨fun u => (u, u), fun _ x v => app (x.1 v) (x.2 v), fun u x c => all_app (A.α u) (x.1 u) (x.2 u) c⟩

/-- weakening for ! formulas -/
def discard (A : Obj.{u}) : H (bang A) unit := ⟨fun _ => PUnit.unit, fun _ _ _ => [], fun _ _ _ => trivial⟩

/-- dereliction then copying: both copies of !A are derelicted to A ⊗ A -/
theorem copy_counit (A : Obj.{u}) :
    (∀ u, (cmp (copy A) (tmap (counit A) (counit A))).f u = (u, u)) := fun _ => rfl

end DialLL

end Found

#print axioms Found.DialLL.tmap_id
#print axioms Found.DialLL.tmap_comp
#print axioms Found.DialLL.tmap_resp
#print axioms Found.DialLL.assoc_iso1
#print axioms Found.DialLL.assoc_iso2
#print axioms Found.DialLL.lunit_iso1
#print axioms Found.DialLL.lunit_iso2
#print axioms Found.DialLL.runit_iso1
#print axioms Found.DialLL.runit_iso2
#print axioms Found.DialLL.swap_invol
#print axioms Found.DialLL.swap_nat
#print axioms Found.DialLL.triangle
#print axioms Found.DialLL.pentagon
#print axioms Found.DialLL.uncurry_curry
#print axioms Found.DialLL.curry_uncurry
#print axioms Found.DialLL.curry_nat
#print axioms Found.DialLL.ev_universal
#print axioms Found.DialLL.fst_pair
#print axioms Found.DialLL.snd_pair
#print axioms Found.DialLL.pair_unique
#print axioms Found.DialLL.all_app
#print axioms Found.DialLL.all_map
#print axioms Found.DialLL.bmap_id
#print axioms Found.DialLL.bmap_comp
#print axioms Found.DialLL.all_join
#print axioms Found.DialLL.join_app
#print axioms Found.DialLL.comonad_left
#print axioms Found.DialLL.comonad_right
#print axioms Found.DialLL.comonad_assoc
#print axioms Found.DialLL.copy
#print axioms Found.DialLL.discard
#print axioms Found.DialLL.app_nil
#print axioms Found.DialLL.app_assoc
#print axioms Found.DialLL.lmap_id
#print axioms Found.DialLL.lmap_comp
#print axioms Found.DialLL.join_single
#print axioms Found.DialLL.join_join
#print axioms Found.DialLL.copy_counit
