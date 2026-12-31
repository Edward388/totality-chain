/-
  T194 (classifying topos), part 6. found/Gt6 — (single-sorted, relational;
  many sorts reduce to unary sort predicates) geometric logic and its
  Kripke–Joyal semantics in presheaves on a site:
  * formulas: relation atoms, equality, ⊤, ∧, countable disjunctions (over
    ℕ, so that formulas form a small type), ∃ (de Bruijn variables);
  * a structure: a presheaf of setoids and, for each relation symbol, a
    predicate on lists of elements at each stage, stable under restriction
    and respecting the setoid;
  * forcing c ⊩ φ[ρ]: atoms, equality and ∧ pointwise, ⋁ and ∃ locally on
    a covering sieve. Forcing respects the setoid and is stable under
    restriction.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt5

namespace Found

namespace Gt

open Sh

inductive GFm : Type where
  | atom (R : Nat) (l : List Nat) : GFm
  | eq (i j : Nat) : GFm
  | top : GFm
  | conj : GFm → GFm → GFm
  | sup : (Nat → GFm) → GFm
  | ex : GFm → GFm

variable {C : ECat.{0, 0}} (J : GTop C)

def lmapG {X Y : Type} (f : X → Y) : List X → List Y
  | [] => []
  | x :: l => f x :: lmapG f l

/-- pointwise equivalence of lists -/
def LEq (P : Psh.{0, 0, 0} C) (c : C.Ob) : List (P.obj c).car → List (P.obj c).car → Prop
  | [], [] => True
  | x :: l, y :: l' => (P.obj c).eqv x y ∧ LEq P c l l'
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- a structure in presheaves -/
structure GStr where
  P : Psh.{0, 0, 0} C
  rel : Nat → (c : C.Ob) → List (P.obj c).car → Prop
  rel_resp : ∀ R c (l l' : List (P.obj c).car), LEq P c l l' → rel R c l → rel R c l'
  rel_stable : ∀ R {c d} (f : C.Hom d c) (l : List (P.obj c).car), rel R c l → rel R d (lmapG (P.map f) l)

variable (M : @GStr C)

def resV {c d : C.Ob} (f : C.Hom d c) (ρ : Nat → (M.P.obj c).car) : Nat → (M.P.obj d).car := fun n => M.P.map f (ρ n)

def extV {c : C.Ob} (ρ : Nat → (M.P.obj c).car) (a : (M.P.obj c).car) : Nat → (M.P.obj c).car
  | 0 => a
  | n + 1 => ρ n

/-- Kripke–Joyal forcing -/
def force : (c : C.Ob) → (Nat → (M.P.obj c).car) → GFm → Prop
  | c, ρ, .atom R l => M.rel R c (lmapG ρ l)
  | c, ρ, .eq i j => (M.P.obj c).eqv (ρ i) (ρ j)
  | _, _, .top => True
  | c, ρ, .conj a b => force c ρ a ∧ force c ρ b
  | c, ρ, .sup φ => ∃ S : Sieve C c, J.cov S ∧ ∀ d (f : C.Hom d c), S.S f → ∃ i, force d (resV M f ρ) (φ i)
  | c, ρ, .ex φ => ∃ S : Sieve C c, J.cov S ∧ ∀ d (f : C.Hom d c), S.S f → ∃ a, force d (extV M (resV M f ρ) a) φ

theorem leq_map {c : C.Ob} {ρ ρ' : Nat → (M.P.obj c).car} (h : ∀ n, (M.P.obj c).eqv (ρ n) (ρ' n)) :
    (l : List Nat) → LEq M.P c (lmapG ρ l) (lmapG ρ' l)
  | [] => trivial
  | n :: l => ⟨h n, leq_map h l⟩

theorem extV_eqv {c : C.Ob} {ρ ρ' : Nat → (M.P.obj c).car} (h : ∀ n, (M.P.obj c).eqv (ρ n) (ρ' n))
    (a : (M.P.obj c).car) : ∀ n, (M.P.obj c).eqv (extV M ρ a n) (extV M ρ' a n)
  | 0 => (M.P.obj c).refl a
  | n + 1 => h n

/-- forcing respects the setoid -/
theorem force_resp : (φ : GFm) → {c : C.Ob} → {ρ ρ' : Nat → (M.P.obj c).car} →
    (∀ n, (M.P.obj c).eqv (ρ n) (ρ' n)) → force J M c ρ φ → force J M c ρ' φ
  | .atom R l, c, _, _, h, f => M.rel_resp R c _ _ (leq_map M h l) f
  | .eq i j, c, _, _, h, f => (M.P.obj c).trans ((M.P.obj c).symm (h i)) ((M.P.obj c).trans f (h j))
  | .top, _, _, _, _, f => f
  | .conj a b, _, _, _, h, f => ⟨force_resp a h f.1, force_resp b h f.2⟩
  | .sup φ, _, _, _, h, ⟨S, hS, g⟩ => ⟨S, hS, fun d f hf => match g d f hf with
      | ⟨i, fi⟩ => ⟨i, force_resp (φ i) (fun n => M.P.map_eqv f (h n)) fi⟩⟩
  | .ex φ, _, _, _, h, ⟨S, hS, g⟩ => ⟨S, hS, fun d f hf => match g d f hf with
      | ⟨a, fa⟩ => ⟨a, force_resp φ (extV_eqv M (fun n => M.P.map_eqv f (h n)) a) fa⟩⟩

theorem lmapG_comp {X Y Z : Type} (f : X → Y) (g : Y → Z) : (l : List X) → lmapG g (lmapG f l) = lmapG (fun x => g (f x)) l
  | [] => rfl
  | x :: l => congrArg (List.cons (g (f x))) (lmapG_comp f g l)

theorem res_comp {c d e : C.Ob} (f : C.Hom d c) (g : C.Hom e d) (ρ : Nat → (M.P.obj c).car) :
    ∀ n, (M.P.obj e).eqv (resV M g (resV M f ρ) n) (resV M (C.comp g f) ρ n) :=
  fun n => (M.P.obj e).symm (M.P.map_comp g f (ρ n))

theorem ext_res {c d : C.Ob} (f : C.Hom d c) (ρ : Nat → (M.P.obj c).car) (a : (M.P.obj c).car) :
    ∀ n, (M.P.obj d).eqv (resV M f (extV M ρ a) n) (extV M (resV M f ρ) (M.P.map f a) n)
  | 0 => (M.P.obj d).refl _
  | _ + 1 => (M.P.obj d).refl _

/-- forcing is stable under restriction -/
theorem force_stable : (φ : GFm) → {c d : C.Ob} → (f : C.Hom d c) → (ρ : Nat → (M.P.obj c).car) →
    force J M c ρ φ → force J M d (resV M f ρ) φ
  | .atom R l, _, _, f, ρ, h => by
    have h' := M.rel_stable R f _ h
    rw [lmapG_comp] at h'
    exact h'
  | .eq _ _, _, _, f, _, h => M.P.map_eqv f h
  | .top, _, _, _, _, h => h
  | .conj a b, _, _, f, ρ, h => ⟨force_stable a f ρ h.1, force_stable b f ρ h.2⟩
  | .sup φ, _, _, f, ρ, ⟨S, hS, g⟩ => ⟨pullS f S, J.pull f hS, fun e k hk => match g e (C.comp k f) hk with
      | ⟨i, fi⟩ => ⟨i, force_resp J M (φ i) (fun n => (M.P.obj e).symm (res_comp M f k ρ n)) fi⟩⟩
  | .ex φ, _, _, f, ρ, ⟨S, hS, g⟩ => ⟨pullS f S, J.pull f hS, fun e k hk => match g e (C.comp k f) hk with
      | ⟨a, fa⟩ => ⟨a, force_resp J M φ (extV_eqv M (fun n => (M.P.obj e).symm (res_comp M f k ρ n)) a) fa⟩⟩

end Gt

end Found

#print axioms Found.Gt.LEq
#print axioms Found.Gt.force
#print axioms Found.Gt.force_resp
#print axioms Found.Gt.force_stable
#print axioms Found.Gt.leq_map
#print axioms Found.Gt.extV_eqv
#print axioms Found.Gt.lmapG_comp
#print axioms Found.Gt.res_comp
#print axioms Found.Gt.ext_res
