/-
  T96b, the effective topos, part 3. found/Eff3 — objects and morphisms of
  the realizability topos (tripos-to-topos construction):
  * an object is a type X with a realizability equality E(x, x'),
    symmetric and transitive (uniformly realized);
  * a morphism is a functional relation F(x, y): strict, relational,
    single-valued and total; two morphisms are equal when they entail each
    other;
  * identities (E itself) and composition (G ∘ F)(x, z) = ∃y (F(x, y) ∧ G(y, z))
    are morphisms.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Eff2

namespace Found

namespace Eff

variable {P : PCA}

/-! ## derived rules -/

theorem and_mono {Γ : Type} {φ φ' ψ ψ' : Γ → Pr P} (h1 : Ent φ φ') (h2 : Ent ψ ψ') : Ent (andP φ ψ) (andP φ' ψ') :=
  and_i (ent_trans (and_l φ ψ) h1) (ent_trans (and_r φ ψ) h2)

theorem and_comm' {Γ : Type} (φ ψ : Γ → Pr P) : Ent (andP φ ψ) (andP ψ φ) := and_i (and_r φ ψ) (and_l φ ψ)

theorem and_dup {Γ : Type} (φ : Γ → Pr P) : Ent φ (andP φ φ) := and_i (ent_refl φ) (ent_refl φ)

/-- from φ ∧ ψ ⊢ χ and an entailment into φ and into ψ -/
theorem ent_and2 {Γ : Type} {α φ ψ χ : Γ → Pr P} (h1 : Ent α φ) (h2 : Ent α ψ) (h : Ent (andP φ ψ) χ) : Ent α χ :=
  ent_trans (and_i h1 h2) h

/-! ## objects -/

structure Obj (P : PCA) where
  X : Type
  E : X → X → Pr P
  sym : Ent (fun p : X × X => E p.1 p.2) (fun p => E p.2 p.1)
  tr : Ent (andP (fun p : X × X × X => E p.1 p.2.1) (fun p => E p.2.1 p.2.2)) (fun p => E p.1 p.2.2)

section O

variable (A : Obj P)

theorem sym' {Γ : Type} (f g : Γ → A.X) : Ent (fun γ => A.E (f γ) (g γ)) (fun γ => A.E (g γ) (f γ)) :=
  ent_re (fun γ => (f γ, g γ)) A.sym

theorem tr' {Γ : Type} (f g h : Γ → A.X) :
    Ent (andP (fun γ => A.E (f γ) (g γ)) (fun γ => A.E (g γ) (h γ))) (fun γ => A.E (f γ) (h γ)) :=
  ent_re (fun γ => (f γ, g γ, h γ)) A.tr

/-- E(x, y) ⊢ E(x, x) -/
theorem refl_l {Γ : Type} (f g : Γ → A.X) : Ent (fun γ => A.E (f γ) (g γ)) (fun γ => A.E (f γ) (f γ)) :=
  ent_and2 (ent_refl _) (sym' A f g) (tr' A f g f)

/-- E(x, y) ⊢ E(y, y) -/
theorem refl_r {Γ : Type} (f g : Γ → A.X) : Ent (fun γ => A.E (f γ) (g γ)) (fun γ => A.E (g γ) (g γ)) :=
  ent_trans (sym' A f g) (refl_l A g f)

end O

/-! ## morphisms: functional relations -/

structure Fn (A B : Obj P) where
  F : A.X → B.X → Pr P
  st : Ent (fun p : A.X × B.X => F p.1 p.2) (andP (fun p => A.E p.1 p.1) (fun p => B.E p.2 p.2))
  rel : Ent (andP (fun p : (A.X × A.X) × (B.X × B.X) => A.E p.1.1 p.1.2)
      (andP (fun p => F p.1.1 p.2.1) (fun p => B.E p.2.1 p.2.2))) (fun p => F p.1.2 p.2.2)
  sv : Ent (andP (fun p : A.X × B.X × B.X => F p.1 p.2.1) (fun p => F p.1 p.2.2)) (fun p => B.E p.2.1 p.2.2)
  tot : Ent (fun x : A.X => A.E x x) (exP (fun p : A.X × B.X => F p.1 p.2))

/-- equality of morphisms -/
def FEq {A B : Obj P} (F G : Fn A B) : Prop :=
  Ent (fun p : A.X × B.X => F.F p.1 p.2) (fun p => G.F p.1 p.2) ∧
  Ent (fun p : A.X × B.X => G.F p.1 p.2) (fun p => F.F p.1 p.2)

theorem feq_refl {A B : Obj P} (F : Fn A B) : FEq F F := ⟨ent_refl _, ent_refl _⟩
theorem feq_symm {A B : Obj P} {F G : Fn A B} (h : FEq F G) : FEq G F := ⟨h.2, h.1⟩
theorem feq_trans {A B : Obj P} {F G H : Fn A B} (h1 : FEq F G) (h2 : FEq G H) : FEq F H :=
  ⟨ent_trans h1.1 h2.1, ent_trans h2.2 h1.2⟩

/-- the identity -/
def idF (A : Obj P) : Fn A A where
  F := A.E
  st := and_i (refl_l A (fun p : A.X × A.X => p.1) (fun p => p.2)) (refl_r A (fun p : A.X × A.X => p.1) (fun p => p.2))
  rel :=
    -- E(x, x') ∧ E(x, y) ∧ E(y, y') ⊢ E(x', y')
    ent_and2 (ent_trans (and_l _ _) (sym' A (fun p : (A.X × A.X) × (A.X × A.X) => p.1.1) (fun p => p.1.2)))
      (ent_trans (and_r _ _) (tr' A (fun p : (A.X × A.X) × (A.X × A.X) => p.1.1) (fun p => p.2.1) (fun p => p.2.2)))
      (tr' A (fun p : (A.X × A.X) × (A.X × A.X) => p.1.2) (fun p => p.1.1) (fun p => p.2.2))
  sv := ent_and2 (ent_trans (and_l _ _) (sym' A (fun p : A.X × A.X × A.X => p.1) (fun p => p.2.1)))
      (and_r _ _) (tr' A (fun p : A.X × A.X × A.X => p.2.1) (fun p => p.1) (fun p => p.2.2))
  tot := ex_intro (fun x => x) (ent_refl _)

/-! ## structural entailments (identity realizer) -/

theorem ent_of {Γ : Type} {φ ψ : Γ → Pr P} (h : ∀ γ a, φ γ a → ψ γ a) : Ent φ ψ :=
  match ent_refl φ with
  | ⟨i, hi⟩ => ⟨i, fun γ a ha => match hi γ a ha with
    | ⟨b, hb, hφ⟩ => ⟨b, hb, h γ b hφ⟩⟩

/-- composition of functional relations -/
def compR {A B C : Obj P} (F : Fn A B) (G : Fn B C) (x : A.X) (z : C.X) : Pr P :=
  fun c => ∃ y, andP (fun _ : Unit => F.F x y) (fun _ => G.F y z) () c

/-- the body of the composite, over ((x, z), y) -/
def compB {A B C : Obj P} (F : Fn A B) (G : Fn B C) : (A.X × C.X) × B.X → Pr P :=
  andP (fun q => F.F q.1.1 q.2) (fun q => G.F q.2 q.1.2)

theorem compR_ex {A B C : Obj P} (F : Fn A B) (G : Fn B C) :
    Ent (fun p : A.X × C.X => compR F G p.1 p.2) (exP (compB F G)) := ent_of (fun _ _ h => h)

theorem ex_compR {A B C : Obj P} (F : Fn A B) (G : Fn B C) :
    Ent (exP (compB F G)) (fun p : A.X × C.X => compR F G p.1 p.2) := ent_of (fun _ _ h => h)

/-- the composite of functional relations is functional -/
def compF {A B C : Obj P} (F : Fn A B) (G : Fn B C) : Fn A C where
  F := compR F G
  st := ent_trans (compR_ex F G) (ex_elim (and_mono
      (ent_trans (ent_re (fun q : (A.X × C.X) × B.X => (q.1.1, q.2)) F.st) (and_l _ _))
      (ent_trans (ent_re (fun q : (A.X × C.X) × B.X => (q.2, q.1.2)) G.st) (and_r _ _))))
  rel := by
    let L : ((A.X × A.X) × (C.X × C.X)) × B.X → Pr P :=
      andP (fun q => A.E q.1.1.1 q.1.1.2)
        (andP (andP (fun q => F.F q.1.1.1 q.2) (fun q => G.F q.2 q.1.2.1)) (fun q => C.E q.1.2.1 q.1.2.2))
    have pull : Ent (andP (fun p : (A.X × A.X) × (C.X × C.X) => A.E p.1.1 p.1.2)
        (andP (fun p => compR F G p.1.1 p.2.1) (fun p => C.E p.2.1 p.2.2))) (exP L) :=
      ent_of (fun _ c ⟨a, d, hc, ha, ⟨e, b, hd, ⟨y, hy⟩, hb⟩⟩ => ⟨y, a, d, hc, ha, e, b, hd, hy, hb⟩)
    have exx : Ent L (fun q => A.E q.1.1.1 q.1.1.2) := and_l _ _
    have fxy : Ent L (fun q => F.F q.1.1.1 q.2) := ent_trans (and_r _ _) (ent_trans (and_l _ _) (and_l _ _))
    have gyz : Ent L (fun q => G.F q.2 q.1.2.1) := ent_trans (and_r _ _) (ent_trans (and_l _ _) (and_r _ _))
    have ezz : Ent L (fun q => C.E q.1.2.1 q.1.2.2) := ent_trans (and_r _ _) (and_r _ _)
    have eyy : Ent L (fun q => B.E q.2 q.2) :=
      ent_trans fxy (ent_trans (ent_re (fun q : ((A.X × A.X) × (C.X × C.X)) × B.X => (q.1.1.1, q.2)) F.st) (and_r _ _))
    have fx'y : Ent L (fun q => F.F q.1.1.2 q.2) := ent_and2 exx (and_i fxy eyy)
      (ent_re (fun q : ((A.X × A.X) × (C.X × C.X)) × B.X => ((q.1.1.1, q.1.1.2), (q.2, q.2))) F.rel)
    have gyz' : Ent L (fun q => G.F q.2 q.1.2.2) := ent_and2 eyy (and_i gyz ezz)
      (ent_re (fun q : ((A.X × A.X) × (C.X × C.X)) × B.X => ((q.2, q.2), (q.1.2.1, q.1.2.2))) G.rel)
    exact ent_trans pull (ex_elim (ent_trans (and_i fx'y gyz')
      (ent_of (fun q _ h => ⟨q.2, h⟩))))
  sv := by
    let L : (A.X × C.X × C.X) × (B.X × B.X) → Pr P :=
      andP (andP (fun q => F.F q.1.1 q.2.1) (fun q => G.F q.2.1 q.1.2.1))
        (andP (fun q => F.F q.1.1 q.2.2) (fun q => G.F q.2.2 q.1.2.2))
    have pull : Ent (andP (fun p : A.X × C.X × C.X => compR F G p.1 p.2.1) (fun p => compR F G p.1 p.2.2))
        (exP L) :=
      ent_of (fun _ c ⟨a, b, hc, ⟨y, ha⟩, ⟨y', hb⟩⟩ => ⟨(y, y'), a, b, hc, ha, hb⟩)
    have fxy : Ent L (fun q => F.F q.1.1 q.2.1) := ent_trans (and_l _ _) (and_l _ _)
    have gyz : Ent L (fun q => G.F q.2.1 q.1.2.1) := ent_trans (and_l _ _) (and_r _ _)
    have fxy' : Ent L (fun q => F.F q.1.1 q.2.2) := ent_trans (and_r _ _) (and_l _ _)
    have gyz' : Ent L (fun q => G.F q.2.2 q.1.2.2) := ent_trans (and_r _ _) (and_r _ _)
    have eyy' : Ent L (fun q => B.E q.2.1 q.2.2) := ent_and2 fxy fxy'
      (ent_re (fun q : (A.X × C.X × C.X) × (B.X × B.X) => (q.1.1, q.2.1, q.2.2)) F.sv)
    have ezz : Ent L (fun q => C.E q.1.2.1 q.1.2.1) :=
      ent_trans gyz (ent_trans (ent_re (fun q : (A.X × C.X × C.X) × (B.X × B.X) => (q.2.1, q.1.2.1)) G.st) (and_r _ _))
    have gy'z : Ent L (fun q => G.F q.2.2 q.1.2.1) := ent_and2 eyy' (and_i gyz ezz)
      (ent_re (fun q : (A.X × C.X × C.X) × (B.X × B.X) => ((q.2.1, q.2.2), (q.1.2.1, q.1.2.1))) G.rel)
    exact ent_trans pull (ex_elim (ent_and2 gy'z gyz'
      (ent_re (fun q : (A.X × C.X × C.X) × (B.X × B.X) => (q.2.2, q.1.2.1, q.1.2.2)) G.sv)))
  tot := ent_trans F.tot (ex_elim (ent_trans
      (and_i (ent_refl (fun q : A.X × B.X => F.F q.1 q.2))
        (ent_trans (ent_trans (ent_re (fun q : A.X × B.X => q) F.st) (and_r _ _))
          (ent_re (fun q : A.X × B.X => q.2) G.tot)))
      (ent_of (fun q _ ⟨a, b, hc, ha, ⟨z, hb⟩⟩ => ⟨z, q.2, a, b, hc, ha, hb⟩))))

end Eff

end Found


#print axioms Found.Eff.and_mono
#print axioms Found.Eff.refl_l
#print axioms Found.Eff.refl_r
#print axioms Found.Eff.idF
#print axioms Found.Eff.compF
#print axioms Found.Eff.and_comm'
#print axioms Found.Eff.and_dup
#print axioms Found.Eff.ent_and2
#print axioms Found.Eff.sym'
#print axioms Found.Eff.tr'
#print axioms Found.Eff.feq_refl
#print axioms Found.Eff.feq_symm
#print axioms Found.Eff.feq_trans
#print axioms Found.Eff.ent_of
#print axioms Found.Eff.compR_ex
#print axioms Found.Eff.ex_compR
