/-
  T73. found/HigherOrder — quantifiers as adjoints (Lawvere), in the setoid
  topos.

  * For a map f : X → Y of setoids: reindexing f* on Sub(Y) = Pred Y has a
    left adjoint ∃_f and a right adjoint ∀_f:  ∃_f ⊣ f* ⊣ ∀_f.
  * Frobenius reciprocity ∃_f (φ ∧ f* ψ) = ∃_f φ ∧ ψ, and Beck–Chevalley
    for product projections.
  * Equality is ∃ along the diagonal: ∃_Δ ⊤ = the setoid relation.
  * Higher order: predicates on X are the points of the power object
    P X = X ⇒ Ω (T63), and quantifying over P X is ∀/∃ along the
    projection P X × Z → Z; first order = the same with X a base sort.

  Lean 4 core only, hand-written proofs, no axioms.

  CIC dependence: higher-order quantification = impredicative Prop (P X = X ⇒ Prop).
-/
import found.Topos

namespace Found

namespace HO

variable {X Y : Setd.{0}}

def LeP (φ ψ : Pred X) : Prop := ∀ x, φ.p x → ψ.p x

def pull (f : SHom X Y) (ψ : Pred Y) : Pred X :=
  ⟨fun x => ψ.p (f.fn x), fun e h => ψ.resp (f.resp e) h⟩

def exF (f : SHom X Y) (φ : Pred X) : Pred Y :=
  ⟨fun y => ∃ x, φ.p x ∧ Y.eqv (f.fn x) y, fun e ⟨x, h, k⟩ => ⟨x, h, Y.trans k e⟩⟩

def allF (f : SHom X Y) (φ : Pred X) : Pred Y :=
  ⟨fun y => ∀ x, Y.eqv (f.fn x) y → φ.p x, fun e h x k => h x (Y.trans k (Y.symm e))⟩

/-- ∃_f ⊣ f* -/
theorem ex_adj (f : SHom X Y) (φ : Pred X) (ψ : Pred Y) :
    LeP (exF f φ) ψ ↔ LeP φ (pull f ψ) :=
  ⟨fun h x a => h (f.fn x) ⟨x, a, Y.refl _⟩,
   fun h _ ⟨x, a, k⟩ => ψ.resp k (h x a)⟩

/-- f* ⊣ ∀_f -/
theorem all_adj (f : SHom X Y) (ψ : Pred Y) (φ : Pred X) :
    LeP (pull f ψ) φ ↔ LeP ψ (allF f φ) :=
  ⟨fun h _ b x k => h x (ψ.resp (Y.symm k) b),
   fun h x b => h (f.fn x) b x (Y.refl _)⟩

/-- Frobenius reciprocity -/
theorem frobenius (f : SHom X Y) (φ : Pred X) (ψ : Pred Y) (y : Y.car) :
    (∃ x, (φ.p x ∧ ψ.p (f.fn x)) ∧ Y.eqv (f.fn x) y) ↔ ((exF f φ).p y ∧ ψ.p y) :=
  ⟨fun ⟨x, ⟨a, b⟩, k⟩ => ⟨⟨x, a, k⟩, ψ.resp k b⟩,
   fun ⟨⟨x, a, k⟩, b⟩ => ⟨x, ⟨a, ψ.resp (Y.symm k) b⟩, k⟩⟩

/-! ## Beck–Chevalley for projections -/

section BC
variable {Z Z' : Setd.{0}}

def proj (Z X : Setd.{0}) : SHom (prodS Z X) Z := ⟨Prod.fst, fun h => h.1⟩

def gx (g : SHom Z' Z) (X : Setd.{0}) : SHom (prodS Z' X) (prodS Z X) :=
  ⟨fun p => (g.fn p.1, p.2), fun h => ⟨g.resp h.1, h.2⟩⟩

/-- g* ∃_π φ = ∃_π' (g × 1)* φ -/
theorem beck_chevalley (g : SHom Z' Z) (φ : Pred (prodS Z X)) (z' : Z'.car) :
    (pull g (exF (proj Z X) φ)).p z' ↔ (exF (proj Z' X) (pull (gx g X) φ)).p z' :=
  ⟨fun ⟨p, a, k⟩ => ⟨(z', p.2), φ.resp (x := p) (y := (g.fn z', p.2)) ⟨k, X.refl _⟩ a, Z'.refl z'⟩,
   fun ⟨q, a, k⟩ => ⟨(g.fn q.1, q.2), a, g.resp k⟩⟩

end BC

/-! ## Equality as ∃ along the diagonal -/

def diag (X : Setd.{0}) : SHom X (prodS X X) := ⟨fun x => (x, x), fun h => ⟨h, h⟩⟩

def topP (X : Setd.{0}) : Pred X := ⟨fun _ => True, fun _ _ => trivial⟩

theorem eq_is_ex_diag (x y : X.car) : (exF (diag X) (topP X)).p (x, y) ↔ X.eqv x y :=
  ⟨fun ⟨_, _, k⟩ => X.trans (X.symm k.1) k.2, fun e => ⟨x, trivial, X.refl x, e⟩⟩

/-! ## Higher order: predicates are points of P X -/

/-- every respecting predicate is named by a point of the power object -/
def name (φ : Pred X) : (powerS X).car := chi φ

theorem name_mem (φ : Pred X) (x : X.car) : (name φ).fn x ↔ φ.p x := Iff.rfl

/-- second-order comprehension: for every formula on Z × X there is a
  `Z`-indexed family of points of P X naming it -/
theorem comprehension {Z : Setd.{0}} (R : SHom (prodS Z X) OmegaS) (z : Z.car) (x : X.car) :
    ((setdCCC.curry R).fn z).fn x ↔ R.fn (z, x) := Iff.rfl

/-- quantifying over predicates = ∀ along the projection P X × Z → Z -/
theorem all_over_power {Z : Setd.{0}} (φ : Pred (prodS Z (powerS X))) (z : Z.car) :
    (allF (proj Z (powerS X)) φ).p z ↔ ∀ P : (powerS X).car, φ.p (z, P) :=
  ⟨fun h P => h (z, P) (Z.refl z), fun h q k => φ.resp (x := (z, q.2)) (y := q) ⟨Z.symm k, (powerS X).refl q.2⟩ (h q.2)⟩

end HO

end Found

#print axioms Found.HO.ex_adj
#print axioms Found.HO.all_adj
#print axioms Found.HO.frobenius
#print axioms Found.HO.beck_chevalley
#print axioms Found.HO.eq_is_ex_diag
#print axioms Found.HO.name_mem
#print axioms Found.HO.comprehension
#print axioms Found.HO.all_over_power
