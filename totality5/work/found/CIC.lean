/-
  T99. found/CIC — the calculus of inductive constructions (Lean itself) as
  one point among the others; we use it as the meta-language (marked on the
  map). Its distinguishing conditions, each shown here:
  * impredicative Prop (∀ over Prop stays in Prop);
  * definitional proof irrelevance (any two proofs of P are equal by rfl);
  * subsingleton (large) elimination only: Eq can transport data; this is
    the CIC fact used for UIP;
  * universes are a hierarchy Type u : Type (u+1) (T104 uses it).
  These are exactly the "CIC dependence" marks in the other files; Cubical Agda
  (predicative, proof-relevant) is the contrasting point (agda/Core.agda).

  Lean 4 core only, no axioms.
  CIC dependence: this whole file is about the properties of CIC themselves.
-/

namespace Found

namespace CICPoint

universe u

/-- impredicativity: a proposition quantifying over all propositions -/
def ImpProp : Prop := ∀ P : Prop, P → P

theorem impProp_holds : ImpProp := fun _ p => p

/-- definitional proof irrelevance -/
theorem proof_irrel (P : Prop) (p q : P) : p = q := rfl

/-- uniqueness of identity proofs follows -/
theorem uip {A : Sort u} {a b : A} (p q : a = b) : p = q := rfl

/-- subsingleton elimination: Eq transports data -/
def transport {A : Sort u} (B : A → Sort u) {a b : A} (e : a = b) (x : B a) : B b := e ▸ x

theorem transport_refl {A : Sort u} (B : A → Sort u) (a : A) (x : B a) : transport B rfl x = x := rfl

/-- the universe hierarchy -/
def tower : Type 1 := Type

end CICPoint

end Found

#print axioms Found.CICPoint.impProp_holds
#print axioms Found.CICPoint.proof_irrel
#print axioms Found.CICPoint.uip
#print axioms Found.CICPoint.transport_refl
