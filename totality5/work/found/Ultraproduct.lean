/-
  T190. found/Ultraproduct — reduced products and ultraproducts as a point:
  a filter F on an index type I (a parameter; an ultrafilter is the
  condition "for every A, A ∈ F or Aᶜ ∈ F"), structures Mᵢ, and the reduced
  product as a setoid (no quotient): a ~ b ⟺ {i | aᵢ = bᵢ} ∈ F.
  * ~ is an equivalence (filter laws); pointwise operations respect ~.
  * Łoś for equations and conjunctions (Horn part), constructively;
    the full Łoś theorem needs the ultrafilter condition (and choice for
    existentials), giving nonstandard models (T165) — cited for ∃.
  Morley categoricity and Lindström's theorem are cited lines.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Core

namespace Found

namespace Ultra

universe u v

structure Filter (I : Type u) where
  mem : (I → Prop) → Prop
  univ : mem (fun _ => True)
  up : ∀ {A B : I → Prop}, (∀ i, A i → B i) → mem A → mem B
  inter : ∀ {A B : I → Prop}, mem A → mem B → mem (fun i => A i ∧ B i)

variable {I : Type u} (F : Filter I) (M : I → Type v)

def Prod' : Type (max u v) := (i : I) → M i

def sim (a b : Prod' M) : Prop := F.mem (fun i => a i = b i)

def reduced : Setd.{max u v} where
  car := Prod' M
  eqv := sim F M
  refl _ := F.up (fun _ _ => rfl) F.univ
  symm h := F.up (fun _ e => e.symm) h
  trans h k := F.up (fun _ e => e.1.trans e.2) (F.inter h k)

/-- a pointwise binary operation respects ~ -/
theorem op_resp (op : ∀ i, M i → M i → M i) {a a' b b' : Prod' M}
    (ha : sim F M a a') (hb : sim F M b b') :
    sim F M (fun i => op i (a i) (b i)) (fun i => op i (a' i) (b' i)) :=
  F.up (fun i e => show op i (a i) (b i) = op i (a' i) (b' i) by rw [e.1, e.2]) (F.inter ha hb)

/-- Łoś for equations: the product satisfies t = s iff the set of factors does is in F -/
theorem los_eq (a b : Prod' M) : (reduced F M).eqv a b ↔ F.mem (fun i => a i = b i) := Iff.rfl

/-- Łoś for conjunction -/
theorem los_and (P Q : I → Prop) :
    F.mem (fun i => P i ∧ Q i) ↔ F.mem P ∧ F.mem Q :=
  ⟨fun h => ⟨F.up (fun _ x => x.1) h, F.up (fun _ x => x.2) h⟩, fun h => F.inter h.1 h.2⟩

end Ultra

end Found

#print axioms Found.Ultra.reduced
#print axioms Found.Ultra.op_resp
#print axioms Found.Ultra.los_eq
#print axioms Found.Ultra.los_and
