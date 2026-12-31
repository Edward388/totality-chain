/-
  T106 (b), slice N3c(iii). found/CountUnion — in the classical point: a
  countable union of countable sets is countable (choice picks the
  injections, Cantor pairing from found/RegToMu combines them), hence ω₁
  (found/Omega1) is regular in the cardinal sense: countably many countable
  subsets never cover it.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Omega1
import found.RegToMu

namespace Found

namespace CU

open CP Card W1

variable (K : Classical')

theorem pair_inj {a b a' b' : Nat} (e : RM.pair a b = RM.pair a' b') : a = a' ∧ b = b' :=
  ⟨(RM.fstU_pair a b).symm.trans ((congrArg RM.fstU e).trans (RM.fstU_pair a' b')),
   (RM.sndU_pair a b).symm.trans ((congrArg RM.sndU e).trans (RM.sndU_pair a' b'))⟩

include K in
/-- a countable union of countable types is countable -/
theorem sigma_countable (I : Type) (A : I → Type) (hI : Countable I) (hA : ∀ i, Countable (A i)) :
    Countable ((i : I) × A i) :=
  match hI with
  | ⟨gI, hgI⟩ =>
    let g : (i : I) → A i → Nat := fun i => K.ch (fun f : A i → Nat => Inj f) (hA i)
    have hg : ∀ i, Inj (g i) := fun i => K.ch_spec (fun f : A i → Nat => Inj f) (hA i)
    ⟨fun p => RM.pair (gI p.1) (g p.1 p.2), fun p q e => by
      have h := pair_inj e
      cases p with
      | mk i a => cases q with
        | mk j b =>
          have hij : i = j := hgI _ _ h.1
          subst hij
          have hab : a = b := hg i a b h.2
          subst hab
          rfl⟩

include K in
/-- ω₁ is regular: countably many countable subsets never cover it -/
theorem omega1_regular (I : Type) (hI : Countable I) (S : I → W1 K → Prop) (hS : ∀ i, Countable {x // S i x}) :
    ∃ x : W1 K, ∀ i, ¬ S i x := by
  refine dne K _ (fun hn => ?_)
  have cover : ∀ x : W1 K, ∃ i, S i x := fun x => dne K _ (fun h => hn ⟨x, fun i hi => h ⟨i, hi⟩⟩)
  match sigma_countable K I (fun i => {x // S i x}) hI hS with
  | ⟨f, hf⟩ =>
    let pick : W1 K → (i : I) × {x // S i x} := fun x =>
      ⟨K.ch (fun i => S i x) (cover x), ⟨x, K.ch_spec (fun i => S i x) (cover x)⟩⟩
    exact uncountable K ⟨fun x => f (pick x), fun x y e => by
      have := hf _ _ e
      exact congrArg (fun p : (i : I) × {x // S i x} => p.2.val) this⟩

end CU

end Found

#print axioms Found.CU.sigma_countable
#print axioms Found.CU.omega1_regular
#print axioms Found.CU.pair_inj
