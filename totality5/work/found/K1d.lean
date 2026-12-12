/-
  T96b, K1 part d. found/K1d — the effective topos: the realizability
  topos over Kleene's first algebra K1 (found/K1c), with the topos structure
  of found/Eff1–Eff11 specialised: a terminal object, binary products and
  equalizers (finite limits), and power objects classifying relations.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.K1c

namespace Found

namespace Eff

open K1C

/-- the effective topos: objects and arrows over K1 -/
abbrev EffObj := Obj K1
abbrev EffFn (A B : EffObj) := Fn A B

/-- the effective topos has finite limits and power objects -/
theorem effective_topos :
    (∀ (A : EffObj) (G : EffFn A (one K1)), FEq G (bang A)) ∧
    (∀ (A B C : EffObj) (F : EffFn C A) (G : EffFn C B),
      FEq (compF (pairF F G) (pi1 A B)) F ∧ FEq (compF (pairF F G) (pi2 A B)) G ∧
      ∀ K : EffFn C (prodO A B), FEq (compF K (pi1 A B)) F → FEq (compF K (pi2 A B)) G → FEq K (pairF F G)) ∧
    (∀ (A B C : EffObj) (F G : EffFn A B) (H : EffFn C A) (heq : FEq (compF H F) (compF H G)),
      FEq (compF (incl F G) F) (compF (incl F G) G) ∧ FEq (compF (liftK F G H heq) (incl F G)) H ∧
      ∀ K : EffFn C (eqO F G), FEq (compF K (incl F G)) H → FEq K (liftK F G H heq)) ∧
    (∀ (B A : EffObj) (R : Rel B A),
      (Ent (fun p : B.X × A.X => R.R p.1 p.2) (pbR (chiF R)) ∧ Ent (pbR (chiF R)) (fun p : B.X × A.X => R.R p.1 p.2)) ∧
      ∀ χ : EffFn B (powO A), Ent (fun p : B.X × A.X => R.R p.1 p.2) (pbR χ) → Ent (pbR χ) (fun p : B.X × A.X => R.R p.1 p.2) →
        FEq χ (chiF R)) :=
  ⟨fun _ G => bang_uniq G,
   fun _ _ _ F G => ⟨beta1 F G, beta2 F G, fun K h1 h2 => prod_uniq F G K h1 h2⟩,
   fun _ _ _ F G H heq => ⟨incl_eq F G, lift_comm F G H heq, fun K hK => lift_uniq F G H heq K hK⟩,
   fun _ _ R => ⟨chi_pb R, fun χ h1 h2 => chi_uniq R χ h1 h2⟩⟩

end Eff

end Found

#print axioms Found.Eff.effective_topos
