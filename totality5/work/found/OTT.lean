/-
  T121. found/OTT — observational type theory as a point: equality is
  defined by the structure of the type (on Π pointwise, on Σ componentwise,
  on Prop by ↔), which is exactly the core's setoid stem (T59).
  * On function setoids the observational equality is pointwise: funext is
    a definitional theorem (Lean's Eq would need the funext axiom, T62).
  * On Ω it is ↔: propositional extensionality is definitional too.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Core

namespace Found

namespace OTT

open Core

universe u

theorem funext_obs {X Y : Setd.{u}} (f g : SHom X Y) (h : ∀ x, Y.eqv (f.fn x) (g.fn x)) :
    (expS X Y).eqv f g := h

theorem prop_ext_obs (p q : Prop) (h : p ↔ q) : (OmegaU.{u}).eqv ⟨p⟩ ⟨q⟩ := h

theorem pair_obs {X Y : Setd.{u}} (a b : (prodS X Y).car) (h1 : X.eqv a.1 b.1) (h2 : Y.eqv a.2 b.2) :
    (prodS X Y).eqv a b := ⟨h1, h2⟩

end OTT

end Found

#print axioms Found.OTT.funext_obs
#print axioms Found.OTT.prop_ext_obs
#print axioms Found.OTT.pair_obs
