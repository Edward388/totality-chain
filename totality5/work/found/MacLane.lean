/-
  T163 / T146 / T162. found/MacLane — Zermelo-style points on the tree
  coordinate V, assembled from proved pieces (no re-proofs):
  * Mac Lane set theory (Z with Δ₀-separation): pairing, union, power,
    infinity (T88) + Δ₀-separation (T90) — the point equiconsistent with
    ETCS (line to T107, cited);
  * Zermelo Z: the same with full separation (T88) and, classically, LEM (T89);
  * Tarski–Grothendieck: every set of V.{0} lies in the universe U ∈ V.{1}
    (T104), which is closed under the operations.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: impredicative Prop of T88/T104.
-/
import found.KP
import found.Grothendieck

namespace Found

namespace Zermelo

open WF

universe u

/-- the Mac Lane axioms hold in V (collected) -/
theorem maclane (a b x : V.{u}) (φ : KP.D0) (ρ : Nat → V.{u}) :
    (Mem x (IZF.pair a b) ↔ Eq' x a ∨ Eq' x b) ∧
    (Mem x (IZF.union a) ↔ ∃ y : V.{u}, Mem y a ∧ Mem x y) ∧
    (Mem x (IZF.power a) ↔ ∀ z : V.{u}, Mem z x → Mem z a) ∧
    (Mem IZF.empty IZF.omega ∧ ∀ y : V.{u}, Mem y IZF.omega → Mem (IZF.succ y) IZF.omega) ∧
    (Mem x (IZF.sep a (fun y => KP.sat φ (KP.cons y ρ))) ↔ Mem x a ∧ KP.sat φ (KP.cons x ρ)) :=
  ⟨IZF.pair_spec a b x, IZF.union_spec a x, IZF.power_spec a x, IZF.infinity, KP.d0_separation φ ρ a x⟩

/-- Zermelo: full separation for any respecting predicate -/
theorem zermelo_sep (a x : V.{u}) (φ : V.{u} → Prop) (hφ : IZF.Resp φ) :
    Mem x (IZF.sep a φ) ↔ Mem x a ∧ φ x := IZF.sep_spec a φ hφ x

/-- Tarski–Grothendieck: every set of V.{0} is (lifted) in the universe U -/
theorem tg (a : V.{0}) : Mem (Groth.lift a) Groth.U := ⟨a, eq_refl _⟩

end Zermelo

end Found

#print axioms Found.Zermelo.maclane
#print axioms Found.Zermelo.zermelo_sep
#print axioms Found.Zermelo.tg
