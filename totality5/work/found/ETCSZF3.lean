/-
  T209 slice L3c. found/ETCSZF3 — the converse line, topos → Mac Lane:
  inside the core (T59), the W-type of the universe coordinate
  VW = W(Type, ULift) (operation 5, induction) carries membership and
  bisimilarity transported along fromW : VW → V, and with the operations
  transported along toW it satisfies the Mac Lane axioms (pairing, union,
  power, infinity, Δ₀-separation) — built only from the core's operations
  plus the setoid topos' power objects.  Together with L3a/L3b
  (El : V → setoids preserves power, products, exponentials) this gives
  both directions at the instance level.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: impredicative Prop (power, Δ₀-separation).
-/
import found.CoreBridges
import found.MacLane

namespace Found

namespace ETCSZF3

open WF CoreBridges

def memW (x y : VW) : Prop := Mem (fromW x) (fromW y)
def eqW (x y : VW) : Prop := Eq' (fromW x) (fromW y)

def pairW (a b : VW) : VW := toW (IZF.pair (fromW a) (fromW b))
def unionW (a : VW) : VW := toW (IZF.union (fromW a))
def powerW (a : VW) : VW := toW (IZF.power (fromW a))
def emptyW : VW := toW IZF.empty
def omegaW : VW := toW IZF.omega
def succW (a : VW) : VW := toW (IZF.succ (fromW a))
def sepW (a : VW) (φ : KP.D0) (ρ : Nat → VW) : VW :=
  toW (IZF.sep (fromW a) (fun y => KP.sat φ (KP.cons y (fun n => fromW (ρ n)))))

theorem memW_toW (x : VW) (P : V) : memW x (toW P) ↔ Mem (fromW x) P :=
  ⟨fun m => mem_resp_right m (from_to P), fun m => mem_resp_right m (eq_symm _ _ (from_to P))⟩

theorem maclaneW (a b x : VW) (φ : KP.D0) (ρ : Nat → VW) :
    (memW x (pairW a b) ↔ eqW x a ∨ eqW x b) ∧
    (memW x (unionW a) ↔ ∃ y : V, Mem y (fromW a) ∧ Mem (fromW x) y) ∧
    (memW x (powerW a) ↔ ∀ z : V, Mem z (fromW x) → Mem z (fromW a)) ∧
    (memW emptyW omegaW ∧ ∀ y : VW, memW y omegaW → memW (succW y) omegaW) ∧
    (memW x (sepW a φ ρ) ↔ memW x a ∧ KP.sat φ (KP.cons (fromW x) (fun n => fromW (ρ n)))) :=
  ⟨(memW_toW _ _).trans (IZF.pair_spec _ _ _),
   (memW_toW _ _).trans (IZF.union_spec _ _),
   (memW_toW _ _).trans (IZF.power_spec _ _),
   ⟨(memW_toW _ _).mpr (mem_resp_left (eq_symm _ _ (from_to _)) IZF.infinity.{0,0}.1),
    fun _ m => (memW_toW _ _).mpr (mem_resp_left (eq_symm _ _ (from_to _))
      (IZF.infinity.{0,0}.2 _ ((memW_toW _ _).mp m)))⟩,
   (memW_toW _ _).trans (KP.d0_separation φ _ _ _)⟩

end ETCSZF3

end Found

#print axioms Found.ETCSZF3.memW_toW
#print axioms Found.ETCSZF3.maclaneW
