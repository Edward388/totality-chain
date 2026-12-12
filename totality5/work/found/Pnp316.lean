/-
  T330 piece 316. found/Pnp316 -- satisfiability of the layered circuit with free inputs is
  satisfiability of the tableau CNF (route W, circuit side).

  The layered circuit of Pnp314 with T layers, whose inputs are the cells of a first configuration
  c0 (boundary cell W empty, the pinned bits ps fixed, all other bits free) and whose output is the
  OR of the wires js of the last layer, is satisfiable (CircSat) exactly when the tableau CNF
  fullA of Pnp287 is satisfiable (circ_iff). So the succinct tableau instances (Pnp295) are
  instances of satisfiability for circuits of size T (W + 1) k 3 2^(3k) (Pnp315).
    * CircSat; circ_any, circ_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp315

namespace Found.Pnp316

open Found.Pnp8 (cnfv)
open Found.Pnp9 (V)
open Found.Pnp10 (Conf runW)
open Found.Pnp11 (PinsOK)
open Found.Pnp287 (AnyTrue AllIn fullA any_congr cook_levin_any)
open Found.Pnp314 (runL circuit_ok)

/-- Some first configuration with the boundary empty and the pins respected makes one of the
    output wires js of the T-layer circuit true. -/
def CircSat (delta : List Bool -> Nat -> Bool) (k W T : Nat) (js : List (Nat × Nat)) (ps : List (Nat × (Nat × Bool))) : Prop :=
  Exists fun c0 : Conf => (forall b, b < k -> c0 W b = false) /\ PinsOK c0 ps /\ AnyTrue (runL delta k W T c0) js

theorem circ_any (delta : List Bool -> Nat -> Bool) (k W T : Nat) (js : List (Nat × Nat)) (hjs : AllIn W k js) (c0 : Conf) :
    (AnyTrue (runL delta k W T c0) js -> AnyTrue (runW delta k W T c0) js) /\
    (AnyTrue (runW delta k W T c0) js -> AnyTrue (runL delta k W T c0) js) :=
  And.intro (any_congr W k _ _ (fun j _ b _ => circuit_ok delta k W T c0 j b) js hjs)
    (any_congr W k _ _ (fun j _ b _ => (circuit_ok delta k W T c0 j b).symm) js hjs)

/-- The tableau CNF is satisfiable exactly when the layered circuit is. -/
theorem circ_iff (delta : List Bool -> Nat -> Bool) (k W T : Nat) (hk : 0 < k) (js : List (Nat × Nat))
    (hjs : AllIn W k js) (ps : List (Nat × (Nat × Bool))) :
    (Exists fun s : V -> Bool => cnfv s (fullA delta k W T js ps) = true) <-> CircSat delta k W T js ps := by
  have ⟨h1, h2⟩ := cook_levin_any delta k W T hk js hjs ps
  apply Iff.intro
  · intro h
    have ⟨c0, hb, hp, ha⟩ := h1 h
    exact Exists.intro c0 (And.intro hb (And.intro hp ((circ_any delta k W T js hjs c0).2 ha)))
  · intro h
    have ⟨c0, hb, hp, ha⟩ := h
    exact h2 (Exists.intro c0 (And.intro hb (And.intro hp ((circ_any delta k W T js hjs c0).1 ha))))

end Found.Pnp316

#print axioms Found.Pnp316.circ_any
#print axioms Found.Pnp316.circ_iff
