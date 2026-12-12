/-
  T330 piece 325. found/Pnp325 -- with every input cell pinned, circuit satisfiability is circuit
  evaluation (route W, circuit side).

  The cells j <= W, bits b < k of a run of the local machine depend only on the same cells of the
  first configuration (run_local: cell j reads leftIdx W j, j, j + 1, and the boundary cell W is
  always false). So if the pins fix every cell j <= W, bit b < k of the first configuration
  (FullPins), then the layered circuit is satisfiable exactly when one configuration respecting the
  pins makes an output wire true (circ_value): satisfiability of a fully pinned circuit is the value
  of the circuit, the deterministic case of Pnp316.
    * FullPins; beq_false, read_lt0, lidx_le, nbC_local, run_local, circ_value.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp324

namespace Found.Pnp325

open Found.Pnp1 (read)
open Found.Pnp9 (leftIdx)
open Found.Pnp10 (Conf nbC gate stepW runW)
open Found.Pnp11 (PinsOK)
open Found.Pnp287 (AnyTrue AllIn any_congr)
open Found.Pnp314 (runL circuit_ok)
open Found.Pnp316 (CircSat)

/-- The pins fix every cell j <= W, bit b < k. -/
def FullPins (k W : Nat) (ps : List (Nat × (Nat × Bool))) : Prop :=
  forall c d : Conf, PinsOK c ps -> PinsOK d ps -> forall j, j < W + 1 -> forall b, b < k -> c j b = d j b

theorem beq_false : forall j W : Nat, j < W -> Nat.beq j W = false
  | 0, 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | j + 1, W + 1, h => beq_false j W (Nat.lt_of_succ_lt_succ h)

theorem read_lt0 (f g : Nat -> Bool) (k : Nat) (h : forall b, b < k -> f b = g b) : read f 0 k = read g 0 k :=
  Found.Pnp320.read0 f g k h

theorem lidx_le : forall W j : Nat, j < W + 1 -> leftIdx W j < W + 1
  | W, 0, _ => Nat.lt_succ_self W
  | _, j + 1, h => Nat.lt_trans (Nat.lt_succ_self j) h

/-- For j < W the window of cell j uses only cells below W + 1. -/
theorem nbC_local (C D : Conf) (k W j : Nat) (hj : j < W)
    (h : forall j, j < W + 1 -> forall b, b < k -> C j b = D j b) : nbC C k W j = nbC D k W j := by
  show read (C (leftIdx W j)) 0 k ++ (read (C j) 0 k ++ read (C (j + 1)) 0 k) =
    read (D (leftIdx W j)) 0 k ++ (read (D j) 0 k ++ read (D (j + 1)) 0 k)
  rw [read_lt0 _ _ k (h (leftIdx W j) (lidx_le W j (Nat.lt_trans hj (Nat.lt_succ_self W)))),
    read_lt0 _ _ k (h j (Nat.lt_trans hj (Nat.lt_succ_self W))), read_lt0 _ _ k (h (j + 1) (Nat.succ_lt_succ hj))]

/-- The run at cells j <= W, bits b < k depends only on those cells of the start. -/
theorem run_local (delta : List Bool -> Nat -> Bool) (k W : Nat) (C D : Conf)
    (h : forall j, j < W + 1 -> forall b, b < k -> C j b = D j b) :
    forall T j, j < W + 1 -> forall b, b < k -> runW delta k W T C j b = runW delta k W T D j b
  | 0, j, hj, b, hb => h j hj b hb
  | T + 1, j, hj, b, _ => by
    show gate (Nat.beq j W) (delta (nbC (runW delta k W T C) k W j) b) = gate (Nat.beq j W) (delta (nbC (runW delta k W T D) k W j) b)
    cases Nat.lt_or_ge j W with
    | inl hl => rw [nbC_local _ _ k W j hl (run_local delta k W C D h T)]
    | inr hg =>
      have e : j = W := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      rw [e, Found.Pnp10.beq_refl W]
      rfl

/-- A fully pinned circuit is satisfiable exactly when it outputs true on any pinned start. -/
theorem circ_value (delta : List Bool -> Nat -> Bool) (k W T : Nat) (js : List (Nat × Nat)) (hjs : AllIn W k js)
    (ps : List (Nat × (Nat × Bool))) (hf : FullPins k W ps) (c0 : Conf) (hp : PinsOK c0 ps)
    (hb : forall b, b < k -> c0 W b = false) :
    CircSat delta k W T js ps <-> AnyTrue (runL delta k W T c0) js := by
  have agree : forall d : Conf, PinsOK d ps -> forall j, j < W + 1 -> forall b, b < k ->
      runL delta k W T d j b = runL delta k W T c0 j b := fun d hd j hj b hb' => by
    rw [circuit_ok, circuit_ok]
    exact run_local delta k W d c0 (hf d c0 hd hp) T j hj b hb'
  apply Iff.intro
  · intro h
    have ⟨d, _, hd, ha⟩ := h
    exact any_congr W k _ _ (agree d hd) js hjs ha
  · intro h
    exact Exists.intro c0 (And.intro hb (And.intro hp h))

end Found.Pnp325

#print axioms Found.Pnp325.beq_false
#print axioms Found.Pnp325.read_lt0
#print axioms Found.Pnp325.lidx_le
#print axioms Found.Pnp325.nbC_local
#print axioms Found.Pnp325.run_local
#print axioms Found.Pnp325.circ_value
