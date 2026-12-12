/-
  T330 piece 314. found/Pnp314 -- the tableau of a local machine is a uniform layered circuit
  (route W, the circuit side of the Williams framework: a time-T machine of width W gives a circuit
  with T identical layers of (W + 1) k gate formulas, each of constant size).

  Formulas over any variable type (FmV V) are evaluated under an assignment V -> Bool. Every
  function g of the bits at a list of variables vs has a formula tabV vs g (Shannon expansion) with
  value g (the bits at vs) (ev_tabV) and at most 3 * 2^|vs| - 3 gates (gates_tabV). The bit b of
  cell j after one step of the local machine (Pnp10.stepW) is the value of the formula LF j b over
  the cells of the previous step (layer_ok): the window of cell j is read at the variables wv j
  (cells leftIdx W j, j, j + 1, bits 0 .. k - 1). Iterating the same layer T times gives the run
  (circuit_ok), and every formula of the layer has at most 3 * 2^(3k) - 3 gates (size_LF).
    * FmV, evV, gatesV, mapV, tabV, cv, wv, selF, LF, layer, runL;
    * gate_arith, ev_tabV, gates_tabV, map_cv, mapV_app, len_cv, len_app, len_wv, map_wv, layer_ok, read_congr,
      nbC_congr, circuit_ok, size_LF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp313

namespace Found.Pnp314

open Found.Pnp1 (read)
open Found.Pnp9 (leftIdx pow2)
open Found.Pnp10 (Conf nbC gate stepW runW)

/-- Formulas over the variables V. -/
inductive FmV (V : Type) where
  | var : V -> FmV V
  | cst : Bool -> FmV V
  | neg : FmV V -> FmV V
  | and : FmV V -> FmV V -> FmV V
  | or : FmV V -> FmV V -> FmV V

def evV {V : Type} (a : V -> Bool) : FmV V -> Bool
  | .var v => a v
  | .cst b => b
  | .neg f => !(evV a f)
  | .and f g => evV a f && evV a g
  | .or f g => evV a f || evV a g

def gatesV {V : Type} : FmV V -> Nat
  | .var _ => 0
  | .cst _ => 0
  | .neg f => gatesV f
  | .and f g => gatesV f + gatesV g + 1
  | .or f g => gatesV f + gatesV g + 1

def mapV {A B : Type} (f : A -> B) : List A -> List B
  | [] => []
  | a :: l => f a :: mapV f l

/-- The Shannon expansion of g along the variables vs. -/
def tabV {V : Type} : List V -> (List Bool -> Bool) -> FmV V
  | [], g => .cst (g [])
  | v :: vs, g => .or (.and (.var v) (tabV vs (fun x => g (true :: x))))
      (.and (.neg (.var v)) (tabV vs (fun x => g (false :: x))))

theorem ev_tabV {V : Type} (a : V -> Bool) : forall (vs : List V) (g : List Bool -> Bool),
    evV a (tabV vs g) = g (mapV a vs)
  | [], _ => rfl
  | v :: vs, g => by
    show ((a v && evV a (tabV vs (fun x => g (true :: x)))) || (!(a v) && evV a (tabV vs (fun x => g (false :: x))))) =
      g (a v :: mapV a vs)
    rw [ev_tabV a vs, ev_tabV a vs]
    cases a v with
    | true => exact Bool.or_false _
    | false => rfl

theorem gate_arith (x y : Nat) : x + 1 + (y + 1) + 1 + 3 = (x + 3) + (y + 3) := by
  rw [Nat.add_add_add_comm x 1 y 1, Nat.add_add_add_comm x 3 y 3]

theorem gates_tabV {V : Type} : forall (vs : List V) (g : List Bool -> Bool),
    gatesV (tabV vs g) + 3 <= 3 * pow2 vs.length
  | [], _ => Nat.le_refl 3
  | v :: vs, g => by
    have h1 := gates_tabV vs (fun x => g (true :: x))
    have h2 := gates_tabV vs (fun x => g (false :: x))
    show 0 + gatesV (tabV vs (fun x => g (true :: x))) + 1 + (0 + gatesV (tabV vs (fun x => g (false :: x))) + 1) + 1 + 3 <=
      3 * (pow2 vs.length + pow2 vs.length)
    rw [Nat.mul_add, Nat.zero_add, Nat.zero_add, gate_arith]
    exact Nat.add_le_add h1 h2

/-- The variables (c, s), ..., (c, s + n - 1). -/
def cv (c : Nat) : Nat -> Nat -> List (Nat × Nat)
  | _, 0 => []
  | s, n + 1 => (c, s) :: cv c (s + 1) n

theorem map_cv (C : Conf) (c : Nat) : forall (s n : Nat), mapV (fun p => C p.1 p.2) (cv c s n) = read (C c) s n
  | _, 0 => rfl
  | s, n + 1 => congrArg (List.cons _) (map_cv C c (s + 1) n)

theorem mapV_app {A B : Type} (f : A -> B) : forall l m : List A, mapV f (l ++ m) = mapV f l ++ mapV f m
  | [], _ => rfl
  | a :: l, m => congrArg (List.cons (f a)) (mapV_app f l m)

theorem len_cv (c : Nat) : forall s n : Nat, (cv c s n).length = n
  | _, 0 => rfl
  | s, n + 1 => congrArg Nat.succ (len_cv c (s + 1) n)

theorem len_app {A : Type} : forall l m : List A, (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | _ :: l, m => by
    show (l ++ m).length + 1 = l.length + 1 + m.length
    rw [len_app l m, Nat.add_right_comm]

/-- The window variables of cell j. -/
def wv (k W j : Nat) : List (Nat × Nat) := cv (leftIdx W j) 0 k ++ (cv j 0 k ++ cv (j + 1) 0 k)

theorem len_wv (k W j : Nat) : (wv k W j).length = k + (k + k) := by
  show (cv (leftIdx W j) 0 k ++ (cv j 0 k ++ cv (j + 1) 0 k)).length = k + (k + k)
  rw [len_app, len_app, len_cv, len_cv, len_cv]

theorem map_wv (C : Conf) (k W j : Nat) : mapV (fun p => C p.1 p.2) (wv k W j) = nbC C k W j := by
  show mapV (fun p => C p.1 p.2) (cv (leftIdx W j) 0 k ++ (cv j 0 k ++ cv (j + 1) 0 k)) = _
  rw [mapV_app, mapV_app, map_cv, map_cv, map_cv]
  rfl

def selF (V : Type) : Bool -> FmV V -> FmV V -> FmV V
  | true, a, _ => a
  | false, _, b => b

/-- The formula of bit b of cell j in the next step. -/
def LF (delta : List Bool -> Nat -> Bool) (k W j b : Nat) : FmV (Nat × Nat) :=
  selF _ (Nat.beq j W) (.cst false) (tabV (wv k W j) (fun x => delta x b))

/-- Evaluating one layer of the circuit on a configuration. -/
def layer (delta : List Bool -> Nat -> Bool) (k W : Nat) (C : Conf) : Conf :=
  fun j b => evV (fun p => C p.1 p.2) (LF delta k W j b)

def runL (delta : List Bool -> Nat -> Bool) (k W : Nat) : Nat -> Conf -> Conf
  | 0, C => C
  | t + 1, C => layer delta k W (runL delta k W t C)

theorem layer_ok (delta : List Bool -> Nat -> Bool) (k W : Nat) (C : Conf) (j b : Nat) :
    layer delta k W C j b = stepW delta k W C j b := by
  show evV (fun p => C p.1 p.2) (selF _ (Nat.beq j W) (.cst false) (tabV (wv k W j) (fun x => delta x b))) =
    gate (Nat.beq j W) (delta (nbC C k W j) b)
  cases Nat.beq j W with
  | true => rfl
  | false =>
    show evV (fun p => C p.1 p.2) (tabV (wv k W j) (fun x => delta x b)) = delta (nbC C k W j) b
    rw [ev_tabV, map_wv]

theorem read_congr (f g : Nat -> Bool) (h : forall i, f i = g i) : forall s n : Nat, read f s n = read g s n
  | _, 0 => rfl
  | s, n + 1 => by
    show f s :: read f (s + 1) n = g s :: read g (s + 1) n
    rw [h s, read_congr f g h (s + 1) n]

theorem nbC_congr (C D : Conf) (k W j : Nat) (h : forall j b, C j b = D j b) : nbC C k W j = nbC D k W j := by
  show read (C (leftIdx W j)) 0 k ++ (read (C j) 0 k ++ read (C (j + 1)) 0 k) =
    read (D (leftIdx W j)) 0 k ++ (read (D j) 0 k ++ read (D (j + 1)) 0 k)
  rw [read_congr _ _ (h (leftIdx W j)), read_congr _ _ (h j), read_congr _ _ (h (j + 1))]

/-- T identical layers compute T steps of the local machine. -/
theorem circuit_ok (delta : List Bool -> Nat -> Bool) (k W : Nat) : forall (T : Nat) (C : Conf) (j b : Nat),
    runL delta k W T C j b = runW delta k W T C j b
  | 0, _, _, _ => rfl
  | T + 1, C, j, b => by
    show layer delta k W (runL delta k W T C) j b = stepW delta k W (runW delta k W T C) j b
    rw [layer_ok]
    show gate (Nat.beq j W) (delta (nbC (runL delta k W T C) k W j) b) =
      gate (Nat.beq j W) (delta (nbC (runW delta k W T C) k W j) b)
    rw [nbC_congr _ _ k W j (circuit_ok delta k W T C)]

/-- Every formula of the layer has at most 3 * 2^(3k) - 3 gates. -/
theorem size_LF (delta : List Bool -> Nat -> Bool) (k W j b : Nat) : gatesV (LF delta k W j b) + 3 <= 3 * pow2 (k + (k + k)) := by
  show gatesV (selF _ (Nat.beq j W) (.cst false) (tabV (wv k W j) (fun x => delta x b))) + 3 <= _
  cases Nat.beq j W with
  | true =>
    show 0 + 3 <= 3 * pow2 (k + (k + k))
    exact Nat.mul_le_mul_left 3 (Found.Pnp302.pow2_pos _)
  | false =>
    have h := gates_tabV (wv k W j) (fun x => delta x b)
    rw [len_wv] at h
    exact h

end Found.Pnp314

#print axioms Found.Pnp314.ev_tabV
#print axioms Found.Pnp314.gate_arith
#print axioms Found.Pnp314.gates_tabV
#print axioms Found.Pnp314.map_cv
#print axioms Found.Pnp314.mapV_app
#print axioms Found.Pnp314.len_cv
#print axioms Found.Pnp314.len_app
#print axioms Found.Pnp314.len_wv
#print axioms Found.Pnp314.map_wv
#print axioms Found.Pnp314.layer_ok
#print axioms Found.Pnp314.read_congr
#print axioms Found.Pnp314.nbC_congr
#print axioms Found.Pnp314.circuit_ok
#print axioms Found.Pnp314.size_LF
