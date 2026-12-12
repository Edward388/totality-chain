/-
  T330 piece 863. found/Pnp863 -- fixing inputs of a circuit (route (a)-3: hardwiring the instance
  x into a circuit for (x, index), so that a P/poly circuit for "bit i of the witness of x" becomes
  a table circuit over the index alone).

  sbF g f replaces each variable v of f by the formula g v; its value is f evaluated at the values
  of the g v (ev_sbF). hwV b sends input j to the constant b j when b j = some c and keeps it
  otherwise; hwC b C fixes these inputs in every wire. Running hwC b C on x gives the wires of C on
  mrg b x, the input that takes b where it is set and x elsewhere (accC_hw, evalC_hw). Fixing
  inputs keeps the gate counts and the wire count (gates_hw, sizeC_hw, len_hwC).
    * sbF, hwI, hwV, hwC, mrgI, mrg; ev_sbF, ev_hw, accC_hw, evalC_hw, gates_hw, sizeC_hw, len_hwC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp842

namespace Found.Pnp863

open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC)
open Found.Pnp830 (ev_congr)
open Found.Pnp803 (len_map'')

def sbF {A B : Type} (g : A -> FmV B) : FmV A -> FmV B
  | .var v => g v
  | .cst b => .cst b
  | .neg f => .neg (sbF g f)
  | .and f h => .and (sbF g f) (sbF g h)
  | .or f h => .or (sbF g f) (sbF g h)

theorem ev_sbF {A B : Type} (g : A -> FmV B) (a : B -> Bool) : forall f : FmV A, evV a (sbF g f) = evV (fun v => evV a (g v)) f
  | .var _ => rfl
  | .cst _ => rfl
  | .neg f => congrArg (fun z => !z) (ev_sbF g a f)
  | .and f h => by
    show (evV a (sbF g f) && evV a (sbF g h)) = _
    rw [ev_sbF g a f, ev_sbF g a h]
    rfl
  | .or f h => by
    show (evV a (sbF g f) || evV a (sbF g h)) = _
    rw [ev_sbF g a f, ev_sbF g a h]
    rfl

/-- Fix input j to c when b j = some c. -/
def hwI : Option Bool -> Nat -> FmV (Sum Nat Nat)
  | some c, _ => .cst c
  | none, j => .var (.inl j)

def hwV (b : Nat -> Option Bool) : Sum Nat Nat -> FmV (Sum Nat Nat)
  | .inl j => hwI (b j) j
  | .inr w => .var (.inr w)

def hwC (b : Nat -> Option Bool) (C : Circ) : Circ := C.map (sbF (hwV b))

def mrgI : Option Bool -> Bool -> Bool
  | some c, _ => c
  | none, v => v

def mrg (b : Nat -> Option Bool) (x : Nat -> Bool) (j : Nat) : Bool := mrgI (b j) (x j)

theorem ev_hw (b : Nat -> Option Bool) (x : Nat -> Bool) (vs : List Bool) (f : FmV (Sum Nat Nat)) :
    evV (rdV x vs) (sbF (hwV b) f) = evV (rdV (mrg b x) vs) f := by
  rw [ev_sbF]
  refine ev_congr _ _ (fun v => ?_) f
  cases v with
  | inl j =>
    show evV (rdV x vs) (hwI (b j) j) = mrgI (b j) (x j)
    cases b j with
    | some c => rfl
    | none => rfl
  | inr w => rfl

theorem accC_hw (b : Nat -> Option Bool) (x : Nat -> Bool) : forall (vs : List Bool) (C : Circ),
    accC x vs (hwC b C) = accC (mrg b x) vs C
  | _, [] => rfl
  | vs, g :: C => by
    show accC x (vs ++ [evV (rdV x vs) (sbF (hwV b) g)]) (hwC b C) = accC (mrg b x) (vs ++ [evV (rdV (mrg b x) vs) g]) C
    rw [ev_hw]
    exact accC_hw b x _ C

theorem evalC_hw (b : Nat -> Option Bool) (x : Nat -> Bool) (C : Circ) : evalC x (hwC b C) = evalC (mrg b x) C :=
  accC_hw b x [] C

theorem gates_hw (b : Nat -> Option Bool) : forall f : FmV (Sum Nat Nat), gatesV (sbF (hwV b) f) = gatesV f
  | .var (.inl j) => by
    show gatesV (hwI (b j) j) = 0
    cases b j with
    | some c => rfl
    | none => rfl
  | .var (.inr _) => rfl
  | .cst _ => rfl
  | .neg f => gates_hw b f
  | .and f h => by
    show gatesV (sbF (hwV b) f) + gatesV (sbF (hwV b) h) + 1 = gatesV f + gatesV h + 1
    rw [gates_hw b f, gates_hw b h]
  | .or f h => by
    show gatesV (sbF (hwV b) f) + gatesV (sbF (hwV b) h) + 1 = gatesV f + gatesV h + 1
    rw [gates_hw b f, gates_hw b h]

theorem sizeC_hw (b : Nat -> Option Bool) : forall C : Circ, sizeC (hwC b C) = sizeC C
  | [] => rfl
  | g :: C => by
    show gatesV (sbF (hwV b) g) + 1 + sizeC (hwC b C) = gatesV g + 1 + sizeC C
    rw [gates_hw, sizeC_hw b C]

theorem len_hwC (b : Nat -> Option Bool) (C : Circ) : (hwC b C).length = C.length := len_map'' _ C

end Found.Pnp863

#print axioms Found.Pnp863.ev_sbF
#print axioms Found.Pnp863.ev_hw
#print axioms Found.Pnp863.accC_hw
#print axioms Found.Pnp863.evalC_hw
#print axioms Found.Pnp863.gates_hw
#print axioms Found.Pnp863.sizeC_hw
#print axioms Found.Pnp863.len_hwC
