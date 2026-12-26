/-
  T330 piece 2693. found/Pnp2693 -- H67 path (i), piece K6f-1: plugging circuits together with exact size.
  The size count of the good point set (K6f) builds one circuit for gap MCSP out of many parts. The basic step:
  a circuit C2 whose inputs are read from a map rho (each input i becomes an input of the whole circuit or a wire
  of the first part C1) is appended to C1 after renaming (plugF: inputs by rho, wire w to w + |C1|). Its wires then
  carry the values of C2 on the input y i = value of rho i under C1 (acc_plug, eval_plug), and the size is the sum
  (size_plug). Renaming keeps the gates of every wire (gates_plug).
    * plugF, rdW_shift, ev_plugF, gates_plug, acc_plug, size_map_plug, eval_plug, size_app, size_plug.
  CIC dependence: none.
-/
import found.Pnp2521
import found.Owf125
namespace Found.Pnp2693
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC)

/-- Rename a wire formula: input i becomes rho i, wire w becomes wire w + k. -/
def plugF (rho : Nat -> Sum Nat Nat) (k : Nat) : FmV (Sum Nat Nat) -> FmV (Sum Nat Nat)
  | .var (.inl i) => .var (rho i)
  | .var (.inr w) => .var (.inr (w + k))
  | .cst b => .cst b
  | .neg f => .neg (plugF rho k f)
  | .and f g => .and (plugF rho k f) (plugF rho k g)
  | .or f g => .or (plugF rho k f) (plugF rho k g)

theorem rdW_shift : forall (base vs : List Bool) (w : Nat), rdW (base ++ vs) (w + base.length) = rdW vs w
  | [], vs, w => rfl
  | _ :: base, vs, w => by
    show rdW (base ++ vs) (w + base.length) = rdW vs w
    exact rdW_shift base vs w

theorem ev_plugF (x : Nat -> Bool) (base vs : List Bool) (rho : Nat -> Sum Nat Nat)
    (hrho : forall i w, rho i = .inr w -> w < base.length) :
    forall g : FmV (Sum Nat Nat), evV (rdV x (base ++ vs)) (plugF rho base.length g) =
      evV (rdV (fun i => rdV x base (rho i)) vs) g
  | .var (.inl i) => by
    show rdV x (base ++ vs) (rho i) = rdV x base (rho i)
    cases e : rho i with
    | inl j => rfl
    | inr w => exact Found.Pnp679.nthW_app base vs w (hrho i w e)
  | .var (.inr w) => rdW_shift base vs w
  | .cst _ => rfl
  | .neg f => congrArg (fun b => !b) (ev_plugF x base vs rho hrho f)
  | .and f g => by
    show (evV _ (plugF rho base.length f) && evV _ (plugF rho base.length g)) = (evV _ f && evV _ g)
    rw [ev_plugF x base vs rho hrho f, ev_plugF x base vs rho hrho g]
  | .or f g => by
    show (evV _ (plugF rho base.length f) || evV _ (plugF rho base.length g)) = (evV _ f || evV _ g)
    rw [ev_plugF x base vs rho hrho f, ev_plugF x base vs rho hrho g]

theorem gates_plug (rho : Nat -> Sum Nat Nat) (k : Nat) : forall g : FmV (Sum Nat Nat), gatesV (plugF rho k g) = gatesV g
  | .var (.inl _) => rfl
  | .var (.inr _) => rfl
  | .cst _ => rfl
  | .neg f => gates_plug rho k f
  | .and f g => by
    show gatesV (plugF rho k f) + gatesV (plugF rho k g) + 1 = gatesV f + gatesV g + 1
    rw [gates_plug rho k f, gates_plug rho k g]
  | .or f g => by
    show gatesV (plugF rho k f) + gatesV (plugF rho k g) + 1 = gatesV f + gatesV g + 1
    rw [gates_plug rho k f, gates_plug rho k g]

/-- **Running a plugged circuit on top of the first part.** -/
theorem acc_plug (x : Nat -> Bool) (base : List Bool) (rho : Nat -> Sum Nat Nat)
    (hrho : forall i w, rho i = .inr w -> w < base.length) :
    forall (C : Circ) (vs : List Bool), accC x (base ++ vs) (C.map (plugF rho base.length)) =
      base ++ accC (fun i => rdV x base (rho i)) vs C
  | [], _ => rfl
  | g :: C, vs => by
    show accC x ((base ++ vs) ++ [evV (rdV x (base ++ vs)) (plugF rho base.length g)]) (C.map (plugF rho base.length)) =
      base ++ accC (fun i => rdV x base (rho i)) (vs ++ [evV (rdV (fun i => rdV x base (rho i)) vs) g]) C
    rw [ev_plugF x base vs rho hrho g, Found.Owf140.app_assoc']
    exact acc_plug x base rho hrho C _

theorem size_map_plug (rho : Nat -> Sum Nat Nat) (k : Nat) : forall C : Circ, sizeC (C.map (plugF rho k)) = sizeC C
  | [] => rfl
  | g :: C => by
    show gatesV (plugF rho k g) + 1 + sizeC (C.map (plugF rho k)) = gatesV g + 1 + sizeC C
    rw [gates_plug rho k g, size_map_plug rho k C]

/-- **The wires of C1 followed by the plugged C2.** -/
theorem eval_plug (x : Nat -> Bool) (C1 C2 : Circ) (rho : Nat -> Sum Nat Nat)
    (hrho : forall i w, rho i = .inr w -> w < C1.length) :
    evalC x (C1 ++ C2.map (plugF rho C1.length)) = evalC x C1 ++ evalC (fun i => rdV x (evalC x C1) (rho i)) C2 := by
  rw [Found.Pnp679.evalC_app]
  have hl : (evalC x C1).length = C1.length := by
    have h := Found.Pnp679.len_accC x [] C1
    exact h.trans (Nat.zero_add _)
  have h := acc_plug x (evalC x C1) rho (fun i w e => hl ▸ hrho i w e) C2 []
  rw [Found.Owf125.app_nil'] at h
  rw [hl] at h
  exact h

theorem size_app : forall C1 C2 : Circ, sizeC (C1 ++ C2) = sizeC C1 + sizeC C2
  | [], C2 => (Nat.zero_add _).symm
  | g :: C1, C2 => by
    show gatesV g + 1 + sizeC (C1 ++ C2) = gatesV g + 1 + sizeC C1 + sizeC C2
    rw [size_app C1 C2]
    exact (Nat.add_assoc (gatesV g + 1) (sizeC C1) (sizeC C2)).symm

theorem size_plug (C1 C2 : Circ) (rho : Nat -> Sum Nat Nat) :
    sizeC (C1 ++ C2.map (plugF rho C1.length)) = sizeC C1 + sizeC C2 := by
  rw [size_app, size_map_plug]

end Found.Pnp2693

#print axioms Found.Pnp2693.rdW_shift
#print axioms Found.Pnp2693.ev_plugF
#print axioms Found.Pnp2693.gates_plug
#print axioms Found.Pnp2693.acc_plug
#print axioms Found.Pnp2693.size_map_plug
#print axioms Found.Pnp2693.eval_plug
#print axioms Found.Pnp2693.size_app
#print axioms Found.Pnp2693.size_plug
