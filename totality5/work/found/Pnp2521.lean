/-
  T330 piece 2521. found/Pnp2521 -- P/poly is closed under fixing a prefix and under complement (chain 6-7,
  CollapseP step 3).
  The circuit form of Pnp2448 (acc_prefix, acc_neg). sv pre i is the input bit i of pre ++ x read over x (a constant
  for i < |pre|, the variable i - |pre| above, written without subtraction); subF pre substitutes it for every input
  variable of a wire and keeps the gate count, and the substituted circuit runs on x as the old one on pre ++ x
  (acc_sub). So if L is in InPpoly and |pre n| <= q(n), then x |-> L (pre |x| ++ x) is in InPpoly (ppoly_prefix).
  One more wire neg (wire o) complements the output (ppoly_neg).
    * sv, ev_sv, subF, ev_subF, gates_sv, gates_subF, acc_sub, size_sub, ppoly_prefix, size_snoc, ppoly_neg.
  CIC dependence: none.
-/
import found.Pnp2519
import lib.Semi

namespace Found.Pnp2521

set_option autoImplicit false

open Found.Pnp3 (PE pe pe_mono pe_comp comp)
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC InPpoly len_accC evalC_app)
open Found.Pnp191 (asg)
open Found.Pnp650 (len_app)

/-- The input bit i of pre ++ x, as a formula over x. -/
def sv : List Bool -> Nat -> FmV (Sum Nat Nat)
  | [], i => .var (.inl i)
  | b :: _, 0 => .cst b
  | _ :: pre, i + 1 => sv pre i

theorem ev_sv (x : List Bool) (vs : List Bool) : forall (pre : List Bool) (i : Nat),
    evV (rdV (asg x) vs) (sv pre i) = asg (pre ++ x) i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: pre, i + 1 => ev_sv x vs pre i

def subF (pre : List Bool) : FmV (Sum Nat Nat) -> FmV (Sum Nat Nat)
  | .var (.inl i) => sv pre i
  | .var (.inr w) => .var (.inr w)
  | .cst c => .cst c
  | .neg f => .neg (subF pre f)
  | .and f g => .and (subF pre f) (subF pre g)
  | .or f g => .or (subF pre f) (subF pre g)

theorem ev_subF (x vs pre : List Bool) : forall g : FmV (Sum Nat Nat),
    evV (rdV (asg x) vs) (subF pre g) = evV (rdV (asg (pre ++ x)) vs) g
  | .var (.inl i) => ev_sv x vs pre i
  | .var (.inr _) => rfl
  | .cst _ => rfl
  | .neg f => by
    show (!evV (rdV (asg x) vs) (subF pre f)) = !evV (rdV (asg (pre ++ x)) vs) f
    rw [ev_subF x vs pre f]
  | .and f g => by
    show (evV (rdV (asg x) vs) (subF pre f) && evV (rdV (asg x) vs) (subF pre g)) =
      (evV (rdV (asg (pre ++ x)) vs) f && evV (rdV (asg (pre ++ x)) vs) g)
    rw [ev_subF x vs pre f, ev_subF x vs pre g]
  | .or f g => by
    show (evV (rdV (asg x) vs) (subF pre f) || evV (rdV (asg x) vs) (subF pre g)) =
      (evV (rdV (asg (pre ++ x)) vs) f || evV (rdV (asg (pre ++ x)) vs) g)
    rw [ev_subF x vs pre f, ev_subF x vs pre g]

theorem gates_sv : forall (pre : List Bool) (i : Nat), gatesV (sv pre i) = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: pre, i + 1 => gates_sv pre i

theorem gates_subF (pre : List Bool) : forall g : FmV (Sum Nat Nat), gatesV (subF pre g) = gatesV g
  | .var (.inl i) => gates_sv pre i
  | .var (.inr _) => rfl
  | .cst _ => rfl
  | .neg f => gates_subF pre f
  | .and f g => by
    show gatesV (subF pre f) + gatesV (subF pre g) + 1 = gatesV f + gatesV g + 1
    rw [gates_subF pre f, gates_subF pre g]
  | .or f g => by
    show gatesV (subF pre f) + gatesV (subF pre g) + 1 = gatesV f + gatesV g + 1
    rw [gates_subF pre f, gates_subF pre g]

theorem acc_sub (x pre : List Bool) : forall (C : Circ) (vs : List Bool),
    accC (asg x) vs (C.map (subF pre)) = accC (asg (pre ++ x)) vs C
  | [], _ => rfl
  | g :: C, vs => by
    show accC (asg x) (vs ++ [evV (rdV (asg x) vs) (subF pre g)]) (C.map (subF pre)) =
      accC (asg (pre ++ x)) (vs ++ [evV (rdV (asg (pre ++ x)) vs) g]) C
    rw [ev_subF x vs pre g, acc_sub x pre C]

theorem size_sub (pre : List Bool) : forall C : Circ, sizeC (C.map (subF pre)) = sizeC C
  | [] => rfl
  | g :: C => by
    show gatesV (subF pre g) + 1 + sizeC (C.map (subF pre)) = gatesV g + 1 + sizeC C
    rw [gates_subF, size_sub pre C]

/-- **P/poly is closed under fixing a polynomially long prefix.** -/
theorem ppoly_prefix (L : List Bool -> Bool) (pre : Nat -> List Bool) (q : PE) (hq : forall n, (pre n).length <= pe q n)
    (h : InPpoly L) : InPpoly (fun x => L (pre x.length ++ x)) := by
  have ⟨e, hf⟩ := h
  refine ⟨comp e (.add q .x), fun n => ?_⟩
  have ⟨C, o, hs, hv⟩ := hf ((pre n).length + n)
  refine ⟨C.map (subF (pre n)), o, ?_, ?_⟩
  · rw [size_sub, pe_comp]
    exact Nat.le_trans hs (pe_mono _ _ (Nat.add_le_add_right (hq n) n) e)
  · intro x hx
    show rdW (accC (asg x) [] (C.map (subF (pre n)))) o = L (pre x.length ++ x)
    rw [acc_sub, hx]
    exact hv (pre n ++ x) (by rw [len_app, hx])

theorem size_snoc (g : FmV (Sum Nat Nat)) : forall C : Circ, sizeC (C ++ [g]) = sizeC C + (gatesV g + 1)
  | [] => Nat.zero_add _ |>.symm
  | h :: C => by
    show gatesV h + 1 + sizeC (C ++ [g]) = gatesV h + 1 + sizeC C + (gatesV g + 1)
    rw [size_snoc g C]
    generalize gatesV h = a; generalize sizeC C = b; generalize gatesV g = c; lib_nat

/-- **P/poly is closed under complement.** -/
theorem ppoly_neg (L : List Bool -> Bool) (h : InPpoly L) : InPpoly (fun x => !L x) := by
  have ⟨e, hf⟩ := h
  refine ⟨.add e (.c 1), fun n => ?_⟩
  have ⟨C, o, hs, hv⟩ := hf n
  refine ⟨C ++ [FmV.neg (FmV.var (Sum.inr o))], C.length, ?_, ?_⟩
  · rw [size_snoc]
    exact Nat.add_le_add_right hs 1
  · intro x hx
    rw [evalC_app]
    show rdW (evalC (asg x) C ++ [!(rdW (evalC (asg x) C) o)]) C.length = !L x
    have hl : (evalC (asg x) C).length = C.length := by
      show (accC (asg x) [] C).length = C.length
      rw [len_accC]; exact Nat.zero_add _
    rw [← hl, Found.Pnp2519.rdW_last, hv x hx]

end Found.Pnp2521

#print axioms Found.Pnp2521.ev_sv
#print axioms Found.Pnp2521.ev_subF
#print axioms Found.Pnp2521.gates_sv
#print axioms Found.Pnp2521.gates_subF
#print axioms Found.Pnp2521.acc_sub
#print axioms Found.Pnp2521.size_sub
#print axioms Found.Pnp2521.ppoly_prefix
#print axioms Found.Pnp2521.size_snoc
#print axioms Found.Pnp2521.ppoly_neg
