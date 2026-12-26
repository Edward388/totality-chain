/-
  T330 piece 2822. found/Pnp2822 -- H67 path (i), piece K6f-23f1: the output wire can be taken inside the circuit.
  The round construction asks that each counter circuit's output wire o lies inside the circuit (o < |C|), but a
  P/poly family only promises a correct value at o. A wire past the end reads false, so if o >= |C| we append one
  constant-false wire and point at it (fixO). The value read is unchanged (fixO_val), the wire is now inside
  (fixO_lt), and the size grows by at most one (fixO_size).
    * blt_true, blt_false, rdW_last, len_evalC, fixO, fixO_lt, fixO_val, fixO_size.
  CIC dependence: none.
-/
import found.Pnp2821
namespace Found.Pnp2822
set_option autoImplicit false
open Found.Pnp679 (Circ rdW evalC sizeC)
open Found.Pnp314 (FmV)

theorem blt_true (a b : Nat) (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem blt_false : forall (a b : Nat), Nat.blt a b = false -> b <= a
  | _, 0, _ => Nat.zero_le _
  | 0, _ + 1, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (blt_false a b h)

theorem rdW_last : forall (vs : List Bool) (v : Bool), rdW (vs ++ [v]) vs.length = v
  | [], _ => rfl
  | _ :: vs, v => rdW_last vs v

theorem len_evalC (x : Nat -> Bool) (C : Circ) : (evalC x C).length = C.length :=
  (Found.Pnp679.len_accC x [] C).trans (Nat.zero_add _)

/-- Point the output at a wire inside the circuit. -/
def fixO (Co : Prod Circ Nat) : Prod Circ Nat :=
  cond (Nat.blt Co.2 Co.1.length) Co (Co.1 ++ [FmV.cst false], Co.1.length)

theorem fixO_lt (Co : Prod Circ Nat) : (fixO Co).2 < (fixO Co).1.length := by
  unfold fixO
  cases h : Nat.blt Co.2 Co.1.length with
  | true => exact blt_true _ _ h
  | false =>
    show Co.1.length < (Co.1 ++ [FmV.cst false]).length
    rw [Found.Pnp650.len_app]
    exact Nat.lt_succ_self _

/-- **Same value at the new output wire.** -/
theorem fixO_val (x : Nat -> Bool) (Co : Prod Circ Nat) : rdW (evalC x (fixO Co).1) (fixO Co).2 = rdW (evalC x Co.1) Co.2 := by
  unfold fixO
  cases h : Nat.blt Co.2 Co.1.length with
  | true => rfl
  | false =>
    show rdW (evalC x (Co.1 ++ [FmV.cst false])) Co.1.length = rdW (evalC x Co.1) Co.2
    rw [Found.Pnp679.evalC_app]
    show rdW (evalC x Co.1 ++ [false]) Co.1.length = rdW (evalC x Co.1) Co.2
    rw [Found.Pnp2732.rdW_ge (evalC x Co.1) Co.2 (by rw [len_evalC]; exact blt_false _ _ h)]
    have e := rdW_last (evalC x Co.1) false
    rw [len_evalC] at e
    exact e

theorem fixO_size (Co : Prod Circ Nat) : sizeC (fixO Co).1 <= sizeC Co.1 + 1 := by
  unfold fixO
  cases h : Nat.blt Co.2 Co.1.length with
  | true => exact Nat.le_succ _
  | false =>
    show sizeC (Co.1 ++ [FmV.cst false]) <= sizeC Co.1 + 1
    rw [Found.Pnp2609.sizeC_app]
    exact Nat.le_refl _

end Found.Pnp2822

#print axioms Found.Pnp2822.blt_true
#print axioms Found.Pnp2822.blt_false
#print axioms Found.Pnp2822.rdW_last
#print axioms Found.Pnp2822.len_evalC
#print axioms Found.Pnp2822.fixO_lt
#print axioms Found.Pnp2822.fixO_val
#print axioms Found.Pnp2822.fixO_size
