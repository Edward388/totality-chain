/-
  T330 piece 2732. found/Pnp2732 -- H67 path (i), piece K6f-18f: normalized counter circuits.
  The round circuit theorems ask that the output wire of each counter circuit lies inside the circuit (ho). A circuit
  whose output index is past its end reads false (rdW_ge); nrm replaces such a circuit by the one-gate constant-false
  circuit, which reads the same value (nrm_val), has its output inside (nrm_lt) and costs at most one more (nrm_size).
  So the normalized choice nrmF Cf keeps the local spec (lspec_nrm) and meets ho, and from the bounded choice of the
  P/poly hypothesis (Pnp2682.CSpecB) it has both at every m < M and every question shorter than Qb (nrm_of_B).
    * rdW_ge, nrm, nrmF, nrm_lt, nrm_val, nrm_size, lspec_nrm, nrm_of_B.
  CIC dependence: none.
-/
import found.Pnp2731
namespace Found.Pnp2732
set_option autoImplicit false
open Found.Pnp314 (FmV gatesV)
open Found.Pnp679 (Circ rdW evalC sizeC)

theorem rdW_ge : forall (vs : List Bool) (w : Nat), vs.length ≤ w -> rdW vs w = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: vs, w + 1, h => rdW_ge vs w (Nat.le_of_succ_le_succ h)

/-- The normalized circuit: itself if its output is inside, else one constant false gate. -/
def nrm (C : Prod Circ Nat) : Prod Circ Nat :=
  cond (Nat.blt C.2 C.1.length) C ([FmV.cst false], 0)

def nrmF (Cf : Nat -> Nat -> Prod Circ Nat) (m qd : Nat) : Prod Circ Nat := nrm (Cf m qd)

theorem nrm_lt (C : Prod Circ Nat) : (nrm C).2 < (nrm C).1.length := by
  unfold nrm
  cases e : Nat.blt C.2 C.1.length with
  | true => exact Nat.le_of_ble_eq_true e
  | false => exact Nat.zero_lt_one

theorem nrm_val (x : Nat -> Bool) (C : Prod Circ Nat) : rdW (evalC x (nrm C).1) (nrm C).2 = rdW (evalC x C.1) C.2 := by
  unfold nrm
  cases e : Nat.blt C.2 C.1.length with
  | true => rfl
  | false =>
    show false = _
    have hge : C.1.length ≤ C.2 := by
      cases Nat.lt_or_ge C.2 C.1.length with
      | inl h =>
        have e' : Nat.ble (C.2 + 1) C.1.length = false := e
        rw [Nat.ble_eq_true_of_le h] at e'
        exact Bool.noConfusion e'
      | inr h => exact h
    rw [rdW_ge _ _ (by rw [Found.Pnp2697.len_evalC]; exact hge)]

theorem nrm_size (C : Prod Circ Nat) : sizeC (nrm C).1 ≤ sizeC C.1 + 1 := by
  unfold nrm
  cases Nat.blt C.2 C.1.length with
  | true => exact Nat.le_succ _
  | false => exact Nat.le_add_left 1 _

theorem lspec_nrm (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (m : Nat)
    (q : Prod (List (List Bool)) (List Bool)) (h : Found.Pnp2727.LSpec n L l f Cf m q) :
    Found.Pnp2727.LSpec n L l f (nrmF Cf) m q := by
  intro s t hs ht
  unfold nrmF
  rw [nrm_val]
  exact h s t hs ht

/-- **The normalized bounded choice meets the local spec and the output bound.** -/
theorem nrm_of_B (e : Found.Pnp3.PE) (n L l M Qb : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat)
    (hC : Found.Pnp2682.CSpecB e n L l f M Qb Cf) (m : Nat) (hm : m < M) (q : Prod (List (List Bool)) (List Bool))
    (hq : (Found.Pnp2679.Qof f q).length < Qb) :
    Found.Pnp2727.LSpec n L l f (nrmF Cf) m q /\
    (nrmF Cf m (Found.Pnp2679.Qof f q).length).2 < (nrmF Cf m (Found.Pnp2679.Qof f q).length).1.length /\
    sizeC (nrmF Cf m (Found.Pnp2679.Qof f q).length).1 ≤
      Found.Pnp3.pe e (Found.Pnp2677.hInLen l L n m (Found.Pnp2679.Qof f q).length (l * L + 1) (m * (l * L + 1)) m) + 1 :=
  ⟨lspec_nrm n L l f Cf m q (Found.Pnp2727.lspec_of_B e n L l M Qb f Cf hC m hm q hq), nrm_lt _,
    Nat.le_trans (nrm_size _) (Nat.add_le_add_right (hC m (Found.Pnp2679.Qof f q).length hm hq).1 1)⟩

end Found.Pnp2732

#print axioms Found.Pnp2732.rdW_ge
#print axioms Found.Pnp2732.nrm_lt
#print axioms Found.Pnp2732.nrm_val
#print axioms Found.Pnp2732.nrm_size
#print axioms Found.Pnp2732.lspec_nrm
#print axioms Found.Pnp2732.nrm_of_B
