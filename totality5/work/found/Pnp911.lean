/-
  T330 piece 911. found/Pnp911 -- the greedy search as one pass (route (a)-3: the check on the
  right side of the Karp--Lipton swap computes the greedy assignment; one pass carries the current
  restricted formula and the bits found so far, one decider call and one restriction per bit; this
  is the form a register-machine verifier runs).

  stepG k (psi, bs) asks D on psi with variable k set to true, fixes k to the answer and appends
  it. After k steps from (phi, []) the pass holds phiS phi k and the bits bitS phi j for j < k
  (iterG_eq), so bit j of the list is the greedy bit gA phi j (iterG_bit).
    * stepG, iterG, bitsL; iterG_eq, lstB_snoc_lt, lstB_snoc_eq, len_bitsL, bitsL_lt, iterG_bit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp890
import found.Pnp908

namespace Found.Pnp911

open Found.Pnp890 (phiS bitS gA)
open Found.Pnp908 (lstB)

section
variable {F : Type} (rs : F -> Nat -> Bool -> F) (D : F -> Bool)

def stepG (k : Nat) (st : Prod F (List Bool)) : Prod F (List Bool) :=
  (rs st.1 k (D (rs st.1 k true)), st.2 ++ [D (rs st.1 k true)])

def iterG (phi : F) : Nat -> Prod F (List Bool)
  | 0 => (phi, [])
  | k + 1 => stepG rs D k (iterG phi k)

def bitsL (phi : F) : Nat -> List Bool
  | 0 => []
  | k + 1 => bitsL phi k ++ [bitS rs D phi k]

theorem iterG_eq (phi : F) : forall k, iterG rs D phi k = (phiS rs D phi k, bitsL rs D phi k)
  | 0 => rfl
  | k + 1 => by
    show stepG rs D k (iterG rs D phi k) = _
    rw [iterG_eq phi k]
    rfl

theorem lstB_snoc_lt (b : Bool) : forall (l : List Bool) (j : Nat), j < l.length -> lstB (l ++ [b]) j = lstB l j
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, j + 1, h => lstB_snoc_lt b l j (Nat.lt_of_succ_lt_succ h)

theorem lstB_snoc_eq (b : Bool) : forall l : List Bool, lstB (l ++ [b]) l.length = b
  | [] => rfl
  | _ :: l => lstB_snoc_eq b l

theorem len_bitsL (phi : F) : forall k, (bitsL rs D phi k).length = k
  | 0 => rfl
  | k + 1 => by
    show (bitsL rs D phi k ++ [bitS rs D phi k]).length = k + 1
    rw [Found.Pnp763.len_app', len_bitsL phi k]
    rfl

theorem bitsL_lt (phi : F) : forall (k j : Nat), j < k -> lstB (bitsL rs D phi k) j = bitS rs D phi j
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, j, h => by
    show lstB (bitsL rs D phi k ++ [bitS rs D phi k]) j = _
    cases Nat.lt_or_ge j k with
    | inl lt =>
      rw [lstB_snoc_lt _ _ j (by rw [len_bitsL]; exact lt)]
      exact bitsL_lt phi k j lt
    | inr ge =>
      have e : j = k := Nat.le_antisymm (Nat.le_of_lt_succ h) ge
      have e2 := lstB_snoc_eq (bitS rs D phi k) (bitsL rs D phi k)
      rw [len_bitsL] at e2
      rw [e]; exact e2

theorem iterG_bit (phi : F) (k j : Nat) (h : j < k) : lstB (iterG rs D phi k).2 j = gA rs D phi j := by
  rw [iterG_eq]
  exact bitsL_lt rs D phi k j h

end

end Found.Pnp911

#print axioms Found.Pnp911.iterG_eq
#print axioms Found.Pnp911.lstB_snoc_lt
#print axioms Found.Pnp911.lstB_snoc_eq
#print axioms Found.Pnp911.len_bitsL
#print axioms Found.Pnp911.bitsL_lt
#print axioms Found.Pnp911.iterG_bit
