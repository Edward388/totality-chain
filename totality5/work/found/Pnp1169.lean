/-
  T330 piece 1169. found/Pnp1169 -- the scanning cost of a program is linear in its code length
  (route (a)-2, PNP_MAP note 91 progress 8, step (s1): costP P <= 41 |encP P s|, and each field of
  each instruction, the program length and S0of P are at most |encP P s|; these are the inputs of
  the polynomial bounds on the per-step costs cOk, qK and cbOf of the universal check).

  len_unAs', costF_le, len_encI, len_encP, costP_le, len_le.
    * len_unAs', costF_le, len_encI, len_encP, costP_le, len_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp847

namespace Found.Pnp1169

open Found.Pnp774 (IIns)
open Found.Pnp822 (encI encP)
open Found.Pnp843 (unAs lenF costF len_unA)
open Found.Pnp844 (flds hdrB encI_split)
open Found.Pnp847 (costP)

theorem len_unAs' (rest : List Bool) : forall l : List Nat, (unAs l rest).length = rest.length + lenF l
  | [] => rfl
  | a :: l => by
    show (Found.Pnp760.unA a (unAs l rest)).length = rest.length + (a + 1 + lenF l)
    rw [len_unA, len_unAs' rest l]
    lib_nat

theorem costF_le : forall l : List Nat, costF l <= 12 * lenF l
  | [] => Nat.le_refl 0
  | a :: l => by
    show 12 * a + 10 + costF l <= 12 * (a + 1 + lenF l)
    have h := costF_le l
    have e : 12 * (a + 1 + lenF l) = 12 * a + 12 + 12 * lenF l := by lib_nat
    rw [e]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 10))) _) h

theorem len_hdr : forall i : IIns, (hdrB i).length <= 3
  | .base (.push _ _) => Nat.le_refl 3
  | .base (.pop _ _ _ _) => Nat.le_succ 2
  | .base (.jmp _) => Nat.le_succ 2
  | .rdx _ _ _ _ _ => Nat.le_succ 2

theorem len_encI (i : IIns) (s : List Bool) : (encI i s).length = (hdrB i).length + (s.length + lenF (flds i)) := by
  rw [encI_split, Found.Pnp650.len_app, len_unAs']

/-- The code of i :: p is longer than that of p by 1 + |hdr| + lenF. -/
theorem len_encP (i : IIns) (p : List IIns) (s : List Bool) :
    (encP (i :: p) s).length = (encP p s).length + (1 + (hdrB i).length + lenF (flds i)) := by
  show (encI i (encP p s)).length + 1 = _
  rw [len_encI]
  lib_nat

theorem costP_le (s : List Bool) : forall P : List IIns, costP P <= 41 * (encP P s).length
  | [] => Nat.zero_le _
  | i :: p => by
    show costF (flds i) + 41 + costP p <= 41 * (encP (i :: p) s).length
    rw [len_encP]
    have h1 := costF_le (flds i)
    have h2 := costP_le s p
    have e : 41 * ((encP p s).length + (1 + (hdrB i).length + lenF (flds i))) =
        41 * lenF (flds i) + 41 + 41 * (hdrB i).length + 41 * (encP p s).length := by lib_nat
    rw [e]
    have h3 : costF (flds i) + 41 <= 41 * lenF (flds i) + 41 + 41 * (hdrB i).length :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_of_lt
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self 12) (Nat.le_add_right 13 28))))) 41) (Nat.le_add_right _ _)
    exact Nat.add_le_add h3 h2

/-- The program length is below its code length. -/
theorem len_le (s : List Bool) : forall P : List IIns, P.length <= (encP P s).length
  | [] => Nat.zero_le _
  | i :: p => by
    show p.length + 1 <= (encP (i :: p) s).length
    rw [len_encP]
    exact Nat.add_le_add (len_le s p) (Nat.le_add_right 1 _ |> fun h => Nat.le_trans h (Nat.le_add_right _ _))

end Found.Pnp1169

#print axioms Found.Pnp1169.len_unAs'
#print axioms Found.Pnp1169.costF_le
#print axioms Found.Pnp1169.len_hdr
#print axioms Found.Pnp1169.len_encI
#print axioms Found.Pnp1169.len_encP
#print axioms Found.Pnp1169.costP_le
#print axioms Found.Pnp1169.len_le
