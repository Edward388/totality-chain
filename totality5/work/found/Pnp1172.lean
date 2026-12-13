/-
  T330 piece 1172. found/Pnp1172 -- a program whose fields are all at most B has scanning cost at
  most |P| (60 B + 91) (route (a)-2, PNP_MAP note 91 progress 9, step (s2a): the normal-form field
  condition that the diagonal verifier checks on the code, so that the per-step costs of the
  universal check are bounded by a fixed polynomial in the header values w and K alone).

  FLe, PLe: every field at most B. costF_leB, costP_leB, n_leB.
    * FLe, PLe; len_flds, costF_leB, costP_leB, n_leB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1171

namespace Found.Pnp1172

open Found.Pnp774 (IIns)
open Found.Pnp843 (costF)
open Found.Pnp844 (flds)
open Found.Pnp847 (costP)

def FLe (B : Nat) : List Nat -> Prop
  | [] => True
  | a :: l => a <= B /\ FLe B l

def PLe (B : Nat) : List IIns -> Prop
  | [] => True
  | i :: p => FLe B (flds i) /\ PLe B p

theorem len_flds : forall i : IIns, (flds i).length <= 5
  | .base (.push _ _) => Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))
  | .base (.pop _ _ _ _) => Nat.le_succ 4
  | .base (.jmp _) => Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))
  | .rdx _ _ _ _ _ => Nat.le_refl 5

theorem mulS' (r B : Nat) : (r + 1) * B = B + r * B := by lib_nat

theorem costF_leB (B : Nat) : forall l : List Nat, FLe B l -> costF l <= l.length * (12 * B + 10)
  | [], _ => Nat.zero_le _
  | a :: l, ⟨ha, hl⟩ => by
    show 12 * a + 10 + costF l <= (l.length + 1) * (12 * B + 10)
    rw [mulS' l.length (12 * B + 10)]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 12 ha) 10) (costF_leB B l hl)

theorem e91 (B : Nat) : 5 * (12 * B + 10) + 41 = 60 * B + 91 := by lib_nat

theorem costP_leB (B : Nat) : forall P : List IIns, PLe B P -> costP P <= P.length * (60 * B + 91)
  | [], _ => Nat.zero_le _
  | i :: p, ⟨hi, hp⟩ => by
    show costF (flds i) + 41 + costP p <= (p.length + 1) * (60 * B + 91)
    rw [mulS' p.length (60 * B + 91), <- e91 B]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.le_trans (costF_leB B (flds i) hi)
      (Nat.mul_le_mul_right _ (len_flds i))) 41) (Nat.le_trans (costP_leB B p hp) (Nat.le_of_eq (by rw [e91 B])))

theorem e92 (w B : Nat) : w + w * (60 * B + 91) = w * (60 * B + 92) := by lib_nat

/-- The size n = |P| + costP P of a program of at most w instructions with fields at most B. -/
theorem n_leB (B w : Nat) (P : List IIns) (hP : PLe B P) (hw : P.length <= w) :
    P.length + costP P <= w * (60 * B + 92) := by
  rw [<- e92 w B]
  exact Nat.add_le_add hw (Nat.le_trans (costP_leB B P hP) (Nat.mul_le_mul_right _ hw))

end Found.Pnp1172

#print axioms Found.Pnp1172.len_flds
#print axioms Found.Pnp1172.mulS'
#print axioms Found.Pnp1172.costF_leB
#print axioms Found.Pnp1172.e91
#print axioms Found.Pnp1172.costP_leB
#print axioms Found.Pnp1172.e92
#print axioms Found.Pnp1172.n_leB
