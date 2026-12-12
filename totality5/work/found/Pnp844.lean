/-
  T330 piece 844. found/Pnp844 -- the header and fields of an instruction code, and one skip path
  (route (a)-2, route R1: after the tag bits are read, an instruction is skipped by a few INC
  blocks over its header and a chain of field skips).

  encI ins rest = hdrB ins ++ unAs (flds ins) rest: the header is the two tag bits (and the data
  bit of a push), the fields are its numbers (encI_split). PathAt: cI INC blocks at P, the
  field-skip chain of Pnp843 for n fields at P + 7 cI and a jump to X after it. From the position
  cI below |pre| in the string pre ++ unAs l rest, the path reaches X with the position at
  |pre| + lenF l; steps plus 6 ones (y i) are at most 9 cI + costF l + 1 + 6 ones (x i)
  (path_run).
    * hdrB, flds, PathAt; encI_split, path_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp843

namespace Found.Pnp844

open Found.Pnp20 (Ins)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp822 (encI)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp)
open Found.Pnp804 (IIncChain)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp843 (unAs lenF costF FieldsAt fields_run)

def hdrB : IIns -> List Bool
  | .base (.push _ b) => [false, false, b]
  | .base (.pop _ _ _ _) => [false, true]
  | .base (.jmp _) => [true, false]
  | .rdx _ _ _ _ _ => [true, true]

def flds : IIns -> List Nat
  | .base (.push r _) => [r]
  | .base (.pop r e z w) => [r, e, z, w]
  | .base (.jmp l) => [l]
  | .rdx k i e z w => [k, i, e, z, w]

theorem encI_split (rest : List Bool) : forall ins : IIns, encI ins rest = hdrB ins ++ unAs (flds ins) rest
  | .base (.push _ _) => rfl
  | .base (.pop _ _ _ _) => rfl
  | .base (.jmp _) => rfl
  | .rdx _ _ _ _ _ => rfl

structure PathAt (q : List IIns) (P k i c t X cI n : Nat) : Prop where
  ch : IIncChain q P i t cI
  fl : FieldsAt q (P + 7 * cI) k i c t n
  jx : inthI q (P + 7 * cI + 17 * n) = some (.base (.jmp X))

theorem path_run (xs : List (List Bool)) (q : List IIns) (P k i c t X cI : Nat)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (l : List Nat) (rest pre : List Bool) (h : PathAt q P k i c t X cI l.length)
    (hk : nthS xs k = some (pre ++ unAs l rest)) (x : Nat -> List Bool) (hx : binV (x i) + cI = pre.length)
    (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 9 * cI + costF l + 1 + 6 * ones (x i) /\
      IRuns xs q N P x X y /\ binV (y i) = pre.length + lenF l /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit cI P (x i) x h.ch rfl ht
  obtain ⟨N2, y2, b2, R2, i2, _, t2, k2⟩ :=
    fields_run xs q k i c t hic htc hit rest l (P + 7 * cI) pre y1 h.fl hk (by rw [i1]; exact hx) t1
  have R3 := irun1_jmp xs q (P + 7 * cI + 17 * l.length) X h.jx y2
  refine ⟨N1 + N2 + 1, y2, ?_, iruns_seq xs q _ 1 P _ X x y2 y2 (iruns_seq xs q _ _ P (P + 7 * cI) _ x y1 y2 R1 R2) R3,
    i2, t2, ?_⟩
  · have s := Nat.add_le_add b1 b2
    have e1 : N1 + 6 * ones (y1 i) + (N2 + 6 * ones (y2 i)) = N1 + N2 + 6 * ones (y2 i) + 6 * ones (y1 i) := by lib_nat
    have e2 : 9 * cI + 6 * ones (x i) + (costF l + 6 * ones (y1 i)) =
        9 * cI + costF l + 6 * ones (x i) + 6 * ones (y1 i) := by lib_nat
    rw [e1, e2] at s
    have s' := Nat.add_le_add_right (Found.Pnp834.le_cancel_r _ _ _ s) 1
    have e3 : N1 + N2 + 6 * ones (y2 i) + 1 = N1 + N2 + 1 + 6 * ones (y2 i) := by lib_nat
    have e4 : 9 * cI + costF l + 6 * ones (x i) + 1 = 9 * cI + costF l + 1 + 6 * ones (x i) := by lib_nat
    rw [e3, e4] at s'
    exact s'
  · intro r ri rc rt
    rw [k2 r ri rc rt]
    exact k1 r ri rt

end Found.Pnp844

#print axioms Found.Pnp844.encI_split
#print axioms Found.Pnp844.path_run
