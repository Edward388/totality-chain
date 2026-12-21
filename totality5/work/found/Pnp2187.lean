/-
  T330 piece 2187. found/Pnp2187 -- the bits of a unary value are computed (4th cell, hNo step H5: binT
  (t+1) v of the advice-bit checker, the t+1 low bits of a field index, least significant first).

  md, dv, bitN, binT are copies of LibMod.md/dv and of the definitions in totality4 lib/acc/AccHadAgree.
  One more unit is one increment of the bit list (binT_succ, by the two cases of md 2 v), and the zero
  value is the zero word, so binT t v is v increments of the zero word of width t: Owf308.binB t v
  (binT_binB). Pnp303.cf_binU computes that when the width is at most the input length (cf_binT).
    * md, dv, bitN, binT, md2_cases, md2_0, md2_1, binT_zero, binT_succ, iter_succ', binT_binB, cf_binT.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2186
import found.Pnp303

namespace Found.Pnp2187

set_option autoImplicit false

open Found.Pnp23 (tr)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_ext)
open Found.Owf308 (inc binB)

def md (n : Nat) : Nat -> Nat
  | 0 => 0
  | a + 1 => cond (Nat.beq (md n a + 1) n) 0 (md n a + 1)

def dv (n : Nat) : Nat -> Nat
  | 0 => 0
  | a + 1 => cond (Nat.beq (md n a + 1) n) (dv n a + 1) (dv n a)

def bitN : Nat -> Bool
  | 0 => false
  | _ + 1 => true

def binT : Nat -> Nat -> List Bool
  | 0, _ => []
  | t + 1, v => bitN (md 2 v) :: binT t (dv 2 v)

theorem md2_cases : forall v : Nat, md 2 v = 0 \/ md 2 v = 1
  | 0 => Or.inl rfl
  | v + 1 => by
    cases md2_cases v with
    | inl h =>
      apply Or.inr
      show cond (Nat.beq (md 2 v + 1) 2) 0 (md 2 v + 1) = 1
      rw [h]
      rfl
    | inr h =>
      apply Or.inl
      show cond (Nat.beq (md 2 v + 1) 2) 0 (md 2 v + 1) = 0
      rw [h]
      rfl

theorem md2_0 (v : Nat) (h : md 2 v = 0) : md 2 (v + 1) = 1 /\ dv 2 (v + 1) = dv 2 v := by
  constructor
  · show cond (Nat.beq (md 2 v + 1) 2) 0 (md 2 v + 1) = 1
    rw [h]
    rfl
  · show cond (Nat.beq (md 2 v + 1) 2) (dv 2 v + 1) (dv 2 v) = dv 2 v
    rw [h]
    rfl

theorem md2_1 (v : Nat) (h : md 2 v = 1) : md 2 (v + 1) = 0 /\ dv 2 (v + 1) = dv 2 v + 1 := by
  constructor
  · show cond (Nat.beq (md 2 v + 1) 2) 0 (md 2 v + 1) = 0
    rw [h]
    rfl
  · show cond (Nat.beq (md 2 v + 1) 2) (dv 2 v + 1) (dv 2 v) = dv 2 v + 1
    rw [h]
    rfl

theorem binT_zero : forall t : Nat, binT t 0 = Found.Owf20.zs t
  | 0 => rfl
  | t + 1 => by
    show bitN 0 :: binT t 0 = false :: Found.Owf20.zs t
    rw [binT_zero t]
    rfl

theorem binT_succ : forall (t v : Nat), binT t (v + 1) = inc (binT t v)
  | 0, _ => rfl
  | t + 1, v => by
    show bitN (md 2 (v + 1)) :: binT t (dv 2 (v + 1)) = inc (bitN (md 2 v) :: binT t (dv 2 v))
    cases md2_cases v with
    | inl h =>
      have ⟨e1, e2⟩ := md2_0 v h
      rw [e1, e2, h]
      rfl
    | inr h =>
      have ⟨e1, e2⟩ := md2_1 v h
      rw [e1, e2, h, binT_succ t (dv 2 v)]
      rfl

theorem iter_succ' (g : List Bool -> List Bool) : forall (j : Nat) (x : List Bool), iterL g (j + 1) x = g (iterL g j x)
  | 0, _ => rfl
  | j + 1, x => iter_succ' g j (g x)

theorem binT_binB (t : Nat) : forall v : Nat, binT t v = binB t v
  | 0 => by
    rw [binT_zero]
    rfl
  | v + 1 => by
    rw [binT_succ, binT_binB t v]
    show inc (iterL inc v (Found.Owf20.zs t)) = iterL inc (v + 1) (Found.Owf20.zs t)
    rw [iter_succ']

theorem cf_binT (P : List Bool -> Prop) (tf vf : List Bool -> Nat) (ct : CompF P (fun z => tr (tf z)))
    (cv : CompF P (fun z => tr (vf z))) (ht : forall z, P z -> tf z <= z.length) :
    CompF P (fun z => binT (tf z) (vf z)) :=
  cf_ext P _ _ (Found.Pnp303.cf_binU P tf vf ct cv ht) (fun z _ => binT_binB (tf z) (vf z))

end Found.Pnp2187

#print axioms Found.Pnp2187.md
#print axioms Found.Pnp2187.dv
#print axioms Found.Pnp2187.bitN
#print axioms Found.Pnp2187.binT
#print axioms Found.Pnp2187.md2_cases
#print axioms Found.Pnp2187.md2_0
#print axioms Found.Pnp2187.md2_1
#print axioms Found.Pnp2187.binT_zero
#print axioms Found.Pnp2187.binT_succ
#print axioms Found.Pnp2187.iter_succ'
#print axioms Found.Pnp2187.binT_binB
#print axioms Found.Pnp2187.cf_binT
