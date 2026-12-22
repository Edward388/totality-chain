/-
  T330 piece 2477. found/Pnp2477 -- W37 tool (o), step 1: a middle MOD_2 gate of bounded fan-in is an exact atom.
  Walls avoided: B6/W38 (the MOD_2 gate is not approximated by F_3 polynomials of its inputs: since (-1)^b = 1 + b over
  F_3, the parity of its inputs is exactly prod_j (1 + g_j)), W44 (exact), W8. The cost is multiplicative in the
  fan-in, like AND/OR, so the remaining wall for middle MOD_2 is its fan-in (W43), not the change of modulus.
  For inputs given as exact character lists (Pnp2471), emb (MOD_2 gate) = 2 + prod_j (1 + g_j) (mod2_ok), a list of
  length at most 1 + prod_j (|g_j| + 1) (len2), packaged as an atom (atom2_ok).
    * xorG, rep2, pB2, xorG_ok, mod2_ok, len_xorG, len2, atom2, atom2_ok.
  CIC dependence: none.
-/
import found.Pnp2476
import lib.Semi
namespace Found.Pnp2477
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA)
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (prodL len_prod)
open Found.Pnp2468 (emb pm xorL ev_gate emb_pm pm_xor)
open Found.Pnp2469 (E sumF sumF_prod)
open Found.Pnp2471 (CG CGL toAG toAGL VG VGL repG repG_ok repG_len bndG)

def xorG : CGL -> List (Prod Z3 (Nat -> Bool))
  | .nil => [(a1, E)]
  | .cons f l => prodL ((a1, E) :: repG f) (xorG l)

def rep2 (l : CGL) : List (Prod Z3 (Nat -> Bool)) := (a2, E) :: xorG l

theorem xorG_ok (n : Nat) (x : Nat -> Bool) : forall l : CGL, VGL n l -> pm (xorL x (toAGL l)) = sumF n (xorG l) x
  | .nil, _ => by show a1 = zadd (zmul a1 (Found.Pnp2468.chiF n E x)) a0; rw [Found.Pnp2469.chiE]; rfl
  | .cons f l, hv => by
    show pm (xor (evA x (toAG f)) (xorL x (toAGL l))) = sumF n (prodL ((a1, E) :: repG f) (xorG l)) x
    rw [pm_xor, sumF_prod, Found.Pnp2475.sumF_one, xorG_ok n x l hv.2, Found.Pnp2475.pm_emb, repG_ok n x f hv.1]

/-- **A MOD_2 gate over exact inputs is exact**: 2 + prod (1 + g_j). -/
theorem mod2_ok (n : Nat) (x : Nat -> Bool) (l : CGL) (hv : VGL n l) :
    emb (evA x (.modG 2 (toAGL l))) = sumF n (rep2 l) x := by
  rw [ev_gate, emb_pm, xorG_ok n x l hv]
  show zadd a2 (sumF n (xorG l) x) = zadd (zmul a2 (Found.Pnp2468.chiF n E x)) (sumF n (xorG l) x)
  rw [Found.Pnp2469.chiE]; rfl

def pB2 : CGL -> Nat
  | .nil => 1
  | .cons f l => (bndG f + 1) * pB2 l

theorem len_xorG : forall l : CGL, (xorG l).length <= pB2 l
  | .nil => Nat.le_refl 1
  | .cons f l => by
    show (prodL ((a1, E) :: repG f) (xorG l)).length <= (bndG f + 1) * pB2 l
    rw [len_prod]
    exact Nat.mul_le_mul (Nat.succ_le_succ (repG_len f)) (len_xorG l)

theorem len2 (l : CGL) : (rep2 l).length <= pB2 l + 1 := Nat.succ_le_succ (len_xorG l)

def atom2 (l : CGL) : CG := .atom (.modG 2 (toAGL l)) (rep2 l)

theorem atom2_ok (n : Nat) (l : CGL) (hv : VGL n l) : VG n (atom2 l) := fun x => mod2_ok n x l hv

end Found.Pnp2477

#print axioms Found.Pnp2477.xorG_ok
#print axioms Found.Pnp2477.mod2_ok
#print axioms Found.Pnp2477.len_xorG
#print axioms Found.Pnp2477.len2
#print axioms Found.Pnp2477.atom2_ok
