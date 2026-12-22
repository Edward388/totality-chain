/-
  T330 piece 2472. found/Pnp2472 -- W37 tool (g), step 2: MOD_2 of AND_k gates are sparse atoms.
  Walls avoided: B6/W38, W41, W8 (as Pnp2471). Over F_3: an AND of literals is the product of 2 + eps chi_i, a sum of
  2^k characters (and_ok); a MOD_2 gate over m such terms is 2 + prod_j (1 + AND_j) (pm b = 1 + emb b), a sum of
  1 + prod_j (2^(k_j) + 1) characters (mod2and_ok, len_mod). So a MOD_2 of m AND_k gates is a Pnp2471 atom of length at
  most 1 + (2^k + 1)^m (len_bound), and Pnp2471.cg_size applies to MOD_3/AND/OR/NOT formulas over MOD_2 o AND_k.
    * litL, andRep, and_ok, len_and, ands, xorRep, modRep, pm_emb, sum_one, xor_ok, mod2and_ok, VT, lenT, len_xor,
      len_mod, KL, len_bound, atomM, atomM_ok.
  CIC dependence: none.
-/
import found.Pnp2471
import lib.Semi
namespace Found.Pnp2472
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA allA)
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (prodL len_prod)
open Found.Pnp2468 (chiF emb pm ind gl litA VL xorL ev_gate emb_pm pm_xor)
open Found.Pnp2469 (E sumF sumF_prod chiE)

/-- The two characters of a literal. -/
def litL (l : Prod Bool Nat) : List (Prod Z3 (Nat -> Bool)) := [(a2, E), (cond l.1 a1 a2, ind l.2)]

def andRep : List (Prod Bool Nat) -> List (Prod Z3 (Nat -> Bool))
  | [] => [(a1, E)]
  | l :: r => prodL (litL l) (andRep r)

theorem lit_ok (n : Nat) (x : Nat -> Bool) (l : Prod Bool Nat) (h : l.2 < n) :
    emb (evA x (litA l)) = sumF n (litL l) x := by
  cases l with
  | mk s i => exact Found.Pnp2469.rep_ok n x (.lit s i) h

theorem and_ok (n : Nat) (x : Nat -> Bool) : forall g : List (Prod Bool Nat), VL n g ->
    emb (allA x (gl g)) = sumF n (andRep g) x
  | [], _ => by show a1 = zadd (zmul a1 (chiF n E x)) a0; rw [chiE]; rfl
  | l :: r, hv => by
    show emb (evA x (litA l) && allA x (gl r)) = sumF n (prodL (litL l) (andRep r)) x
    rw [Found.Pnp2469.emb_andb, sumF_prod, lit_ok n x l hv.1, and_ok n x r hv.2]

theorem len_and : forall g : List (Prod Bool Nat), (andRep g).length = 2 ^ g.length
  | [] => rfl
  | _ :: r => by
    show (prodL _ (andRep r)).length = 2 ^ (r.length + 1)
    rw [len_prod, len_and r, Nat.pow_succ, Nat.mul_comm]; rfl

/-- The AND terms of a MOD_2 gate. -/
def ands : List (List (Prod Bool Nat)) -> AFL
  | [] => .nil
  | g :: T => .cons (.andG (gl g)) (ands T)

def xorRep : List (List (Prod Bool Nat)) -> List (Prod Z3 (Nat -> Bool))
  | [] => [(a1, E)]
  | g :: T => prodL ((a1, E) :: andRep g) (xorRep T)

def modRep (T : List (List (Prod Bool Nat))) : List (Prod Z3 (Nat -> Bool)) := (a2, E) :: xorRep T

theorem pm_emb : forall b : Bool, pm b = zadd a1 (emb b) := by intro b; cases b <;> rfl

theorem sum_one (n : Nat) (x : Nat -> Bool) (c : Z3) (L : List (Prod Z3 (Nat -> Bool))) :
    sumF n ((c, E) :: L) x = zadd c (sumF n L x) := by
  show zadd (zmul c (chiF n E x)) (sumF n L x) = zadd c (sumF n L x)
  rw [chiE]; cases c <;> rfl

def VT (n : Nat) : List (List (Prod Bool Nat)) -> Prop
  | [] => True
  | g :: T => VL n g /\ VT n T

theorem xor_ok (n : Nat) (x : Nat -> Bool) : forall T : List (List (Prod Bool Nat)), VT n T ->
    pm (xorL x (ands T)) = sumF n (xorRep T) x
  | [], _ => by show a1 = zadd (zmul a1 (chiF n E x)) a0; rw [chiE]; rfl
  | g :: T, hv => by
    show pm (xor (allA x (gl g)) (xorL x (ands T))) = sumF n (prodL ((a1, E) :: andRep g) (xorRep T)) x
    rw [pm_xor, sumF_prod, sum_one, xor_ok n x T hv.2, pm_emb, and_ok n x g hv.1]

/-- **A MOD_2 of AND gates is an exact F_3 character sum.** -/
theorem mod2and_ok (n : Nat) (x : Nat -> Bool) (T : List (List (Prod Bool Nat))) (hv : VT n T) :
    emb (evA x (.modG 2 (ands T))) = sumF n (modRep T) x := by
  rw [ev_gate, emb_pm, xor_ok n x T hv]
  exact (sum_one n x a2 _).symm

def lenT : List (List (Prod Bool Nat)) -> Nat
  | [] => 1
  | g :: T => (2 ^ g.length + 1) * lenT T

theorem len_xor : forall T : List (List (Prod Bool Nat)), (xorRep T).length = lenT T
  | [] => rfl
  | g :: T => by
    show (prodL ((a1, E) :: andRep g) (xorRep T)).length = (2 ^ g.length + 1) * lenT T
    rw [len_prod, len_xor T]
    show ((andRep g).length + 1) * lenT T = _
    rw [len_and]

theorem len_mod (T : List (List (Prod Bool Nat))) : (modRep T).length = lenT T + 1 :=
  congrArg Nat.succ (len_xor T)

/-- Every term has at most k literals. -/
def KL (k : Nat) : List (List (Prod Bool Nat)) -> Prop
  | [] => True
  | g :: T => g.length <= k /\ KL k T

theorem len_bound (k : Nat) : forall T : List (List (Prod Bool Nat)), KL k T -> lenT T <= (2 ^ k + 1) ^ T.length
  | [], _ => Nat.le_refl 1
  | g :: T, h => by
    show (2 ^ g.length + 1) * lenT T <= (2 ^ k + 1) ^ (T.length + 1)
    rw [Nat.pow_succ, Nat.mul_comm ((2 ^ k + 1) ^ T.length)]
    exact Nat.mul_le_mul (Nat.succ_le_succ (Found.Pnp2470.pw_le 2 (Nat.le_succ 1) _ _ h.1)) (len_bound k T h.2)

/-- The Pnp2471 atom of a MOD_2 o AND gate. -/
def atomM (T : List (List (Prod Bool Nat))) : Found.Pnp2471.CG := .atom (.modG 2 (ands T)) (modRep T)

/-- **MOD_2 o AND_k atoms**: valid over the first n bits, of length at most (2^k+1)^m + 1. -/
theorem atomM_ok (n k : Nat) (T : List (List (Prod Bool Nat))) (hv : VT n T) (hk : KL k T) :
    Found.Pnp2471.VG n (atomM T) /\ (modRep T).length <= (2 ^ k + 1) ^ T.length + 1 :=
  ⟨fun x => mod2and_ok n x T hv, by rw [len_mod]; exact Nat.succ_le_succ (len_bound k T hk)⟩

end Found.Pnp2472

#print axioms Found.Pnp2472.lit_ok
#print axioms Found.Pnp2472.and_ok
#print axioms Found.Pnp2472.len_and
#print axioms Found.Pnp2472.pm_emb
#print axioms Found.Pnp2472.sum_one
#print axioms Found.Pnp2472.xor_ok
#print axioms Found.Pnp2472.mod2and_ok
#print axioms Found.Pnp2472.len_xor
#print axioms Found.Pnp2472.len_mod
#print axioms Found.Pnp2472.len_bound
#print axioms Found.Pnp2472.atomM_ok
