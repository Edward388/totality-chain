/-
  T330 piece 2986. found/Pnp2986 -- cell 3, step C3-7 (s3, TL5a): basic operations as TL terms.
  The operations are term builders in any context: the step of a recursion refers only to its own new variables, so no
  weakening is needed. addT, predT, subT, isZT, bleT, bltT, beqT, andT, orT, notT have the meanings +, pred, truncated
  -, (= 0), Nat.ble, Nat.blt, Nat.beq, and, or, not (den_* lemmas, by induction on the recursion argument).
    * addT, predT, subT, isZT, bleT, bltT, andT, orT, notT, beqT, nrec_add, den_add, ncase_pred, den_pred, nrec_sub,
      den_sub, sub_succ2, zero_sub', ble_sub, den_ble, den_blt, den_and, den_or, den_not, ble_beq, den_beq, test_sub.
  CIC dependence: none.
-/
import found.Pnp2968
namespace Found.Pnp2986
set_option autoImplicit false
open Found.Pnp2968

section
variable {G : List Ty}

def addT (a b : Tm G .nat) : Tm G .nat := .natrec b a (.succ (.var .z))
def predT (a : Tm G .nat) : Tm G .nat := .natcase a .zero (.var .z)
def subT (a b : Tm G .nat) : Tm G .nat := .natrec b a (predT (.var .z))
def isZT (a : Tm G .nat) : Tm G .bool := .natcase a .tt .ff
def bleT (a b : Tm G .nat) : Tm G .bool := isZT (subT a b)
def bltT (a b : Tm G .nat) : Tm G .bool := bleT (.succ a) b
def andT (x y : Tm G .bool) : Tm G .bool := .ite x y .ff
def orT (x y : Tm G .bool) : Tm G .bool := .ite x .tt y
def notT (x : Tm G .bool) : Tm G .bool := .ite x .ff .tt
def beqT (a b : Tm G .nat) : Tm G .bool := andT (bleT a b) (bleT b a)

theorem nrec_add (x : Nat) : forall k : Nat, nrec x (fun _ acc => Nat.succ acc) k = x + k
  | 0 => rfl
  | k + 1 => by
    show Nat.succ (nrec x (fun _ acc => Nat.succ acc) k) = Nat.succ (x + k)
    rw [nrec_add x k]

theorem den_add (a b : Tm G .nat) (r : Env G) : den (addT a b) r = Nat.add (den a r) (den b r) := nrec_add (den a r) (den b r)

theorem ncase_pred : forall k : Nat, ncase 0 (fun i => i) k = Nat.pred k
  | 0 => rfl
  | _ + 1 => rfl

theorem den_pred (a : Tm G .nat) (r : Env G) : den (predT a) r = Nat.pred (den a r) := ncase_pred (den a r)

theorem nrec_sub (x : Nat) : forall k : Nat, nrec x (fun _ acc => ncase 0 (fun i => i) acc) k = x - k
  | 0 => rfl
  | k + 1 => by
    show ncase 0 (fun i => i) (nrec x (fun _ acc => ncase 0 (fun i => i) acc) k) = Nat.pred (x - k)
    rw [nrec_sub x k, ncase_pred]

theorem den_sub (a b : Tm G .nat) (r : Env G) : den (subT a b) r = Nat.sub (den a r) (den b r) := nrec_sub (den a r) (den b r)

theorem sub_succ2 : forall x y : Nat, (x + 1) - (y + 1) = x - y
  | _, 0 => rfl
  | x, y + 1 => by
    show Nat.pred ((x + 1) - (y + 1)) = Nat.pred (x - y)
    rw [sub_succ2 x y]

theorem zero_sub' : forall y : Nat, 0 - y = 0
  | 0 => rfl
  | y + 1 => by
    show Nat.pred (0 - y) = 0
    rw [zero_sub' y]
    rfl

theorem ble_sub : forall x y : Nat, Nat.ble x y = ncase true (fun _ => false) (x - y)
  | 0, y => by rw [zero_sub']; rfl
  | _ + 1, 0 => rfl
  | x + 1, y + 1 => by
    rw [sub_succ2]
    exact ble_sub x y

theorem den_ble (a b : Tm G .nat) (r : Env G) : den (bleT a b) r = Nat.ble (den a r) (den b r) := by
  show ncase true (fun _ => false) (den (subT a b) r) = _
  rw [den_sub]
  exact (ble_sub (den a r) (den b r)).symm

theorem den_blt (a b : Tm G .nat) (r : Env G) : den (bltT a b) r = Nat.blt (den a r) (den b r) :=
  den_ble (.succ a) b r

theorem den_and (x y : Tm G .bool) (r : Env G) : den (andT x y) r = (den x r && den y r) := by
  show bite (den y r) false (den x r) = _
  cases den x r <;> rfl

theorem den_or (x y : Tm G .bool) (r : Env G) : den (orT x y) r = (den x r || den y r) := by
  show bite true (den y r) (den x r) = _
  cases den x r <;> rfl

theorem den_not (x : Tm G .bool) (r : Env G) : den (notT x) r = !(den x r) := by
  show bite false true (den x r) = _
  cases den x r <;> rfl

theorem ble_beq : forall x y : Nat, (Nat.ble x y && Nat.ble y x) = Nat.beq x y
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | x + 1, y + 1 => ble_beq x y

theorem den_beq (a b : Tm G .nat) (r : Env G) : den (beqT a b) r = Nat.beq (den a r) (den b r) := by
  show den (andT (bleT a b) (bleT b a)) r = _
  rw [den_and, den_ble, den_ble]
  exact ble_beq (den a r) (den b r)

end

theorem test_sub : den (G := []) (subT (.succ (.succ (.succ .zero))) (.succ .zero)) .nil = (2 : Nat) := rfl

end Found.Pnp2986

#print axioms Found.Pnp2986.nrec_add
#print axioms Found.Pnp2986.den_add
#print axioms Found.Pnp2986.ncase_pred
#print axioms Found.Pnp2986.den_pred
#print axioms Found.Pnp2986.nrec_sub
#print axioms Found.Pnp2986.den_sub
#print axioms Found.Pnp2986.sub_succ2
#print axioms Found.Pnp2986.zero_sub'
#print axioms Found.Pnp2986.ble_sub
#print axioms Found.Pnp2986.den_ble
#print axioms Found.Pnp2986.den_blt
#print axioms Found.Pnp2986.den_and
#print axioms Found.Pnp2986.den_or
#print axioms Found.Pnp2986.den_not
#print axioms Found.Pnp2986.ble_beq
#print axioms Found.Pnp2986.den_beq
#print axioms Found.Pnp2986.test_sub
