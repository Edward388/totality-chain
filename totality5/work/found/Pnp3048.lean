/-
  T330 piece 3048. found/Pnp3048 -- chain 3, step C3-7 s4 (TLA9d): the numbers LmOf R (dpA f) and depth B of window 4's
  closed form as TL terms. A recursion step sees only its own variables, so a fixed operand rides along in the state:
  mulT a b keeps (a * k, a) (den_mulT); LmT R d = pred ((R + 1) d) = LmOf R d (den_LmT). depth B = depthAux B B 0 searches
  the first j with B + 1 <= 2^j; depthT runs that search as a recursion with state ((done, j), (2^j, B)) (stepD,
  iterS); after f steps from ((false, j), (2^j, B)) the j it holds is depthAux B f j (iter_depth, using iter_succ' to
  peel the first step and iter_done for a finished search), so den_depthT. eOfT B = pred (depthT (4B)) = eOf B (den_eOfT).
    * mulT, nrec_mul, den_mulT, LmT, den_LmT, SD, stepD, iterS, iter_succ', iter_done, two_pow, iter_depth, stepT,
      den_stepT, nrec_iterS, depthT, den_depthT, eOfT, den_eOfT.
  CIC dependence: none.
-/
import found.Pnp3046
import lib.acc.AccSymClosedMD
namespace Found.Pnp3048
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (addT predT bleT den_add den_pred den_ble)
open Found.Pnp3046 (numT den_numT)
open LibAccAmpDepth (depthAux depth)
open LibAccSymClosedMD (LmOf eOf)

variable {G : List Ty}

/-- a * b, with a carried in the state. -/
def mulT (a b : Tm G .nat) : Tm G .nat :=
  .fst (.natrec b (.pair .zero a) (.pair (addT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z))))

theorem nrec_mul (a : Nat) : forall k : Nat,
    nrec ((0 : Nat), a) (fun _ s => (Nat.add s.1 s.2, s.2)) k = (a * k, a)
  | 0 => rfl
  | k + 1 => by
    show (Nat.add (nrec ((0 : Nat), a) (fun _ s => (Nat.add s.1 s.2, s.2)) k).1
      (nrec ((0 : Nat), a) (fun _ s => (Nat.add s.1 s.2, s.2)) k).2,
      (nrec ((0 : Nat), a) (fun _ s => (Nat.add s.1 s.2, s.2)) k).2) = (a * (k + 1), a)
    rw [nrec_mul a k]
    rfl

theorem den_mulT (a b : Tm G .nat) (r : Env G) : den (mulT a b) r = Nat.mul (den a r) (den b r) :=
  congrArg Prod.fst ((Found.Pnp2987.nrec_congr (A := Nat × Nat) ((0 : Nat), den a r)
    (fun i s => den (G := Ty.prod .nat .nat :: .nat :: G)
      (.pair (addT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z))) (.cons (t := .prod .nat .nat) s (.cons (t := .nat) i r)))
    (fun _ s => (Nat.add s.1 s.2, s.2))
    (fun i s => congrArg (fun x : Nat => (x, s.2)) (den_add (G := Ty.prod .nat .nat :: .nat :: G) (.fst (.var .z)) (.snd (.var .z))
      (.cons (t := .prod .nat .nat) s (.cons (t := .nat) i r)))) (den b r)).trans (nrec_mul (den a r) (den b r)))

/-- LmOf R d = (R + 1) d - 1. -/
def LmT (R : Nat) (d : Tm G .nat) : Tm G .nat := predT (mulT (numT (R + 1)) d)

theorem den_LmT (R : Nat) (d : Tm G .nat) (r : Env G) : den (LmT R d) r = LmOf R (den d r) := by
  show Nat.pred (den (mulT (numT (R + 1)) d) r) = Nat.sub (Nat.mul (R + 1) (den d r)) 1
  rw [den_mulT, den_numT]
  rfl

/-- the search state ((done, j), (p, B)). -/
abbrev SD : Type := (Bool × Nat) × (Nat × Nat)

def stepD (s : SD) : SD :=
  bite s (bite ((true, s.1.2), s.2) ((false, s.1.2 + 1), (s.2.1 + s.2.1, s.2.2)) (Nat.ble (s.2.2 + 1) s.2.1)) s.1.1

def iterS : Nat -> SD -> SD
  | 0, s => s
  | f + 1, s => stepD (iterS f s)

theorem iter_succ' : forall (f : Nat) (s : SD), iterS (f + 1) s = iterS f (stepD s)
  | 0, _ => rfl
  | f + 1, s => congrArg stepD (iter_succ' f s)

theorem iter_done (j p B : Nat) : forall f : Nat, iterS f ((true, j), (p, B)) = ((true, j), (p, B))
  | 0 => rfl
  | f + 1 => congrArg stepD (iter_done j p B f)

theorem two_pow (j : Nat) : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by
  show 2 ^ j + 2 ^ j = 2 ^ j * 2
  generalize 2 ^ j = P
  lib_nat

theorem iter_depth (B : Nat) : forall (f j : Nat), (iterS f ((false, j), (2 ^ j, B))).1.2 = depthAux B f j
  | 0, _ => rfl
  | f + 1, j => by
    rw [iter_succ']
    show (iterS f (bite ((true, j), (2 ^ j, B)) ((false, j + 1), (2 ^ j + 2 ^ j, B)) (Nat.ble (B + 1) (2 ^ j)))).1.2 =
      (match Nat.ble (B + 1) (2 ^ j) with | true => j | false => depthAux B f (j + 1))
    generalize Nat.ble (B + 1) (2 ^ j) = b
    cases b with
    | true => exact congrArg (fun s : SD => s.1.2) (iter_done j (2 ^ j) B f)
    | false =>
      show (iterS f ((false, j + 1), (2 ^ j + 2 ^ j, B))).1.2 = depthAux B f (j + 1)
      rw [two_pow]
      exact iter_depth B f (j + 1)

abbrev ST : Ty := .prod (.prod .bool .nat) (.prod .nat .nat)

/-- one search step as a term over the state variable. -/
def stepT {H : List Ty} : Tm (ST :: H) ST :=
  .ite (.fst (.fst (.var .z))) (.var .z)
    (.ite (bleT (.succ (.snd (.snd (.var .z)))) (.fst (.snd (.var .z))))
      (.pair (.pair .tt (.snd (.fst (.var .z)))) (.snd (.var .z)))
      (.pair (.pair .ff (.succ (.snd (.fst (.var .z)))))
        (.pair (addT (.fst (.snd (.var .z))) (.fst (.snd (.var .z)))) (.snd (.snd (.var .z))))))

theorem den_stepT {H : List Ty} (s : SD) (r : Env H) : den (stepT (H := H)) (.cons (t := ST) s r) = stepD s := by
  show bite s (bite ((true, s.1.2), s.2) ((false, Nat.succ s.1.2),
    (den (addT (G := ST :: H) (.fst (.snd (.var .z))) (.fst (.snd (.var .z)))) (.cons (t := ST) s r), s.2.2))
    (den (bleT (G := ST :: H) (.succ (.snd (.snd (.var .z)))) (.fst (.snd (.var .z)))) (.cons (t := ST) s r))) s.1.1 = _
  rw [den_ble, den_add]
  rfl

/-- the step of the recursion (the counter variable is not used). -/
def stepN : Tm (ST :: .nat :: G) ST := stepT

theorem nrec_iterS (r : Env G) (s : SD) : forall k : Nat,
    nrec s (fun i acc => den (stepN (G := G)) (.cons (t := ST) acc (.cons (t := .nat) i r))) k = iterS k s
  | 0 => rfl
  | k + 1 => (den_stepT (H := .nat :: G) _ _).trans (congrArg stepD (nrec_iterS r s k))

/-- depth B as a term. -/
def depthT (B : Tm G .nat) : Tm G .nat :=
  .snd (.fst (.natrec B (.pair (.pair .ff .zero) (.pair (.succ .zero) B)) stepN))

theorem den_depthT (B : Tm G .nat) (r : Env G) : den (depthT B) r = depth (den B r) := by
  exact (congrArg (fun s : SD => s.1.2) (nrec_iterS r ((false, 0), (1, den B r)) (den B r))).trans
    (iter_depth (den B r) (den B r) 0)

/-- eOf B = depth (4 B) - 1. -/
def eOfT (B : Tm G .nat) : Tm G .nat := predT (depthT (mulT (numT 4) B))

theorem den_eOfT (B : Tm G .nat) (r : Env G) : den (eOfT B) r = eOf (den B r) := by
  show Nat.pred (den (depthT (mulT (numT 4) B)) r) = Nat.sub (depth (Nat.mul 4 (den B r))) 1
  rw [den_depthT, den_mulT, den_numT]
  rfl

end Found.Pnp3048

#print axioms Found.Pnp3048.nrec_mul
#print axioms Found.Pnp3048.den_mulT
#print axioms Found.Pnp3048.den_LmT
#print axioms Found.Pnp3048.iter_succ'
#print axioms Found.Pnp3048.iter_done
#print axioms Found.Pnp3048.two_pow
#print axioms Found.Pnp3048.iter_depth
#print axioms Found.Pnp3048.den_stepT
#print axioms Found.Pnp3048.nrec_iterS
#print axioms Found.Pnp3048.den_depthT
#print axioms Found.Pnp3048.den_eOfT
