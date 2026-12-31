/-
  T330 piece 3365. found/Pnp3365 -- chain 3, step 18t-11h-20h: the width parameters of window 4's decider as TL terms.
  dec_front (Pnp3363) uses the width Qp (sumL Ms) S |L| (pw2 n') of Pnp3361, where Ms, S, L are the moduli, the
  threshold and the SYM moduli of the decider. sumLT is a list recursion (den_sumLT), pw2T doubles by addition
  (den_pw2T), QpT follows the definition of Qp (den_QpT), and WT puts them on the terms of Pnp3350/3351 with B = satBT
  (den_WT). The remaining registers of dec_front are runs: the level register x51 is the reversal of a run of zeros of the
  length of the level list (den_X51T), and the counters are runs of n' zeros (den_X11T).
    * sumLT, den_sumLT, pw2T, den_pw2T, QpT, den_QpT, WT, den_WT, X51T, den_X51T, X11T, den_X11T.
  CIC dependence: none.
-/
import found.Pnp3359
import found.Pnp3361
namespace Found.Pnp3365
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open Found.Pnp2986 (addT den_add)
open Found.Pnp2989 (revT den_rev revS lenT den_len)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3048 (mulT den_mulT)
open LibAccModelTr (ModLe)
open Found.Pnp3350 (satSQT den_satSQT satMsQT den_satMsQT)
open Found.Pnp3351 (satLQT den_satLQT)
open Found.Pnp3355 (revApp_rev)
open Found.Pnp3356 (repT den_repT levsOfT den_levsOfT)
open Found.Pnp3359 (BT den_BT)

variable {G : List Ty}

/-- the sum of a list of numbers. -/
def sumLT (l : Tm G (.list .nat)) : Tm G .nat := .listrec l .zero (addT (.var (.s .z)) (.var .z))

theorem lrec_sum (r : Env G) : forall l : List Nat,
    lrec (0 : Nat) (fun a tl acc => den (G := .nat :: .nat :: .list .nat :: G) (addT (.var (.s .z)) (.var .z))
      (Env.cons (t := .nat) acc (Env.cons (t := .nat) a (Env.cons (t := .list .nat) tl r)))) l = Found.Pnp3361.sumL l
  | [] => rfl
  | M :: Ms => (den_add _ _ _).trans (congrArg (Nat.add M) (lrec_sum r Ms))

theorem den_sumLT (l : Tm G (.list .nat)) (r : Env G) : den (sumLT l) r = Found.Pnp3361.sumL (den l r) := lrec_sum r (den l r)

/-- 2^n by doubling. -/
def pw2T (n : Tm G .nat) : Tm G .nat := .natrec n (.succ .zero) (addT (.var .z) (.var .z))

theorem nrec_pw2 (r : Env G) : forall n : Nat,
    nrec (1 : Nat) (fun i acc => den (G := .nat :: .nat :: G) (addT (.var .z) (.var .z)) (Env.cons (t := .nat) acc (Env.cons (t := .nat) i r))) n
      = Found.Pnp2893.pw2 n
  | 0 => rfl
  | n + 1 => by
    have ih := nrec_pw2 r n
    exact (den_add _ _ _).trans (congrArg (fun t : Nat => Nat.add t t) ih)

theorem den_pw2T (n : Tm G .nat) (r : Env G) : den (pw2T n) r = Found.Pnp2893.pw2 (den n r) := nrec_pw2 r (den n r)

/-- the width Qp. -/
def QpT (B S Lt P : Tm G .nat) : Tm G .nat :=
  addT (addT (mulT B B) (addT B B)) (addT (.succ (addT S (mulT (numT 2) B))) (mulT Lt P))

theorem den_QpT (B S Lt P : Tm G .nat) (r : Env G) :
    den (QpT B S Lt P) r = Found.Pnp3361.Qp (den B r) (den S r) (den Lt r) (den P r) := by
  show den (addT (addT (mulT B B) (addT B B)) (addT (.succ (addT S (mulT (numT 2) B))) (mulT Lt P))) r = _
  rw [den_add, den_add, den_mulT, den_add, den_add, den_mulT]
  show Nat.add (Nat.add (Nat.mul (den B r) (den B r)) (Nat.add (den B r) (den B r)))
    (Nat.add (Nat.succ (den (addT S (mulT (numT 2) B)) r)) (Nat.mul (den Lt r) (den P r))) = _
  rw [den_add, den_mulT, den_numT]
  rfl

section
variable (psL : Tm (.nat :: G) (.list .nat)) (M : Nat) (k : Tm (.nat :: G) .nat) (bits : Tm (.nat :: G) (.list .bool))

/-- the width of dec_front from the bit code. -/
def WT : Tm (.nat :: G) .nat :=
  QpT (sumLT (satMsQT psL M k (BT M k bits) bits)) (satSQT psL M k (BT M k bits) bits)
    (lenT (satLQT psL M k (BT M k bits) bits)) (pw2T (.var .z))

theorem den_WT (r : Env G) (n : Nat) (f : AF) (hM : ModLe M f)
    (hb : den bits (Env.cons (t := .nat) n r) = encA f [])
    (hp : den psL (Env.cons (t := .nat) n r) = LibAccFactor.psUp LibAccFactorD.facF M) :
    den (WT psL M k bits) (Env.cons (t := .nat) n r) =
      Found.Pnp3361.Qp (Found.Pnp3361.sumL (Found.Pnp3295.satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f))
        (Found.Pnp3295.satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)
        (Found.Pnp3293.satLQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f).length
        (Found.Pnp2893.pw2 n) := by
  have hB := den_BT M k bits r n f hb
  have hMs := den_satMsQT psL M k (BT M k bits) bits r n f hM hb hp
  have hS := den_satSQT psL M k (BT M k bits) bits r n f hM hb hp
  have hL := den_satLQT psL M k (BT M k bits) bits r n f hM hb hp
  rw [hB] at hMs hS hL
  rw [WT, den_QpT, den_sumLT, den_len, den_pw2T, hMs, hS, hL]
  rfl
end

/-- the level register: a reversed run of zeros as long as the level list. -/
def X51T {H : List Ty} (Ls : Tm H (.list Found.Pnp3356.lvTy)) : Tm H (.list .bool) := revT (repT (lenT Ls) false)

theorem den_X51T {H : List Ty} (Ls : Tm H (.list Found.Pnp3356.lvTy)) (r : Env H) :
    den (X51T Ls) r = Found.Pnp20.revApp (Found.Pnp2869.rep (den Ls r).length false) [] :=
  (den_rev _ _).trans ((congrArg revS ((den_repT _ _ _).trans (congrArg (fun k => Found.Pnp2869.rep k false) (den_len _ _)))).trans
    (revApp_rev _).symm)

/-- a counter register: a run of n zeros. -/
def X11T {H : List Ty} (n : Tm H .nat) : Tm H (.list .bool) := repT n false

theorem den_X11T {H : List Ty} (n : Tm H .nat) (r : Env H) : den (X11T n) r = Found.Pnp2869.rep (den n r) false := den_repT _ _ _

end Found.Pnp3365

#print axioms Found.Pnp3365.lrec_sum
#print axioms Found.Pnp3365.den_sumLT
#print axioms Found.Pnp3365.nrec_pw2
#print axioms Found.Pnp3365.den_pw2T
#print axioms Found.Pnp3365.den_QpT
#print axioms Found.Pnp3365.den_WT
#print axioms Found.Pnp3365.den_X51T
#print axioms Found.Pnp3365.den_X11T
