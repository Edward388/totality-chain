/-
  T330 piece 3355. found/Pnp3355 -- chain 3, step 18t-11h-20b: fixed-width bit words as TL terms.
  The register contents of window 4's decider (dec_satDecQ, Pnp3295) are built from fixed-width words wd W v = bitsW (W+1) v
  (least significant bit first), their bitwise negation notL, reversal and the threshold tOf S Ms = dv 2 (S + 2 offs Ms) + 1.
  mdvT a computes the pair (md 2 a, dv 2 a) by one natural recursion that follows the definitions of md and dv
  (den_mdvT). bitsWT W v repeats halving W times, appending the low bit each time; since bitsW (W+1) v ends with the bit
  of the W-fold half itD W v (bitsW_end, itD_succ), its value is bitsW W v (den_bitsWT). notLT is a list recursion
  (den_notLT), revApp l [] is the reversal of l (revApp_rev), and tOfT computes tOf (den_tOfT).
    * mdvT, den_mdvT, itD, itD_succ, bitsW_end, bitsWT, den_bitsWT, wdT, den_wdT, notLT, den_notLT, revApp_rev,
      bwStep, step_bw, nrec_bw, hd_offs, tOfT, den_tOfT.
  CIC dependence: none.
-/
import found.Pnp3048
import found.Pnp2935
import found.Owf140
namespace Found.Pnp3355
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (addT den_add beqT den_beq)
open Found.Pnp2989 (appT den_app hdT den_hd revS)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3048 (mulT den_mulT)
open LibMod (md dv)

variable {G : List Ty}

/-- the remainder and the quotient by 2 in one recursion. -/
def mdvT (a : Tm G .nat) : Tm G (.prod .nat .nat) :=
  .natrec a (.pair .zero .zero)
    (.ite (beqT (.succ (.fst (.var .z))) (numT 2)) (.pair .zero (.succ (.snd (.var .z)))) (.pair (.succ (.fst (.var .z))) (.snd (.var .z))))

theorem step_mdv (r : Env G) (i : Nat) (c : Nat × Nat) :
    den (G := .prod .nat .nat :: .nat :: G)
      (.ite (beqT (.succ (.fst (.var .z))) (numT 2)) (.pair .zero (.succ (.snd (.var .z)))) (.pair (.succ (.fst (.var .z))) (.snd (.var .z))))
      (Env.cons (t := .prod .nat .nat) c (Env.cons (t := .nat) i r)) =
      bite ((0 : Nat), Nat.succ c.2) (Nat.succ c.1, c.2) (Nat.beq (Nat.succ c.1) 2) := by
  show bite _ _ (den (beqT (.succ (.fst (.var .z))) (numT 2)) _) = _
  rw [den_beq, den_numT]
  rfl

theorem nrec_mdv (r : Env G) : forall a : Nat,
    nrec ((0 : Nat), (0 : Nat)) (fun i acc => den (G := .prod .nat .nat :: .nat :: G)
      (.ite (beqT (.succ (.fst (.var .z))) (numT 2)) (.pair .zero (.succ (.snd (.var .z)))) (.pair (.succ (.fst (.var .z))) (.snd (.var .z))))
      (Env.cons (t := .prod .nat .nat) acc (Env.cons (t := .nat) i r))) a = (md 2 a, dv 2 a)
  | 0 => rfl
  | a + 1 => by
    refine (step_mdv r a _).trans ?_
    rw [nrec_mdv r a]
    show _ = (cond (Nat.beq (md 2 a + 1) 2) 0 (md 2 a + 1), cond (Nat.beq (md 2 a + 1) 2) (dv 2 a + 1) (dv 2 a))
    cases Nat.beq (md 2 a + 1) 2 <;> rfl

theorem den_mdvT (a : Tm G .nat) (r : Env G) : den (mdvT a) r = (md 2 (den a r), dv 2 (den a r)) := nrec_mdv r (den a r)

/-- W halvings. -/
def itD : Nat -> Nat -> Nat
  | 0, v => v
  | W + 1, v => itD W (dv 2 v)

theorem itD_succ : forall (W v : Nat), itD (W + 1) v = dv 2 (itD W v)
  | 0, _ => rfl
  | W + 1, v => itD_succ W (dv 2 v)

theorem bitsW_end : forall (W v : Nat),
    LibAccFieldBits.bitsW (W + 1) v = LibAccFieldBits.bitsW W v ++ [Nat.beq (md 2 (itD W v)) 1]
  | 0, _ => rfl
  | W + 1, v => congrArg (List.cons (Nat.beq (md 2 v) 1)) (bitsW_end W (dv 2 v))

/-- the step: halve and append the low bit. -/
def bwStep : Tm (.prod .nat (.list .bool) :: .nat :: G) (.prod .nat (.list .bool)) :=
  .pair (.snd (mdvT (.fst (.var .z))))
    (appT (.snd (.var .z)) (.cons (beqT (.fst (mdvT (.fst (.var .z)))) (numT 1)) .nil))

theorem step_bw (r : Env G) (i v : Nat) (l : List Bool) :
    den (bwStep (G := G)) (Env.cons (t := .prod .nat (.list .bool)) (v, l) (Env.cons (t := .nat) i r)) =
      (dv 2 v, l ++ [Nat.beq (md 2 v) 1]) :=
  have h1 := den_mdvT (G := .prod .nat (.list .bool) :: .nat :: G) (.fst (.var .z)) (Env.cons (t := .prod .nat (.list .bool)) (v, l) (Env.cons (t := .nat) i r))
  congr (congrArg (Prod.mk (β := List Bool)) (congrArg Prod.snd h1))
    ((den_app _ _ _).trans (congrArg (List.append l) (congrArg (fun b : Bool => [b])
      ((den_beq _ _ _).trans (congr (congrArg Nat.beq (congrArg Prod.fst h1)) (den_numT _ 1))))))

theorem nrec_bw (r : Env G) (v : Nat) : forall W : Nat,
    nrec (v, ([] : List Bool)) (fun i acc => den (bwStep (G := G)) (Env.cons (t := .prod .nat (.list .bool)) acc (Env.cons (t := .nat) i r))) W =
      (itD W v, LibAccFieldBits.bitsW W v)
  | 0 => rfl
  | W + 1 => (congrArg (fun c => den (bwStep (G := G)) (Env.cons (t := .prod .nat (.list .bool)) c (Env.cons (t := .nat) W r))) (nrec_bw r v W)).trans
      ((step_bw r W (itD W v) (LibAccFieldBits.bitsW W v)).trans (congr (congrArg (Prod.mk (β := List Bool)) (itD_succ W v).symm) (bitsW_end W v).symm))

/-- the low W bits of v. -/
def bitsWT (W v : Tm G .nat) : Tm G (.list .bool) := .snd (.natrec W (.pair v .nil) bwStep)

theorem den_bitsWT (W v : Tm G .nat) (r : Env G) : den (bitsWT W v) r = LibAccFieldBits.bitsW (den W r) (den v r) :=
  congrArg Prod.snd (nrec_bw r (den v r) (den W r))

/-- the word wd W v of Pnp2934. -/
def wdT (W v : Tm G .nat) : Tm G (.list .bool) := bitsWT (.succ W) v

theorem den_wdT (W v : Tm G .nat) (r : Env G) : den (wdT W v) r = Found.Pnp2934.wd (den W r) (den v r) := den_bitsWT _ _ r

/-- bitwise negation. -/
def notLT (l : Tm G (.list .bool)) : Tm G (.list .bool) := .listrec l .nil (.cons (.ite (.var (.s .z)) .ff .tt) (.var .z))

theorem lrec_not (r : Env G) : forall l : List Bool,
    lrec ([] : List Bool) (fun a tl acc => den (G := .list .bool :: .bool :: .list .bool :: G) (.cons (.ite (.var (.s .z)) .ff .tt) (.var .z))
      (Env.cons (t := .list .bool) acc (Env.cons (t := .bool) a (Env.cons (t := .list .bool) tl r)))) l = Found.Pnp2917.notL l
  | [] => rfl
  | b :: l => by
    have hb : bite false true b = !b := by cases b <;> rfl
    have h2 : (bite false true b :: lrec ([] : List Bool) (fun a tl acc => den (G := .list .bool :: .bool :: .list .bool :: G) (.cons (.ite (.var (.s .z)) .ff .tt) (.var .z))
      (Env.cons (t := .list .bool) acc (Env.cons (t := .bool) a (Env.cons (t := .list .bool) tl r)))) l) = (!b) :: Found.Pnp2917.notL l :=
      congr (congrArg List.cons hb) (lrec_not r l)
    exact h2

theorem den_notLT (l : Tm G (.list .bool)) (r : Env G) : den (notLT l) r = Found.Pnp2917.notL (den l r) := lrec_not r (den l r)

theorem revApp_app : forall (l m : List Bool), Found.Pnp20.revApp l m = revS l ++ m
  | [], _ => rfl
  | b :: l, m => (revApp_app l (b :: m)).trans (Found.Owf140.app_assoc' (revS l) [b] m).symm

theorem revApp_rev (l : List Bool) : Found.Pnp20.revApp l [] = revS l :=
  (revApp_app l []).trans (Found.Owf140.app_assoc' (revS l) [] [] ▸ app_nil (revS l))
where app_nil : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | b :: l => congrArg (List.cons b) (app_nil l)

/-- the threshold tOf S Ms = dv 2 (S + 2 offs Ms) + 1. -/
def tOfT (S : Tm G .nat) (Ms : Tm G (.list .nat)) : Tm G .nat :=
  .succ (.snd (mdvT (addT S (mulT (numT 2) (hdT .zero Ms)))))

theorem hd_offs : forall l : List Nat, lcase (0 : Nat) (fun x _ => x) l = Found.Pnp2923.offs l
  | [] => rfl
  | _ :: _ => rfl

theorem den_tOfT (S : Tm G .nat) (Ms : Tm G (.list .nat)) (r : Env G) :
    den (tOfT S Ms) r = Found.Pnp2935.tOf (den S r) (den Ms r) :=
  have hv : den (addT S (mulT (numT 2) (hdT .zero Ms))) r = Nat.add (den S r) (Nat.mul 2 (Found.Pnp2923.offs (den Ms r))) :=
    (den_add _ _ r).trans (congrArg (Nat.add (den S r)) ((den_mulT _ _ r).trans
      (congr (congrArg Nat.mul (den_numT r 2)) ((den_hd _ _ r).trans (hd_offs (den Ms r))))))
  congrArg Nat.succ ((congrArg Prod.snd (den_mdvT _ r)).trans (congrArg (dv 2) hv))

end Found.Pnp3355

#print axioms Found.Pnp3355.step_mdv
#print axioms Found.Pnp3355.nrec_mdv
#print axioms Found.Pnp3355.den_mdvT
#print axioms Found.Pnp3355.itD_succ
#print axioms Found.Pnp3355.bitsW_end
#print axioms Found.Pnp3355.step_bw
#print axioms Found.Pnp3355.nrec_bw
#print axioms Found.Pnp3355.den_bitsWT
#print axioms Found.Pnp3355.den_wdT
#print axioms Found.Pnp3355.lrec_not
#print axioms Found.Pnp3355.den_notLT
#print axioms Found.Pnp3355.revApp_app
#print axioms Found.Pnp3355.revApp_rev
#print axioms Found.Pnp3355.hd_offs
#print axioms Found.Pnp3355.den_tOfT
