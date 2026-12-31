/-
  T330 piece 3353. found/Pnp3353 -- chain 3, step 18t-11h-20a: window 4's size constant satB from the bit code.
  The satisfiability decider of window 4 uses the constant satB n' k M f = (M M + 1) 2^k (szA f + lvA f + fanA f + n' + 2)
  for its table (LibAccSatD.satB). The size szA and the fan-in fanA of f are TL terms of its bit code (Pnp3031,
  Pnp3044); here the number of leaves lvA is one too, as the token fold lvOps (a variable is 1, a gate passes the value
  of its list on, a list adds; den_lvT), 2^k is a natural recursion that doubles (den_pow2T), and satBT puts them
  together (den_satBT).
    * lvOps, sem_lv, semL_lv, lvT, den_lvT, pow2T, den_pow2T, satBT, den_satBT.
  CIC dependence: none.
-/
import found.Pnp3044
import found.Pnp3048
import lib.acc.AccSatD
namespace Found.Pnp3353
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (addT den_add)
open Found.Pnp2989 (hdT den_hd)
open Found.Pnp3025 (Ops alOf runT den_runT)
open Found.Pnp3023 (semA semL run_tkA)
open Found.Pnp3031 (toksT den_toks szT den_szT)
open Found.Pnp3044 (fanT den_fanT)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp815 (AF AFL)
open Found.Pnp821 (encA)

variable {G : List Ty}

/-- the leaf-count algebra as TL terms. -/
def lvOps : Ops G .nat :=
  { opVar := .succ .zero, opNeg := .var .z, opAnd := .var .z, opOr := .var .z,
    opMod := .var .z, opNil := .zero, opCons := addT (.var .z) (.var (.s .z)), opDflt := .zero }

mutual
theorem sem_lv (r : Env G) : forall f : AF, semA (alOf lvOps r) f = LibAccRestrict.lvA f
  | .var _ => rfl
  | .neg f => sem_lv r f
  | .andG l => semL_lv r l
  | .orG l => semL_lv r l
  | .modG _ l => semL_lv r l
theorem semL_lv (r : Env G) : forall l : AFL, semL (alOf lvOps r) l = LibAccRestrict.lvL l
  | .nil => rfl
  | .cons f l => (den_add (G := .nat :: .nat :: G) (.var .z) (.var (.s .z))
      (.cons (t := .nat) (semA (alOf lvOps r) f) (.cons (t := .nat) (semL (alOf lvOps r) l) r))).trans
      (congr (congrArg Nat.add (sem_lv r f)) (semL_lv r l))
end

/-- the number of leaves of the formula whose code is bits. -/
def lvT (bits : Tm G (.list .bool)) : Tm G .nat := hdT .zero (runT lvOps (toksT bits) .nil)

/-- **the number of leaves from the bit code.** -/
theorem den_lvT (bits : Tm G (.list .bool)) (r : Env G) (f : AF) (hb : den bits r = encA f []) :
    den (lvT bits) r = LibAccRestrict.lvA f := by
  rw [lvT, den_hd, den_runT, den_toks bits r f hb]
  refine (congrArg (fun L : List (Ty.D .nat) => lcase (den (Tm.zero (G := G)) r) (fun x _ => x) L)
    (run_tkA (alOf lvOps r) f [] [])).trans ?_
  exact sem_lv r f

/-- 2^k by doubling. -/
def pow2T (k : Tm G .nat) : Tm G .nat := .natrec k (.succ .zero) (mulT (.var .z) (numT 2))

theorem nrec_pow2 (r : Env G) : forall i : Nat,
    nrec (1 : Nat) (fun j acc => den (G := .nat :: .nat :: G) (mulT (.var .z) (numT 2)) (Env.cons (t := .nat) acc (Env.cons (t := .nat) j r))) i = 2 ^ i
  | 0 => rfl
  | i + 1 => (den_mulT _ _ _).trans (congrArg (fun a => Nat.mul a 2) (nrec_pow2 r i))

theorem den_pow2T (k : Tm G .nat) (r : Env G) : den (pow2T k) r = Nat.pow 2 (den k r) := nrec_pow2 r (den k r)

/-- window 4's constant satB. -/
def satBT (n k : Tm G .nat) (M : Nat) (bits : Tm G (.list .bool)) : Tm G .nat :=
  mulT (mulT (numT (M * M + 1)) (pow2T k)) (.succ (.succ (addT (addT (addT (szT bits) (lvT bits)) (fanT bits)) n)))

/-- **satBT computes window 4's satB.** -/
theorem den_satBT (n k : Tm G .nat) (M : Nat) (bits : Tm G (.list .bool)) (r : Env G) (f : AF) (hb : den bits r = encA f []) :
    den (satBT n k M bits) r = LibAccSatD.satB (den n r) (den k r) M f := by
  rw [satBT, den_mulT, den_mulT, den_numT, den_pow2T]
  show Nat.mul (Nat.mul (M * M + 1) (Nat.pow 2 (den k r))) (Nat.succ (Nat.succ (den (addT (addT (addT (szT bits) (lvT bits)) (fanT bits)) n) r))) = _
  rw [den_add, den_add, den_add, den_szT bits r f hb, den_lvT bits r f hb, den_fanT bits r f hb]
  rfl

end Found.Pnp3353

#print axioms Found.Pnp3353.sem_lv
#print axioms Found.Pnp3353.semL_lv
#print axioms Found.Pnp3353.den_lvT
#print axioms Found.Pnp3353.nrec_pow2
#print axioms Found.Pnp3353.den_pow2T
#print axioms Found.Pnp3353.den_satBT
