/-
  T330 generated piece Sl3585 (gen_seedless.py from found/Pnp3585, seedless count of Pnp3613/Pnp3614). found/Sl3585 -- H67 route (i), step 8f-6i: the clocked names for the blocks with no clock.
  eB, z1A, exA, roundAt, roundBlk and callAt are defined here with the arguments of their clocked versions (Pnp3362,
  Pnp3400, Pnp3401, Pnp3403), but they build the blocks with no clock of Pnp3578-3582: the budget arguments m are not
  used. round_at, blk_run, call_at and the length lemmas len_roundAt, len_roundBlk, len_callAt hold with exactly the
  statements of their clocked versions (from Pnp3584). So every later file of the decider can be copied with only the
  module names changed (gen_noclock.py), and the program it builds does not depend on the budgets.
    * eB, z1A, exA, roundAt, roundBlk, callAt, round_at, blk_run, call_at, len_roundAt, len_roundBlk, len_callAt.
  CIC dependence: none.
-/
import found.Pnp3584
import found.Sl3457
import lib.Semi
import found.Pnp3614
namespace Found.Sl3585
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf170 (callB)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3366 (GoodF foldS bodyB)
open Found.Pnp3578 (eD)
open Found.Pnp3580 (bodyLD callAtD)
open Found.Pnp3581 (z1AD exAD roundAtD)
open Found.Pnp3582 (roundBlkD)
open Found.Pnp2360 (dupP)
open Found.Pnp2346 (memN)
open Found.Pnp2467 (len_app)

/-- the end of a body at z (the budget m is not used). -/
def eB (z _m _s : Nat) (F : List Ins) : Nat := eD z F
/-- the start of the bit-1 block and the exit of the round at o. -/
def z1A (o s m : Nat) (F : List Ins) : Nat := eB (o + 1) m s F + 11
def exA (o s m : Nat) (F : List Ins) : Nat := eB (z1A o s m F) m s F + 11
/-- the round at o, with no clock. -/
def roundAt (o s S T C Tc U Tb _m : Nat) (F : List Ins) : List Ins := roundAtD o s S T C Tc U Tb F
/-- copy and round, with no clock. -/
def roundBlk (o Tsrc T1 T2 s S T C Tc U Tb _m : Nat) (F : List Ins) : List Ins := roundBlkD o Tsrc T1 T2 s S T C Tc U Tb F
/-- the call block at z, with no clock. -/
def callAt (z s S T C Tc U _m : Nat) (F : List Ins) : List Ins := callAtD z s S T C Tc U F

theorem round_at (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (o s S T C Tc U Tb m L : Nat) (hsub : Sub prog o (roundAt o s S T C Tc U Tb m F))
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s) (hTbs : Tb < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (bTbS : Nat.beq Tb S = false) (bTbT : Nat.beq Tb T = false) (bTbC : Nat.beq Tb C = false)
    (bTbTc : Nat.beq Tb Tc = false) (bTbU : Nat.beq Tb U = false)
    (v0 l0 : List Bool) (hG : GoodF P e h m L v0 l0) (x : Nat -> List Bool)
    (xS : x S = v0) (xTb : x Tb = l0) (xT : x T = []) (xC : x C = []) (xTc : x Tc = []) (xU : x U = [])
    (xs : forall d, x (d + s) = []) :
    Exists fun n => Exists fun y =>
      n <= (bodyB L m L (maxR F + 17) + 2) * l0.length + 1 /\ Runs prog n o x (exA o s m F) y /\
      y S = foldS h v0 l0 /\ y Tb = [] /\ y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> Nat.beq i Tb = false -> y i = x i) :=
  Found.Pnp3584.roundT_at P F e h hF prog o s S T C Tc U Tb m L hsub hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU
    hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU v0 l0 hG x xS xTb xT xC xTc xU xs

theorem blk_run (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (o Tsrc T1 T2 s S T C Tc U Tb m L : Nat)
    (hsub : Sub prog o (roundBlk o Tsrc T1 T2 s S T C Tc U Tb m F))
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s) (hTbs : Tb < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (bTbS : Nat.beq Tb S = false) (bTbT : Nat.beq Tb T = false) (bTbC : Nat.beq Tb C = false)
    (bTbTc : Nat.beq Tb Tc = false) (bTbU : Nat.beq Tb U = false)
    (d1 : Nat.beq Tsrc Tb = false) (d2 : Nat.beq Tsrc T1 = false) (d3 : Nat.beq Tsrc T2 = false)
    (d4 : Nat.beq Tb T1 = false) (d5 : Nat.beq Tb T2 = false) (d6 : Nat.beq T1 T2 = false)
    (mS : memN S [Tsrc, Tb, T1, T2] = false) (mT : memN T [Tsrc, Tb, T1, T2] = false)
    (mC : memN C [Tsrc, Tb, T1, T2] = false) (mTc : memN Tc [Tsrc, Tb, T1, T2] = false)
    (mU : memN U [Tsrc, Tb, T1, T2] = false) (ms : forall d, memN (d + s) [Tsrc, Tb, T1, T2] = false)
    (rS : Nat.beq Tsrc S = false) (rT : Nat.beq Tsrc T = false) (rC : Nat.beq Tsrc C = false)
    (rTc : Nat.beq Tsrc Tc = false) (rU : Nat.beq Tsrc U = false) (hsrc : Tsrc < s)
    (v0 : List Bool) (x : Nat -> List Bool) (hG : GoodF P e h m L v0 (x Tsrc))
    (xS : x S = v0) (xTb : x Tb = []) (xT1 : x T1 = []) (xT2 : x T2 = []) (xT : x T = []) (xC : x C = [])
    (xTc : x Tc = []) (xU : x U = []) (xs : forall d, x (d + s) = []) :
    Exists fun n => Exists fun y =>
      n <= 10 * (x Tsrc).length + 3 + ((bodyB L m L (maxR F + 17) + 2) * (x Tsrc).length + 1) /\
      Runs prog n o x (exA (o + 17) s m F) y /\ y S = foldS h v0 (x Tsrc) /\ y Tsrc = x Tsrc /\ y Tb = [] /\
      y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) :=
  Found.Pnp3584.blkT_run P F e h hF prog o Tsrc T1 T2 s S T C Tc U Tb m L hsub hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU
    hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU d1 d2 d3 d4 d5 d6 mS mT mC mTc mU ms rS rT rC rTc rU hsrc
    v0 x hG xS xTb xT1 xT2 xT xC xTc xU xs

theorem call_at (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (z s S T C Tc U m : Nat) (hsub : Sub prog z (callAt z s S T C Tc U m F))
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (v : List Bool) (hy : P (false :: v)) (hm : pe e (false :: v).length <= m)
    (x : Nat -> List Bool) (xS : x S = v) (xT : x T = []) (xC : x C = []) (xTc : x Tc = []) (xU : x U = [])
    (xs : forall d, x (d + s) = []) :
    Exists fun N => Exists fun R2 =>
      N <= ((3 * v.length + 1) + (3 * v.length + 1) + 1 + m) + callB (false :: v).length m (maxR F + 17) +
        ((3 * (h (false :: v)).length + 1) + (3 * (h (false :: v)).length + 1)) + 1 /\
      Runs prog N z x (eB z m s F + 11) R2 /\
      R2 S = h (false :: v) /\ R2 T = [] /\ R2 C = [] /\ R2 Tc = [] /\ R2 U = [] /\ (forall d, R2 (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> R2 i = x i) :=
  Found.Pnp3584.callT_at P F e h hF prog z s S T C Tc U m hsub hSs hTs hCs hTcs hUs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU
    hTcU v hy hm x xS xT xC xTc xU xs

/-- **the round program ends at its exit address.** -/
theorem len_roundAt (o s S T C Tc U Tb m : Nat) (F : List Ins) : o + (roundAt o s S T C Tc U Tb m F).length = exA o s m F := by
  have h1 := Found.Pnp3580.bodyLD_len o (o + 1) s S T C Tc U F false
  have h2 := Found.Pnp3580.bodyLD_len o (z1AD o F) s S T C Tc U F true
  show o + ((bodyLD o (o + 1) s S T C Tc U F false ++ bodyLD o (z1AD o F) s S T C Tc U F true).length + 1) = exA o s m F
  rw [len_app]
  have e : o + ((bodyLD o (o + 1) s S T C Tc U F false).length + (bodyLD o (z1AD o F) s S T C Tc U F true).length + 1) =
      z1AD o F + (bodyLD o (z1AD o F) s S T C Tc U F true).length := by
    show o + ((bodyLD o (o + 1) s S T C Tc U F false).length + (bodyLD o (z1AD o F) s S T C Tc U F true).length + 1) =
      eD (o + 1) F + 11 + (bodyLD o (z1AD o F) s S T C Tc U F true).length
    rw [← h1]
    lib_nat
  rw [e, h2]
  rfl

/-- **the copy-and-round block ends at its exit address.** -/
theorem len_roundBlk (o Tsrc T1 T2 s S T C Tc U Tb m : Nat) (F : List Ins) :
    o + (roundBlk o Tsrc T1 T2 s S T C Tc U Tb m F).length = exA (o + 17) s m F := by
  show o + ((dupP Tsrc Tb T1 T2).map (shift o) ++ roundAt (o + 17) s S T C Tc U Tb m F).length = exA (o + 17) s m F
  rw [len_app, Found.Pnp3088.map_len, Found.Pnp3401.len_dup]
  have h := len_roundAt (o + 17) s S T C Tc U Tb m F
  rw [← h]
  lib_nat

/-- **the update call ends at its exit address.** -/
theorem len_callAt (z s S T C Tc U m : Nat) (F : List Ins) : z + (callAt z s S T C Tc U m F).length = eB z m s F + 11 :=
  Found.Pnp3580.bodyLD_len _ z s S T C Tc U F false

end Found.Sl3585

#print axioms Found.Sl3585.round_at
#print axioms Found.Sl3585.blk_run
#print axioms Found.Sl3585.call_at
#print axioms Found.Sl3585.len_roundAt
#print axioms Found.Sl3585.len_roundBlk
#print axioms Found.Sl3585.len_callAt
