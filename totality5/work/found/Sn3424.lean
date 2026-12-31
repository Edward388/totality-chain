/-
  T330 generated piece Sn3424 (gen_seedless.py from found/Nc3424, seedless count of Pnp3613/Pnp3614). found/Sn3424 -- H67 route (i), near-linear decider, step (c4g-14b): the step bound of the phase loop.
  If the round value foldS h v src has length at most La and the state after a phase has length at most Lb at every
  phase, one phase takes at most cB N La Lb steps, where N is the length of the source (cP_le); cB is linear in N
  with coefficients depending only on the state sizes and the two programs. So the loop of Pnp3415 runs k phases in
  at most k (cB + 2) + 1 steps (loop_bound).
    * cB, cP_le, QL, loop_bound.
  CIC dependence: none.
-/
import found.Sn3415
import found.Pnp3419
import found.Owf215
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3424
set_option autoImplicit false
open Found.Sl3585 (eB exA roundBlk callAt)
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd nthI)
open Found.Pnp21 (Runs runs_seq)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf170 (callB)
open Found.Pnp3352 (CompRMD)

open Found.Pnp3366 (GoodF foldS bodyB)

open Found.Pnp2346 (memN)
open Found.Pnp3410 (totC)
open Found.Sn3415 (itG OutR cP)

/-- the step bound of one phase from the size bounds. -/
def cB (N La Lb : Nat) (F F2 : List Ins) (m L m2 : Nat) : Nat :=
  10 * N + 3 + ((bodyB L m L (maxR F + 17) + 2) * N + 1) +
    (((3 * La + 1) + (3 * La + 1) + 1 + m2) + callB (La + 1) m2 (maxR F2 + 17) + ((3 * Lb + 1) + (3 * Lb + 1)) + 1)

/-- **one phase is within the bound.** -/
theorem cP_le (h h2 : List Bool -> List Bool) (src v0 : List Bool) (F F2 : List Ins) (m L m2 La Lb j : Nat)
    (ha : (foldS h (itG h h2 src j v0) src).length <= La) (hb : (itG h h2 src (j + 1) v0).length <= Lb) :
    cP h h2 src v0 F F2 m L m2 j <= cB src.length La Lb F F2 m L m2 :=
  Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_right (Found.Pnp3366.t3_mono _ La ha) 1) m2)
    (Found.Owf215.callB_mono _ (La + 1) m2 (maxR F2 + 17) (Nat.succ_le_succ ha)))
    (Found.Pnp3366.t3_mono _ Lb hb)) 1) _

/-- the loop invariant after j phases. -/
def QL (s S T C Tc U Tb Tsrc T1 T2 K : Nat) (h h2 : List Bool -> List Bool) (src v0 : List Bool) (x0 : Nat -> List Bool)
    (j : Nat) (x : Nat -> List Bool) : Prop :=
  (x S = itG h h2 src j v0 /\ x Tsrc = src /\ x Tb = [] /\ x T1 = [] /\ x T2 = [] /\ x T = [] /\ x C = [] /\ x Tc = [] /\ x U = [] /\
      (forall d, x (d + s) = []) /\ (forall i, OutR s S T C Tc U Tb Tsrc T1 T2 i -> Nat.beq i K = false -> x i = x0 i))

/-- **the step bound of the phase loop.** -/
theorem loop_bound (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (P2 : List Bool -> Prop) (F2 : List Ins) (e2 : PE) (h2 : List Bool -> List Bool) (hF2 : CompRMD P2 F2 e2 h2)
    (prog : List Ins) (o Tsrc T1 T2 s S T C Tc U Tb m L m2 K ex : Nat)
    (hsub : Sub prog (o + 1) (roundBlk (o + 1) Tsrc T1 T2 s S T C Tc U Tb m F))
    (hsub2 : Sub prog (exA (o + 1 + 17) s m F) (callAt (exA (o + 1 + 17) s m F) s S T C Tc U m2 F2))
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
    (hT1s : T1 < s) (hT2s : T2 < s)
    (e1S : Nat.beq T1 S = false) (e1T : Nat.beq T1 T = false) (e1C : Nat.beq T1 C = false) (e1Tc : Nat.beq T1 Tc = false)
    (e1U : Nat.beq T1 U = false) (e1b : Nat.beq T1 Tb = false)
    (e2S : Nat.beq T2 S = false) (e2T : Nat.beq T2 T = false) (e2C : Nat.beq T2 C = false) (e2Tc : Nat.beq T2 Tc = false)
    (e2U : Nat.beq T2 U = false) (e2b : Nat.beq T2 Tb = false)
    (hp : nthI prog o = some (.pop K ex (o + 1) (o + 1)))
    (hj : nthI prog (eB (exA (o + 1 + 17) s m F) m2 s F2 + 11) = some (.jmp o))
    (hK : OutR s S T C Tc U Tb Tsrc T1 T2 K)
    (src v0 : List Bool) (x0 : Nat -> List Bool)
    (hall : forall j, GoodF P e h m L (itG h h2 src j v0) src /\ P2 (false :: foldS h (itG h h2 src j v0) src) /\
      pe e2 (false :: foldS h (itG h h2 src j v0) src).length <= m2)
    (La Lb : Nat) (hLa : forall j, (foldS h (itG h h2 src j v0) src).length <= La)
    (hLb : forall j, (itG h h2 src (j + 1) v0).length <= Lb)
    (k j : Nat) (x : Nat -> List Bool) (hq : QL s S T C Tc U Tb Tsrc T1 T2 K h h2 src v0 x0 j x) (hxK : x K = List.replicate k false) :
    Exists fun n => Exists fun y => n <= k * (cB src.length La Lb F F2 m L m2 + 2) + 1 /\ Runs prog n o x ex y /\
      QL s S T C Tc U Tb Tsrc T1 T2 K h h2 src v0 x0 (j + k) y := by
  have ⟨n, y, hn, R, hy⟩ := Found.Sn3415.loop_phase P F e h hF P2 F2 e2 h2 hF2 prog o Tsrc T1 T2 s S T C Tc U Tb m L m2 K ex
    hsub hsub2 hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU d1 d2 d3 d4 d5 d6 mS mT mC mTc mU ms rS rT rC rTc rU hsrc hT1s hT2s e1S e1T e1C e1Tc e1U e1b e2S e2T e2C e2Tc e2U e2b hp hj hK src v0 x0 hall k j x hq hxK
  exact ⟨n, y, Nat.le_trans hn (Found.Pnp3419.totC_le _ _ (fun i => cP_le h h2 src v0 F F2 m L m2 La Lb i (hLa i) (hLb i)) k j), R, hy⟩

end Found.Sn3424

#print axioms Found.Sn3424.cP_le
#print axioms Found.Sn3424.loop_bound
