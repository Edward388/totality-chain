/-
  T330 generated piece Sn3408 (gen_seedless.py from found/Nc3408, seedless count of Pnp3613/Pnp3614). found/Sn3408 -- H67 route (i), near-linear decider, step (c4g-13a): one phase = a round and a call.
  A phase runs the round block of Pnp3401 at o (copy the source, then fold h over it into S) and then the call block of
  Pnp3403 at the exit address exA (o + 17) s m F of the round, which replaces the fold result u in S by
  h2 (false :: u). It ends at the exit of the call block within the sum of the two step bounds, the source and the
  scratch registers are as before and the call registers are cleared (phase_run). Phases between rounds turn the scan
  result into the next global state.
    * phase_run.
  CIC dependence: none.
-/
import found.Pnp3401
import found.Pnp3403
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3408
set_option autoImplicit false
open Found.Sl3585 (eB exA roundBlk callAt)
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp21 (Runs runs_seq)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf170 (callB)
open Found.Pnp3352 (CompRMD)

open Found.Pnp3366 (GoodF foldS bodyB)

open Found.Pnp2346 (memN)

/-- **a round followed by a call.** -/
theorem phase_run (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (P2 : List Bool -> Prop) (F2 : List Ins) (e2 : PE) (h2 : List Bool -> List Bool) (hF2 : CompRMD P2 F2 e2 h2)
    (prog : List Ins) (o Tsrc T1 T2 s S T C Tc U Tb m L m2 : Nat)
    (hsub : Sub prog o (roundBlk o Tsrc T1 T2 s S T C Tc U Tb m F))
    (hsub2 : Sub prog (exA (o + 17) s m F) (callAt (exA (o + 17) s m F) s S T C Tc U m2 F2))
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
    (hy2 : P2 (false :: foldS h v0 (x Tsrc))) (hm2 : pe e2 (false :: foldS h v0 (x Tsrc)).length <= m2)
    (xS : x S = v0) (xTb : x Tb = []) (xT1 : x T1 = []) (xT2 : x T2 = []) (xT : x T = []) (xC : x C = [])
    (xTc : x Tc = []) (xU : x U = []) (xs : forall d, x (d + s) = []) :
    Exists fun n => Exists fun y =>
      n <= 10 * (x Tsrc).length + 3 + ((bodyB L m L (maxR F + 17) + 2) * (x Tsrc).length + 1) +
        (((3 * (foldS h v0 (x Tsrc)).length + 1) + (3 * (foldS h v0 (x Tsrc)).length + 1) + 1 + m2) +
          callB (false :: foldS h v0 (x Tsrc)).length m2 (maxR F2 + 17) +
          ((3 * (h2 (false :: foldS h v0 (x Tsrc))).length + 1) + (3 * (h2 (false :: foldS h v0 (x Tsrc))).length + 1)) + 1) /\
      Runs prog n o x (eB (exA (o + 17) s m F) m2 s F2 + 11) y /\
      y S = h2 (false :: foldS h v0 (x Tsrc)) /\ y Tsrc = x Tsrc /\ y Tb = [] /\
      y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) := by
  have ⟨n1, y1, hn1, R1, y1S, y1src, y1Tb, y1T, y1C, y1Tc, y1U, y1s⟩ := Found.Sl3585.blk_run P F e h hF prog o Tsrc T1 T2
    s S T C Tc U Tb m L hsub hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc
    bTbU d1 d2 d3 d4 d5 d6 mS mT mC mTc mU ms rS rT rC rTc rU hsrc v0 x hG xS xTb xT1 xT2 xT xC xTc xU xs
  have ⟨n2, y2, hn2, R2, y2S, y2T, y2C, y2Tc, y2U, y2s, y2o⟩ := Found.Sl3585.call_at P2 F2 e2 h2 hF2 prog
    (exA (o + 17) s m F) s S T C Tc U m2 hsub2 hSs hTs hCs hTcs hUs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU
    (foldS h v0 (x Tsrc)) hy2 hm2 y1 y1S y1T y1C y1Tc y1U y1s
  refine ⟨n1 + n2, y2, Nat.add_le_add hn1 hn2, runs_seq prog _ _ o _ _ x y1 y2 R1 R2, y2S, ?_, ?_, y2T, y2C, y2Tc, y2U, y2s⟩
  · exact (y2o Tsrc hsrc rS rT rC rTc rU).trans y1src
  · exact (y2o Tb hTbs bTbS bTbT bTbC bTbTc bTbU).trans y1Tb

end Found.Sn3408

#print axioms Found.Sn3408.phase_run
