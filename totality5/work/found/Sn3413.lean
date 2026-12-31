/-
  T330 generated piece Sn3413 (gen_seedless.py from found/Nc3413, seedless count of Pnp3613/Pnp3614). found/Sn3413 -- H67 route (i), near-linear decider, step (c4g-13c-1): the frames of a round and a phase.
  The round block of Pnp3401 and the phase of Pnp3408 change no register below s other than the ones they use:
  S, T, C, Tc, U, Tb and the copy registers Tsrc, Tb, T1, T2 (blk_frame, phase_frame; the same runs as blk_run and
  phase_run, with the frame added, and the copy registers T1, T2 end empty). So a loop counter kept in another
  register survives a phase, and a phase can run again.
    * blk_frame, phase_frame.
  CIC dependence: none.
-/
import found.Sn3408
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3413
set_option autoImplicit false
open Found.Sl3585 (eB roundAt exA roundBlk callAt)
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf170 (callB)
open Found.Pnp3352 (CompRMD)

open Found.Pnp3366 (GoodF foldS bodyB)

open Found.Pnp3401 (frag_of len_dup)

open Found.Pnp2360 (dupP)
open Found.Pnp2346 (memN)

theorem blk_frame (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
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
    (hT1s : T1 < s) (hT2s : T2 < s)
    (e1S : Nat.beq T1 S = false) (e1T : Nat.beq T1 T = false) (e1C : Nat.beq T1 C = false) (e1Tc : Nat.beq T1 Tc = false)
    (e1U : Nat.beq T1 U = false) (e1b : Nat.beq T1 Tb = false)
    (e2S : Nat.beq T2 S = false) (e2T : Nat.beq T2 T = false) (e2C : Nat.beq T2 C = false) (e2Tc : Nat.beq T2 Tc = false)
    (e2U : Nat.beq T2 U = false) (e2b : Nat.beq T2 Tb = false)
    (v0 : List Bool) (x : Nat -> List Bool) (hG : GoodF P e h m L v0 (x Tsrc))
    (xS : x S = v0) (xTb : x Tb = []) (xT1 : x T1 = []) (xT2 : x T2 = []) (xT : x T = []) (xC : x C = [])
    (xTc : x Tc = []) (xU : x U = []) (xs : forall d, x (d + s) = []) :
    Exists fun n => Exists fun y =>
      n <= 10 * (x Tsrc).length + 3 + ((bodyB L m L (maxR F + 17) + 2) * (x Tsrc).length + 1) /\
      Runs prog n o x (exA (o + 17) s m F) y /\ y S = foldS h v0 (x Tsrc) /\ y Tsrc = x Tsrc /\ y Tb = [] /\
      y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> Nat.beq i Tb = false -> memN i [Tsrc, Tb, T1, T2] = false -> y i = x i) /\ y T1 = [] /\ y T2 = [] := by
  have ⟨y1, R1, a1, b1, t1, t2, k1⟩ := Found.Pnp2360.dup_run prog o Tsrc Tb T1 T2
    (frag_of prog o _ _ hsub) d1 d2 d3 d4 d5 d6 x xT1 xT2
  have hsub2 : Sub prog (o + 17) (roundAt (o + 17) s S T C Tc U Tb m F) := by
    have := Found.Owf129.sub_app_r prog o _ _ hsub
    rw [Found.Pnp3088.map_len, len_dup] at this
    exact this
  have b1' : y1 Tb = x Tsrc := by rw [b1, xTb, Found.Pnp2360.app_nil2]
  have ⟨n, y, hn, R2, yS, yTb, yT, yC, yTc, yU, ys, yk⟩ := Found.Sl3585.round_at P F e h hF prog (o + 17) s S T C Tc U Tb
    m L hsub2 hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU v0 (x Tsrc)
    hG y1 ((k1 S mS).trans xS) b1' ((k1 T mT).trans xT) ((k1 C mC).trans xC) ((k1 Tc mTc).trans xTc)
    ((k1 U mU).trans xU) (fun d => (k1 (d + s) (ms d)).trans (xs d))
  refine ⟨10 * (x Tsrc).length + 3 + n, y, Nat.add_le_add_left hn _, runs_seq prog _ _ o (o + 17) _ x y1 y R1 R2, yS,
    ?_, yTb, yT, yC, yTc, yU, ys, fun i hi a1 a2 a3 a4 a5 a6 hm => (yk i hi a1 a2 a3 a4 a5 a6).trans (k1 i hm),
    (yk T1 hT1s e1S e1T e1C e1Tc e1U e1b).trans t1, (yk T2 hT2s e2S e2T e2C e2Tc e2U e2b).trans t2⟩
  rw [yk Tsrc hsrc rS rT rC rTc rU d1, a1]

/-- **a phase keeps the registers it does not use.** -/
theorem phase_frame (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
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
    (hT1s : T1 < s) (hT2s : T2 < s)
    (e1S : Nat.beq T1 S = false) (e1T : Nat.beq T1 T = false) (e1C : Nat.beq T1 C = false) (e1Tc : Nat.beq T1 Tc = false)
    (e1U : Nat.beq T1 U = false) (e1b : Nat.beq T1 Tb = false)
    (e2S : Nat.beq T2 S = false) (e2T : Nat.beq T2 T = false) (e2C : Nat.beq T2 C = false) (e2Tc : Nat.beq T2 Tc = false)
    (e2U : Nat.beq T2 U = false) (e2b : Nat.beq T2 Tb = false)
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
      y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> Nat.beq i Tb = false -> memN i [Tsrc, Tb, T1, T2] = false -> y i = x i) /\ y T1 = [] /\ y T2 = [] := by
  have ⟨n1, y1, hn1, R1, y1S, y1src, y1Tb, y1T, y1C, y1Tc, y1U, y1s, y1k, y1T1, y1T2⟩ := blk_frame P F e h hF prog o Tsrc T1 T2
    s S T C Tc U Tb m L hsub hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc
    bTbU d1 d2 d3 d4 d5 d6 mS mT mC mTc mU ms rS rT rC rTc rU hsrc hT1s hT2s e1S e1T e1C e1Tc e1U e1b e2S e2T e2C e2Tc e2U e2b
    v0 x hG xS xTb xT1 xT2 xT xC xTc xU xs
  have ⟨n2, y2, hn2, R2, y2S, y2T, y2C, y2Tc, y2U, y2s, y2o⟩ := Found.Sl3585.call_at P2 F2 e2 h2 hF2 prog
    (exA (o + 17) s m F) s S T C Tc U m2 hsub2 hSs hTs hCs hTcs hUs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU
    (foldS h v0 (x Tsrc)) hy2 hm2 y1 y1S y1T y1C y1Tc y1U y1s
  refine ⟨n1 + n2, y2, Nat.add_le_add hn1 hn2, runs_seq prog _ _ o _ _ x y1 y2 R1 R2, y2S, ?_, ?_, y2T, y2C, y2Tc, y2U, y2s,
    fun i hi a1 a2 a3 a4 a5 a6 hm => (y2o i hi a1 a2 a3 a4 a5).trans (y1k i hi a1 a2 a3 a4 a5 a6 hm),
    (y2o T1 hT1s e1S e1T e1C e1Tc e1U).trans y1T1, (y2o T2 hT2s e2S e2T e2C e2Tc e2U).trans y1T2⟩
  · exact (y2o Tsrc hsrc rS rT rC rTc rU).trans y1src
  · exact (y2o Tb hTbs bTbS bTbT bTbC bTbTc bTbU).trans y1Tb

end Found.Sn3413

#print axioms Found.Sn3413.blk_frame
#print axioms Found.Sn3413.phase_frame
