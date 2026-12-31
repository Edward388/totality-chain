/-
  T330 generated piece Sn3551 (gen_seedless.py from found/Nc3551, seedless count of Pnp3613/Pnp3614). found/Sn3551 -- H67 route (i), step 8f-5b-3a: the round loop leaves its counter empty.
  The invariant QL of the phase loop does not fix the counter register K, but the loop leaves at the pop that finds K empty.
  The counted loop (Pnp3444 loop_genB), the phase loop (loop_phaseB), its step bound (loop_boundB), the decider round loop
  (Pnp3455 loop_dec) and its placed form (Pnp3482 loop_decO) are restated with the extra conclusion that the counter is
  empty at the exit (loop_genE, loop_phaseE, loop_boundE, loop_decE, loop_decOE), with the same proofs.
    * loop_genE, loop_phaseE, loop_boundE, loop_decE, loop_decOE.
  CIC dependence: none.
-/
import found.Sn3482
import found.Sl3585
import found.Sn3413
import found.Sn3415
import found.Sn3449
import found.Sn3459
import found.Pnp3614
namespace Found.Sn3551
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
open Found.Sn3424 (cB cP_le QL)
open Found.Pnp4 (enc)
open Found.Pnp614 (cList)
open Found.Pnp8 (allBits)
open Found.Pnp3112 (seedL)
open Found.Pnp3379 (cSP)
open Found.Pnp3614 (itemM)
open Found.Sl3436 (stT stepH6 StIn6)
open Found.Sl3440 (h2)
open Found.Sn3449 (LmaxF)
open Found.Pnp3035 (NPinP)
open Found.Pnp625 (zs)
open Found.Pnp20 (Ins nthI)
open Found.Pnp21 (Runs)
open Found.Owf129 (Sub sub_app_l sub_app_r)
open Found.Sn3424 (QL)
open Found.Sn3455 (srcF v0F LmF)
open Found.Sl3436 (StIn6 stepH6)
open Found.Sn3424 (cB)
open Found.Sn3455 (srcF v0F LmF IcF)
open Found.Sn3482 (lpo_layout loopProgO)

/-- **the counted loop with an empty counter at the exit, with the body hypothesis for the rounds below N.** -/
theorem loop_genE (prog : List Ins) (o K e q : Nat) (hp : nthI prog o = some (.pop K e (o + 1) (o + 1)))
    (hj : nthI prog q = some (.jmp o)) (Q : Nat -> (Nat -> List Bool) -> Prop) (c : Nat -> Nat) (N : Nat)
    (hQK : forall j x l, Q j x -> Q j (upd x K l))
    (hbody : forall j, j < N -> forall x, Q j x ->
      Exists fun n => Exists fun y => n <= c j /\ Runs prog n (o + 1) x q y /\ Q (j + 1) y /\ y K = x K) :
    forall k j x, j + k <= N -> Q j x -> x K = List.replicate k false ->
      Exists fun n => Exists fun y => n <= totC c j k /\ Runs prog n o x e y /\ Q (j + k) y /\ y K = []
  | 0, j, x, _, hq, hK => ⟨1, x, Nat.le_refl 1, Found.Pnp2869.run1_popE prog o K e (o + 1) (o + 1) hp x hK, hq, hK⟩
  | k + 1, j, x, hN, hq, hK => by
    have e1 : j + 1 + k = j + (k + 1) := (Nat.add_assoc j 1 k).trans (congrArg (Nat.add j) (Nat.add_comm 1 k))
    have hjN : j < N := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right j k)) hN
    have r1 := Found.Pnp2869.run1_pop0 prog o K e (o + 1) (o + 1) hp x (List.replicate k false) hK
    have ⟨n, y, hn, R, hy, yK⟩ := hbody j hjN (upd x K (List.replicate k false)) (hQK j x (List.replicate k false) hq)
    have yK' : y K = List.replicate k false := yK.trans (Found.Pnp20.upd_same x K _)
    have ⟨n2, y2, hn2, R2, hy2, hK2⟩ :=
      loop_genE prog o K e q hp hj Q c N hQK hbody k (j + 1) y (Nat.le_trans (Nat.le_of_eq e1) hN) hy yK'
    refine ⟨1 + n + (1 + n2), y2, ?_, ?_, ?_, hK2⟩
    · exact Nat.add_le_add (Nat.add_le_add_left hn 1) (Nat.add_le_add_left hn2 1)
    · exact runs_seq prog _ _ o q e x y y2
        (runs_seq prog 1 n o (o + 1) q x _ y r1 R) (runs_seq prog 1 n2 q o e y y y2 (Found.Pnp2869.run1_jmp prog q o hj y) R2)
    · rw [<- e1]
      exact hy2

/-- **the phase loop, with the hypotheses for the rounds below N.** -/
theorem loop_phaseE (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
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
    (N : Nat) (hall : forall j, j < N -> GoodF P e h m L (itG h h2 src j v0) src /\ P2 (false :: foldS h (itG h h2 src j v0) src) /\
      pe e2 (false :: foldS h (itG h h2 src j v0) src).length <= m2) :
    forall k j x, j + k <= N -> (x S = itG h h2 src j v0 /\ x Tsrc = src /\ x Tb = [] /\ x T1 = [] /\ x T2 = [] /\ x T = [] /\ x C = [] /\ x Tc = [] /\ x U = [] /\
      (forall d, x (d + s) = []) /\ (forall i, OutR s S T C Tc U Tb Tsrc T1 T2 i -> Nat.beq i K = false -> x i = x0 i)) -> x K = List.replicate k false ->
      Exists fun n => Exists fun y => n <= totC (cP h h2 src v0 F F2 m L m2) j k /\ Runs prog n o x ex y /\
        (y S = itG h h2 src (j + k) v0 /\ y Tsrc = src /\ y Tb = [] /\ y T1 = [] /\ y T2 = [] /\ y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\
      (forall d, y (d + s) = []) /\ (forall i, OutR s S T C Tc U Tb Tsrc T1 T2 i -> Nat.beq i K = false -> y i = x0 i)) /\ y K = [] := by
  intro k
  have ⟨kS0, kSS, kST, kSC, kSTc, kSU, kSTb, kSm⟩ := hK
  have ⟨mSrc, mTb, mT1, mT2⟩ := Found.Sn3415.mem4 K Tsrc Tb T1 T2 kSm
  have kne : forall (x : Nat -> List Bool) (l : List Bool) (i : Nat), Nat.beq i K = false -> upd x K l i = x i :=
    fun x l i hi => Found.Pnp20.upd_other x K i l hi
  refine loop_genE prog o K ex _ hp hj
    (fun j x => (x S = itG h h2 src j v0 /\ x Tsrc = src /\ x Tb = [] /\ x T1 = [] /\ x T2 = [] /\ x T = [] /\ x C = [] /\ x Tc = [] /\ x U = [] /\
      (forall d, x (d + s) = []) /\ (forall i, OutR s S T C Tc U Tb Tsrc T1 T2 i -> Nat.beq i K = false -> x i = x0 i))) (cP h h2 src v0 F F2 m L m2) N ?_ ?_ k
  · intro j x l q
    have ⟨qS, qsrc, qTb, q1, q2, qT, qC, qTc, qU, qs, qo⟩ := q
    exact ⟨(kne x l S (Found.Pnp2756.beq_symm_false _ _ kSS)).trans qS, (kne x l Tsrc (Found.Pnp2756.beq_symm_false _ _ mSrc)).trans qsrc, (kne x l Tb (Found.Pnp2756.beq_symm_false _ _ kSTb)).trans qTb,
      (kne x l T1 (Found.Pnp2756.beq_symm_false _ _ mT1)).trans q1, (kne x l T2 (Found.Pnp2756.beq_symm_false _ _ mT2)).trans q2, (kne x l T (Found.Pnp2756.beq_symm_false _ _ kST)).trans qT,
      (kne x l C (Found.Pnp2756.beq_symm_false _ _ kSC)).trans qC, (kne x l Tc (Found.Pnp2756.beq_symm_false _ _ kSTc)).trans qTc, (kne x l U (Found.Pnp2756.beq_symm_false _ _ kSU)).trans qU,
      fun d => (kne x l (d + s) (Found.Pnp759.beq_false_of_lt K (d + s) (Nat.lt_of_lt_of_le kS0 (Nat.le_add_left s d)))).trans (qs d),
      fun i ho hi => (kne x l i hi).trans (qo i ho hi)⟩
  · intro j hjN x q
    have ⟨qS, qsrc, qTb, q1, q2, qT, qC, qTc, qU, qs, qo⟩ := q
    have ⟨hG0, hP0, hm0⟩ := hall j hjN
    have hG : GoodF P e h m L (itG h h2 src j v0) (x Tsrc) := by rw [qsrc]; exact hG0
    have hP : P2 (false :: foldS h (itG h h2 src j v0) (x Tsrc)) := by rw [qsrc]; exact hP0
    have hm : pe e2 (false :: foldS h (itG h h2 src j v0) (x Tsrc)).length <= m2 := by rw [qsrc]; exact hm0
    have ⟨n, y, hn, R, yS, ysrc, yTb, yT, yC, yTc, yU, ys, yo, y1, y2⟩ :=
      Found.Sn3413.phase_frame P F e h hF P2 F2 e2 h2 hF2 prog (o + 1) Tsrc T1 T2 s S T C Tc U Tb m L m2 hsub hsub2 hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU d1 d2 d3 d4 d5 d6 mS mT mC mTc mU ms rS rT rC rTc rU hsrc hT1s hT2s e1S e1T e1C e1Tc e1U e1b e2S e2T e2C e2Tc e2U e2b
        (itG h h2 src j v0) x hG hP hm qS qTb q1 q2 qT qC qTc qU qs
    rw [qsrc] at hn yS
    exact ⟨n, y, hn, R, ⟨yS, ysrc.trans qsrc, yTb, y1, y2, yT, yC, yTc, yU, ys,
      fun i ho hi => (yo i ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2.1 ho.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.2).trans
        (qo i ho hi)⟩, yo K kS0 kSS kST kSC kSTc kSU kSTb kSm⟩

/-- **the step bound of the phase loop, with the hypotheses for the rounds below N.** -/
theorem loop_boundE (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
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
    (N : Nat) (hall : forall j, j < N -> GoodF P e h m L (itG h h2 src j v0) src /\ P2 (false :: foldS h (itG h h2 src j v0) src) /\
      pe e2 (false :: foldS h (itG h h2 src j v0) src).length <= m2)
    (La Lb : Nat) (hLa : forall j, j < N -> (foldS h (itG h h2 src j v0) src).length <= La)
    (hLb : forall j, j < N -> (itG h h2 src (j + 1) v0).length <= Lb)
    (k j : Nat) (hN : j + k <= N) (x : Nat -> List Bool) (hq : QL s S T C Tc U Tb Tsrc T1 T2 K h h2 src v0 x0 j x) (hxK : x K = List.replicate k false) :
    Exists fun n => Exists fun y => n <= k * (cB src.length La Lb F F2 m L m2 + 2) + 1 /\ Runs prog n o x ex y /\
      QL s S T C Tc U Tb Tsrc T1 T2 K h h2 src v0 x0 (j + k) y /\ y K = [] := by
  have ⟨n, y, hn, R, hy, hyK⟩ := loop_phaseE P F e h hF P2 F2 e2 h2 hF2 prog o Tsrc T1 T2 s S T C Tc U Tb m L m2 K ex
    hsub hsub2 hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU d1 d2 d3 d4 d5 d6 mS mT mC mTc mU ms rS rT rC rTc rU hsrc hT1s hT2s e1S e1T e1C e1Tc e1U e1b e2S e2T e2C e2Tc e2U e2b hp hj hK src v0 x0 N hall k j x hN hq hxK
  exact ⟨n, y, Nat.le_trans hn (Found.Pnp3419.totC_leR _ _ k j (fun i hi => cP_le h h2 src v0 F F2 m L m2 La Lb (j + i) (hLa (j + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi j) hN)) (hLb (j + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi j) hN)))), R, hy, hyK⟩

/-- **the decider round loop: N phases with every round hypothesis discharged.** -/
theorem loop_decE (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P0 : List (Prod (List Bool) Bool)) (h0 : forall p, List.Mem p P0 -> p.1.length <= k)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (prog : List Ins) (o Tsrc T1 T2 s S T C Tc U Tb m m2 K ex : Nat)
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
    (N : Nat) (hm : pe e (LmF n Lq l M hh g k P0.length N + 1) <= m)
    (hm2 : pe e2 (LmF n Lq l M hh g k P0.length N + 1) <= m2)
    (x0 x : Nat -> List Bool)
    (hq : QL s S T C Tc U Tb Tsrc T1 T2 K stepH6 h2 (srcF k f) (v0F n Lq l M hh g k P0) x0 0 x)
    (hxK : x K = List.replicate N false) :
    Exists fun nn => Exists fun y => nn <= N * (cB (srcF k f).length (LmF n Lq l M hh g k P0.length N) (LmF n Lq l M hh g k P0.length N) F F2 m (LmF n Lq l M hh g k P0.length N) m2 + 2) + 1 /\
      Runs prog nn o x ex y /\ QL s S T C Tc U Tb Tsrc T1 T2 K stepH6 h2 (srcF k f) (v0F n Lq l M hh g k P0) x0 N y /\ y K = [] := by
  have hall : forall j, j < N -> GoodF StIn6 e stepH6 m (LmF n Lq l M hh g k P0.length N) (itG stepH6 h2 (srcF k f) j (v0F n Lq l M hh g k P0)) (srcF k f) /\
      (fun _ => True) (false :: foldS stepH6 (itG stepH6 h2 (srcF k f) j (v0F n Lq l M hh g k P0)) (srcF k f)) /\
      pe e2 (false :: foldS stepH6 (itG stepH6 h2 (srcF k f) j (v0F n Lq l M hh g k P0)) (srcF k f)).length <= m2 :=
    fun j hj => ⟨Found.Sn3449.hall_good n Lq l M hh g f k P0 h0 N e m hm j hj, True.intro,
      Found.Sn3449.hm2_round n Lq l M hh g f k P0 h0 N j hj e2 m2 hm2⟩
  have r := loop_boundE StIn6 F e stepH6 hF (fun _ => True) F2 e2 h2 hF2 prog o Tsrc T1 T2 s S T C Tc U Tb m (LmF n Lq l M hh g k P0.length N) m2 K ex hsub hsub2 hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU d1 d2 d3 d4 d5 d6 mS mT mC mTc mU ms rS rT rC rTc rU hsrc hT1s hT2s e1S e1T e1C e1Tc e1U e1b e2S e2T e2C e2Tc e2U e2b hp hj hK (srcF k f) (v0F n Lq l M hh g k P0) x0 N hall
    (LmF n Lq l M hh g k P0.length N) (LmF n Lq l M hh g k P0.length N)
    (fun j hj => Found.Sn3449.hLa_round n Lq l M hh g f k P0 h0 N j hj)
    (fun j hj => Found.Sn3449.hLb_round n Lq l M hh g f k P0 h0 N j hj)
    N 0 (Nat.le_of_eq (Nat.zero_add N)) x hq hxK
  rw [Nat.zero_add] at r
  exact r

/-- **the decider round loop at base o inside a host program.** -/
theorem loop_decOE (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P0 : List (Prod (List Bool) Bool)) (h0 : forall p, List.Mem p P0 -> p.1.length <= k)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (prog : List Ins) (o m m2 ex N : Nat) (hL : Sub prog o (loopProgO o 7 8 9 11 1 2 3 4 5 6 m m2 10 ex F F2))
    (hm : pe e (LmF n Lq l M hh g k P0.length N + 1) <= m) (hm2 : pe e2 (LmF n Lq l M hh g k P0.length N + 1) <= m2)
    (x0 x : Nat -> List Bool)
    (hq : QL 11 1 2 3 4 5 6 7 8 9 10 stepH6 h2 (srcF k f) (v0F n Lq l M hh g k P0) x0 0 x)
    (hxK : x 10 = List.replicate N false) :
    Exists fun nn => Exists fun y => nn <= N * (cB (srcF k f).length (LmF n Lq l M hh g k P0.length N) (LmF n Lq l M hh g k P0.length N) F F2 m (LmF n Lq l M hh g k P0.length N) m2 + 2) + 1 /\
      Runs prog nn o x ex y /\
      QL 11 1 2 3 4 5 6 7 8 9 10 stepH6 h2 (srcF k f) (v0F n Lq l M hh g k P0) x0 N y /\ y 10 = [] :=
  match lpo_layout prog o 7 8 9 11 1 2 3 4 5 6 m m2 10 ex F F2 hL with
  | ⟨hs1, hs2, hp, hj⟩ =>
  loop_decE n Lq l M hh g f k P0 h0 F e hF F2 e2 hF2 prog o 7 8 9 11 1 2 3 4 5 6 m m2 10 ex hs1 hs2 (Nat.le_add_left 2 9 : 1 < 11) (Nat.le_add_left 3 8 : 2 < 11) (Nat.le_add_left 4 7 : 3 < 11) (Nat.le_add_left 5 6 : 4 < 11) (Nat.le_add_left 6 5 : 5 < 11) (Nat.le_add_left 7 4 : 6 < 11) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Found.Sn3459.msR rfl rfl rfl rfl rfl (Nat.le_add_left 8 3 : 7 < 11) (Nat.le_add_left 9 2 : 8 < 11) (Nat.le_add_left 10 1 : 9 < 11) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp hj Found.Sn3459.oK N hm hm2 x0 x hq hxK

end Found.Sn3551

#print axioms Found.Sn3551.loop_genE
#print axioms Found.Sn3551.loop_phaseE
#print axioms Found.Sn3551.loop_boundE
#print axioms Found.Sn3551.loop_decE
#print axioms Found.Sn3551.loop_decOE
