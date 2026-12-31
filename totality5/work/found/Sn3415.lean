/-
  T330 generated piece Sn3415 (gen_seedless.py from found/Nc3415, seedless count of Pnp3613/Pnp3614). found/Sn3415 -- H67 route (i), near-linear decider, step (c4g-13c-2): the phase loop.
  With a counter register K holding k bits, a pop at o, the phase of Pnp3413 at o + 1 and a jump back at its exit,
  the program runs the phase k times: the state register S goes from v0 to itG h h2 src k v0, where one step is
  v |-> h2 (false :: foldS h v src), the source Tsrc is kept, the work registers end empty and every other register
  below s (other than K) is kept (loop_phase). The steps are at most totC (cP ...) 0 k.
    * itG, OutR, cP, loop_phase.
  CIC dependence: none.
-/
import found.Pnp3410
import found.Sn3413
import found.Pnp2756
import found.Pnp759
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3415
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

/-- the state after j phases. -/
def itG (h h2 : List Bool -> List Bool) (src : List Bool) : Nat -> List Bool -> List Bool
  | 0, v => v
  | j + 1, v => h2 (false :: foldS h (itG h h2 src j v) src)

/-- a register outside the phase's work and copy registers. -/
def OutR (s S T C Tc U Tb Tsrc T1 T2 i : Nat) : Prop :=
  i < s /\ Nat.beq i S = false /\ Nat.beq i T = false /\ Nat.beq i C = false /\ Nat.beq i Tc = false /\
    Nat.beq i U = false /\ Nat.beq i Tb = false /\ memN i [Tsrc, Tb, T1, T2] = false

theorem or_f {a b : Bool} (h : (a || b) = false) : a = false /\ b = false := by
  cases a
  · exact ⟨rfl, h⟩
  · exact absurd h (fun e => Bool.noConfusion e)

theorem mem4 (i a b c d : Nat) (h : memN i [a, b, c, d] = false) :
    Nat.beq i a = false /\ Nat.beq i b = false /\ Nat.beq i c = false /\ Nat.beq i d = false :=
  have h1 := or_f h
  have h2 := or_f h1.2
  have h3 := or_f h2.2
  have h4 := or_f h3.2
  ⟨h1.1, h2.1, h3.1, h4.1⟩

/-- the step bound of phase j. -/
def cP (h h2 : List Bool -> List Bool) (src v0 : List Bool) (F F2 : List Ins) (m L m2 : Nat) (j : Nat) : Nat :=
  10 * src.length + 3 + ((bodyB L m L (maxR F + 17) + 2) * src.length + 1) +
        (((3 * (foldS h (itG h h2 src j v0) src).length + 1) + (3 * (foldS h (itG h h2 src j v0) src).length + 1) + 1 + m2) +
          callB (false :: foldS h (itG h h2 src j v0) src).length m2 (maxR F2 + 17) +
          ((3 * (itG h h2 src (j + 1) v0).length + 1) + (3 * (itG h h2 src (j + 1) v0).length + 1)) + 1)

/-- **the phase loop.** -/
theorem loop_phase (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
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
      pe e2 (false :: foldS h (itG h h2 src j v0) src).length <= m2) :
    forall k j x, (x S = itG h h2 src j v0 /\ x Tsrc = src /\ x Tb = [] /\ x T1 = [] /\ x T2 = [] /\ x T = [] /\ x C = [] /\ x Tc = [] /\ x U = [] /\
      (forall d, x (d + s) = []) /\ (forall i, OutR s S T C Tc U Tb Tsrc T1 T2 i -> Nat.beq i K = false -> x i = x0 i)) -> x K = List.replicate k false ->
      Exists fun n => Exists fun y => n <= totC (cP h h2 src v0 F F2 m L m2) j k /\ Runs prog n o x ex y /\
        (y S = itG h h2 src (j + k) v0 /\ y Tsrc = src /\ y Tb = [] /\ y T1 = [] /\ y T2 = [] /\ y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\
      (forall d, y (d + s) = []) /\ (forall i, OutR s S T C Tc U Tb Tsrc T1 T2 i -> Nat.beq i K = false -> y i = x0 i)) := by
  intro k
  have ⟨kS0, kSS, kST, kSC, kSTc, kSU, kSTb, kSm⟩ := hK
  have ⟨mSrc, mTb, mT1, mT2⟩ := mem4 K Tsrc Tb T1 T2 kSm
  have kne : forall (x : Nat -> List Bool) (l : List Bool) (i : Nat), Nat.beq i K = false -> upd x K l i = x i :=
    fun x l i hi => Found.Pnp20.upd_other x K i l hi
  refine Found.Pnp3410.loop_gen prog o K ex _ hp hj
    (fun j x => (x S = itG h h2 src j v0 /\ x Tsrc = src /\ x Tb = [] /\ x T1 = [] /\ x T2 = [] /\ x T = [] /\ x C = [] /\ x Tc = [] /\ x U = [] /\
      (forall d, x (d + s) = []) /\ (forall i, OutR s S T C Tc U Tb Tsrc T1 T2 i -> Nat.beq i K = false -> x i = x0 i))) (cP h h2 src v0 F F2 m L m2) ?_ ?_ k
  · intro j x l q
    have ⟨qS, qsrc, qTb, q1, q2, qT, qC, qTc, qU, qs, qo⟩ := q
    exact ⟨(kne x l S (Found.Pnp2756.beq_symm_false _ _ kSS)).trans qS, (kne x l Tsrc (Found.Pnp2756.beq_symm_false _ _ mSrc)).trans qsrc, (kne x l Tb (Found.Pnp2756.beq_symm_false _ _ kSTb)).trans qTb,
      (kne x l T1 (Found.Pnp2756.beq_symm_false _ _ mT1)).trans q1, (kne x l T2 (Found.Pnp2756.beq_symm_false _ _ mT2)).trans q2, (kne x l T (Found.Pnp2756.beq_symm_false _ _ kST)).trans qT,
      (kne x l C (Found.Pnp2756.beq_symm_false _ _ kSC)).trans qC, (kne x l Tc (Found.Pnp2756.beq_symm_false _ _ kSTc)).trans qTc, (kne x l U (Found.Pnp2756.beq_symm_false _ _ kSU)).trans qU,
      fun d => (kne x l (d + s) (Found.Pnp759.beq_false_of_lt K (d + s) (Nat.lt_of_lt_of_le kS0 (Nat.le_add_left s d)))).trans (qs d),
      fun i ho hi => (kne x l i hi).trans (qo i ho hi)⟩
  · intro j x q
    have ⟨qS, qsrc, qTb, q1, q2, qT, qC, qTc, qU, qs, qo⟩ := q
    have ⟨hG0, hP0, hm0⟩ := hall j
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

end Found.Sn3415

#print axioms Found.Sn3415.or_f
#print axioms Found.Sn3415.mem4
#print axioms Found.Sn3415.loop_phase
