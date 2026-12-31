/-
  T330 generated piece Sl3455 (gen_seedless.py from found/Pnp3455, seedless count of Pnp3613/Pnp3614). found/Sl3455 -- H67 route (i), near-linear decider, step (c4g-14c-8d): the decider round loop.
  The round program stepH6 and the update h2 are register programs on their domains (rmd_step under NPinP, a theorem
  hypothesis only, never an axiom; rmd_h2 with no hypothesis). Plugging the round hypotheses of Pnp3449 (hall_good,
  hLa_round, hLb_round, hm2_round) into the phase loop loop_boundB (Pnp3444): for the source srcF k f, the start state
  v0F, a clock m with pe e (LmF + 1) <= m and a clock m2 with pe e2 (LmF + 1) <= m2, the loop runs N phases from
  phase 0 in at most N (cB + 2) + 1 steps and ends in the state of round N (loop_dec). Only the layout hypotheses of
  the program (its blocks, registers and jumps) remain.
    * srcF, IcF, v0F, LmF, rmd_step, rmd_h2, loop_dec.
  CIC dependence: none.
-/
import found.Sl3449
import found.Pnp3444
import found.Pnp3614
namespace Found.Sl3455
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd nthI)
open Found.Pnp21 (Runs runs_seq)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf170 (callB)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3362 (eB)
open Found.Pnp3366 (GoodF foldS bodyB)
open Found.Pnp3400 (exA)
open Found.Pnp3401 (roundBlk)
open Found.Pnp3403 (callAt)
open Found.Pnp2346 (memN)
open Found.Pnp3410 (totC)
open Found.Pnp3415 (itG OutR cP)
open Found.Pnp3424 (cB cP_le QL)
open Found.Pnp4 (enc)
open Found.Pnp614 (cList)
open Found.Pnp8 (allBits)
open Found.Pnp3112 (seedL)
open Found.Pnp3379 (cSP)
open Found.Pnp3614 (itemM)
open Found.Sl3436 (stT stepH6 StIn6)
open Found.Sl3440 (h2)
open Found.Sl3449 (LmaxF)
open Found.Pnp3035 (NPinP)
open Found.Pnp625 (zs)

/-- the source of the loop: the truth table of f on all points of length k. -/
def srcF (k : Nat) (f : List Bool -> Bool) : List Bool := (allBits k).map f

/-- the number of seed items. -/
def IcF (Lq l M : Nat) (g : Nat -> List (List Bool)) : Nat := (cList (fun x => x) (seedL (itemM Lq l g) M)).length

/-- the start state of the loop. -/
def v0F (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (k : Nat) (P0 : List (Prod (List Bool) Bool)) : List Bool :=
  stT (IcF Lq l M g + 1) [] (zs k) (cSP n Lq l hh P0) (cList (fun x => x) (seedL (itemM Lq l g) M)) (enc [] [])

/-- the common state bound of all rounds. -/
def LmF (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (k P0n N : Nat) : Nat := LmaxF n Lq l hh k (IcF Lq l M g) P0n N

/-- **the round program is a register program (under NPinP).** -/
theorem rmd_step (hp : NPinP) : Exists fun F => Exists fun e => CompRMD StIn6 F e stepH6 :=
  Found.Pnp3352.rm_of_cf StIn6 stepH6 (Found.Sl3436.cf_stepH6 hp)

/-- **the update is a register program.** -/
theorem rmd_h2 : Exists fun F => Exists fun e => CompRMD (fun _ => True) F e h2 :=
  Found.Pnp3352.rm_of_cf (fun _ => True) h2 Found.Sl3440.cf_h2

/-- **the decider round loop: N phases with every round hypothesis discharged.** -/
theorem loop_dec (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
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
      Runs prog nn o x ex y /\ QL s S T C Tc U Tb Tsrc T1 T2 K stepH6 h2 (srcF k f) (v0F n Lq l M hh g k P0) x0 N y := by
  have hall : forall j, j < N -> GoodF StIn6 e stepH6 m (LmF n Lq l M hh g k P0.length N) (itG stepH6 h2 (srcF k f) j (v0F n Lq l M hh g k P0)) (srcF k f) /\
      (fun _ => True) (false :: foldS stepH6 (itG stepH6 h2 (srcF k f) j (v0F n Lq l M hh g k P0)) (srcF k f)) /\
      pe e2 (false :: foldS stepH6 (itG stepH6 h2 (srcF k f) j (v0F n Lq l M hh g k P0)) (srcF k f)).length <= m2 :=
    fun j hj => ⟨Found.Sl3449.hall_good n Lq l M hh g f k P0 h0 N e m hm j hj, True.intro,
      Found.Sl3449.hm2_round n Lq l M hh g f k P0 h0 N j hj e2 m2 hm2⟩
  have r := Found.Pnp3444.loop_boundB StIn6 F e stepH6 hF (fun _ => True) F2 e2 h2 hF2 prog o Tsrc T1 T2 s S T C Tc U Tb m (LmF n Lq l M hh g k P0.length N) m2 K ex hsub hsub2 hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU d1 d2 d3 d4 d5 d6 mS mT mC mTc mU ms rS rT rC rTc rU hsrc hT1s hT2s e1S e1T e1C e1Tc e1U e1b e2S e2T e2C e2Tc e2U e2b hp hj hK (srcF k f) (v0F n Lq l M hh g k P0) x0 N hall
    (LmF n Lq l M hh g k P0.length N) (LmF n Lq l M hh g k P0.length N)
    (fun j hj => Found.Sl3449.hLa_round n Lq l M hh g f k P0 h0 N j hj)
    (fun j hj => Found.Sl3449.hLb_round n Lq l M hh g f k P0 h0 N j hj)
    N 0 (Nat.le_of_eq (Nat.zero_add N)) x hq hxK
  rw [Nat.zero_add] at r
  exact r

end Found.Sl3455

#print axioms Found.Sl3455.rmd_step
#print axioms Found.Sl3455.rmd_h2
#print axioms Found.Sl3455.loop_dec
