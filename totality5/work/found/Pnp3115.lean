/-
  T330 piece 3115. found/Pnp3115 -- H67 route (i), MagU piece MU3c-28a: the per-seed threshold as one HitL query.
  The decider's answer for seed m is a threshold over the seed words g m (ansH of Pnp3114), not one HitL query. The
  query qT thr w computes the threshold thr w itself and then outputs a fixed input of HitL that is in HitL (yI = [],
  hitL_yI) or one that is not (nI, hitL_nI), so HitL (qT thr w) = thr w (hit_qT). With thrF, which reads the newest
  first point list, the candidate and the seed index m (the length of the seed string tr m) from the query input and
  returns ansH, the answer hypothesis of loop_ctrH holds (hq_thr), so the loop with the query qT thrF computes the
  hitZ rounds of Pnp2685 (loop_thr).
    * yI, nI, hitL_yI, hitL_nI, qT, hit_qT, thrF, hq_thr, loop_thr.
  CIC dependence: none.
-/
import found.Pnp3114
namespace Found.Pnp3115
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp23 (tr tr_len)
open Found.Owf215 (iterL)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp2181 (sET sET_enc)
open Found.Pnp614 (cList)
open Found.Pnp2636 (amin)
open Found.Pnp2638 (iterP)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR ptOf)
open Found.Pnp3069 (st)
open Found.Pnp3076 (decC decC_ok)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (revL ptL)
open Found.Pnp3109 (revL_revL)
open Found.Pnp3111 (qfL)
open Found.Pnp3112 (seedL)
open Found.Pnp3114 (ansH loop_ctrH)

/-- an input in HitL. -/
def yI : List Bool := []
/-- an input not in HitL. -/
def nI : List Bool := Found.Pnp2676.hIn 0 0 0 0 (enc [] []) [false] [] [true]

theorem hitL_yI : Found.Pnp2676.HitL yI = true := rfl
set_option maxRecDepth 100000 in
theorem hitL_nI : Found.Pnp2676.HitL nI = false := rfl

/-- compute the answer, then output a fixed yes or no input of HitL. -/
def qT (thr : List Bool -> Bool) (w : List Bool) : List Bool := cond (thr w) yI nI

theorem hit_qT (thr : List Bool -> Bool) (w : List Bool) : Found.Pnp2676.HitL (qT thr w) = thr w := by
  unfold qT
  cases thr w with
  | true => exact hitL_yI
  | false => exact hitL_nI

/-- the threshold answer read from a query input enc (enc (enc (code of the newest first point list) cR) y') (enc x []). -/
def thrF (n L l M hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (w : List Bool) : Bool :=
  ansH n L l M hh f g (revL (decC (.list (.list .bool)) (fET (fET (fET w))))) (sET (fET w)) (fET (sET w)).length

/-- **the answer hypothesis of loop_ctrH for the query qT thrF.** -/
theorem hq_thr (n L l M hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (cR : List Bool)
    (ps : List (List Bool)) (y' : List Bool) (m : Nat) :
    Found.Pnp2676.HitL (qT (thrF n L l M hh f g)
      (enc (enc (enc (cV (vc (.list (.list .bool)) (revL ps))) cR) y') (enc (tr m) []))) = ansH n L l M hh f g ps y' m := by
  rw [hit_qT]
  unfold thrF
  rw [fET_enc, fET_enc, fET_enc, sET_enc, sET_enc, fET_enc, tr_len]
  exact congrArg (fun z => ansH n L l M hh f g z y' m)
    ((congrArg revL (decC_ok (.list (.list .bool)) (revL ps))).trans (revL_revL ps))

/-- **the loop with the query qT thrF computes the hitZ rounds of Pnp2685.** -/
theorem loop_thr (n L l M c hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (cR d : List Bool)
    (pts : List (List Bool)) (hne : pts ≠ []) (j : Nat) :
    revL (decC (CT (.list (.list .bool))) (ptOf (iterL (stepR (Fr2 (qfL (qT (thrF n L l M hh f g))) (ptL (P := .list .bool) (fun y => y)))) j
      (st (cList (fun x => x) (seedL tr M)) cR (enc (cList (fun x => x) pts) [])
        (cV (vc (CT (.list (.list .bool))) (((0 : Nat), []) : Ty.D (CT (.list (.list .bool)))))))))).2 =
      iterP (fun ps => amin (Found.Pnp2685.ctrH n L l M c hh f g ps) d pts) j [] :=
  loop_ctrH (qT (thrF n L l M hh f g)) tr n L l M c hh f g cR d pts hne
    (fun ps y' m _ => hq_thr n L l M hh f g cR ps y' m) j

end Found.Pnp3115

#print axioms Found.Pnp3115.hitL_yI
#print axioms Found.Pnp3115.hitL_nI
#print axioms Found.Pnp3115.hit_qT
#print axioms Found.Pnp3115.hq_thr
#print axioms Found.Pnp3115.loop_thr
