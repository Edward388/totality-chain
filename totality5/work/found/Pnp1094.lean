/-
  T330 piece 1094. found/Pnp1094 -- stage tools for the universal check bound (route (a)-2, route
  R1, the time count (viii): a bounded stage lifts register length bounds -- every register grows by
  at most the step bound (Pnp1016) --, pre- and postconditions can be changed along implications,
  and the register stage of Pnp1092 is a StageSpecB whose condition is that every pass succeeds).

  stage_lenB, stage_mapB, rspecL.
    * stage_lenB, stage_mapB, rspecL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1092

namespace Found.Pnp1094

open Found.Pnp774 (IIns)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns)
open Found.Pnp810 (trs)
open Found.Pnp825 (Eff)
open Found.Pnp828 (passE)
open Found.Pnp904 (RecLoop recloop_acc recloop_rej)
open Found.Pnp906 (first_bad)
open Found.Pnp927 (cs20 ne_beq)
open Found.Pnp931 (PcOk)
open Found.Pnp933 (UPre RegBodyAt reg_acc reg_rej)

open Found.Pnp849 (nthN)
open Found.Pnp930 (clL)
open Found.Pnp822 (encP)
open Found.Pnp1028 (cCore)
open Found.Pnp934 (RegStageAt)

open Found.Pnp1011 (StageSpecB)
open Found.Pnp1092 (UPreL)
open Found.Pnp1034 (cR)

theorem stage_lenB (xs : List (List Bool)) (q : List IIns) (o o' Bad : Nat) (Pre Post : (Nat -> List Bool) -> Prop)
    (C : Prop) (Bd : Nat) (h : StageSpecB xs q o o' Bad Pre Post C Bd) (M : Nat) :
    StageSpecB xs q o o' Bad (fun x => Pre x /\ forall r, (x r).length <= M)
      (fun y => Post y /\ forall r, (y r).length <= M + Bd) C Bd :=
  ⟨fun x hx hc => match h.1 x hx.1 hc with
    | ⟨N, y, b, R, p⟩ => ⟨N, y, b, R, p, fun r =>
        Nat.le_trans (Found.Pnp1016.iruns_len xs q N o o' x y R r) (Nat.add_le_add (hx.2 r) b)⟩,
   fun x hx hn => h.2 x hx.1 hn⟩

theorem stage_mapB (xs : List (List Bool)) (q : List IIns) (o o' Bad : Nat) (Pre Post Pre' Post' : (Nat -> List Bool) -> Prop)
    (C C' : Prop) (Bd Bd' : Nat) (h : StageSpecB xs q o o' Bad Pre Post C Bd) (hP : forall x, Pre' x -> Pre x)
    (hQ : forall y, Post y -> Post' y) (hC : C' -> C) (hC' : C -> C') (hB : Bd <= Bd') :
    StageSpecB xs q o o' Bad Pre' Post' C' Bd' :=
  ⟨fun x hx hc => match h.1 x (hP x hx) (hC hc) with
    | ⟨N, y, b, R, p⟩ => ⟨N, y, Nat.le_trans b hB, R, hQ y p⟩,
   fun x hx hn => match h.2 x (hP x hx) (fun c => hn (hC' c)) with
    | ⟨N, y, b, R⟩ => ⟨N, y, Nat.le_trans b hB, R⟩⟩

section
variable (xs xsim : List (List Bool)) (q : List IIns) (o2 o3 o kL kP f Z O0 F T1 eF eT X : Nat)
  (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done : Nat)
  (h : RegStageAt q o2 o3 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done)
  (w : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (T K : Nat)
  (hkL : nthS xs kL = some (encLog w lg T)) (hP : PcOk xs xsim kP ku0 ku1 ku2 kuN w lg ef T)
  (S0 J cb Sx : Nat)
  (hE : forall p1 ins p2 sP, nthS xs kP = some (encP (p1 ++ ins :: p2) sP) -> Found.Pnp1025.eF ins <= S0)
  (hJ : T * (w + 2) < Found.Pnp9.pow2 J) (hSx : T * (cb + 2) + 1 + T <= Sx)
  (hcbK : forall t, t < K -> forall t' p1 ins p2 sP m, t' < T -> nthS xs kP = some (encP (p1 ++ ins :: p2) sP) ->
      (lg t').pc = p1.length -> w = (lg t').pc + m ->
      cCore S0 m (lg t').pc J p1 ins t + 15 * (S0 + cCore S0 m (lg t').pc J p1 ins t + 1) <= cb)

include h hkL hP hE hJ hSx hcbK in
theorem rspecL :
    StageSpecB xs q o2 o3 bad (fun x => UPreL S0 w T Sx 0 x /\ x 25 = trs K) (UPreL S0 w T Sx K)
      (forall r, r < K -> (passE xsim (fun _ => []) lg ef r T).2 = true) (K * (cR T cb Sx + 2) + 1) :=
  ⟨fun x hx hc => Found.Pnp1092.rstage_accL xs xsim q o2 o3 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h w lg ef T K hkL hP S0 J cb Sx hE hJ hSx hcbK x hx.1 hx.2 hc,
   fun x hx hn => Found.Pnp1092.rstage_rejL xs xsim q o2 o3 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h w lg ef T K hkL hP S0 J cb Sx hE hJ hSx hcbK x hx.1 hx.2
     (Found.Pnp976.some_false (fun r => (passE xsim (fun _ => []) lg ef r T).2) K hn)⟩

end

end Found.Pnp1094

#print axioms Found.Pnp1094.stage_lenB
#print axioms Found.Pnp1094.stage_mapB
#print axioms Found.Pnp1094.rspecL
