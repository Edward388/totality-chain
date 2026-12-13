/-
  T330 piece 934. found/Pnp934 -- the register stage of the universal verifier (route (a)-2, route
  R1: the outer loop over registers r < K of Pnp907 with the register body of Pnp933, counter 25).

  RegStageAt: a record loop at o2 with counter 25, its body the register body of Pnp933 at o2 + 1
  ending at Done + 1. With empty initial registers, from UPre 0 and 25 holding K ones, the run
  reaches o3 with UPre K when every register r < K passes (rstage_acc), and reaches bad when some
  register fails (rstage_rej).
    * RegStageAt; upre_k, rstage_acc, rstage_rej.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp933

namespace Found.Pnp934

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

structure RegStageAt (q : List IIns) (o2 o3 o kL kP f Z O0 F T1 eF eT X : Nat)
    (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done : Nat) :
    Prop where
  lp : RecLoop q o2 25 o3 (Done + 1)
  bd : RegBodyAt q (o2 + 1) o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done

theorem upre_k (w T t : Nat) (x x' : Nat -> List Bool) (hi : UPre w T t x)
    (hx : forall i, Nat.beq i 25 = false -> x' i = x i) : UPre w T t x' := by
  obtain ⟨a1, a2, a3, a4, a5, a7, a8, a11, a12, a14, az, a13, a19, a0⟩ := hi
  refine ⟨by rw [hx 1 rfl]; exact a1, by rw [hx 2 rfl]; exact a2, by rw [hx 3 rfl]; exact a3, by rw [hx 4 rfl]; exact a4,
    by rw [hx 5 rfl]; exact a5, by rw [hx 7 rfl]; exact a7, by rw [hx 8 rfl]; exact a8, by rw [hx 11 rfl]; exact a11,
    by rw [hx 12 rfl]; exact a12, by rw [hx 14 rfl]; exact a14, fun m hm => ?_, by rw [hx 13 rfl]; exact a13,
    by rw [hx 19 rfl]; exact a19, by rw [hx 0 rfl]; exact a0⟩
  have ne : Nat.beq (cs20 m) 25 = false := ne_beq (20 + m) 25 (fun e => by
    have h2 : 20 + m < 25 := Nat.add_lt_add_left hm 20
    rw [e] at h2
    exact Nat.lt_irrefl 25 h2)
  rw [hx (cs20 m) ne]
  exact az m hm

section
variable (xs xsim : List (List Bool)) (q : List IIns) (o2 o3 o kL kP f Z O0 F T1 eF eT X : Nat)
  (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done : Nat)
  (h : RegStageAt q o2 o3 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done)
  (w : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (T K : Nat)
  (hkL : nthS xs kL = some (encLog w lg T)) (hP : PcOk xs xsim kP ku0 ku1 ku2 kuN w lg ef T)

include h hkL hP in
theorem rstage_acc (x : Nat -> List Bool) (hU : UPre w T 0 x) (hk : x 25 = trs K)
    (hf : forall r, r < K -> (passE xsim (fun _ => []) lg ef r T).2 = true) :
    Exists fun N => Exists fun y => IRuns xs q N o2 x o3 y /\ UPre w T K y :=
  recloop_acc xs q o2 25 o3 (Done + 1) K (fun t x => UPre w T t x)
    (fun t => (passE xsim (fun _ => []) lg ef t T).2 = true)
    (fun t x x' hi hx => upre_k w T t x x' hi hx)
    (fun t x _ hi hG => match reg_acc xs xsim q (o2 + 1) o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr
        A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h.bd w lg ef T hkL hP
        t x hi hG with
      | ⟨N, y, R, u, kh⟩ => ⟨N, y, R, u, kh 25 (Nat.lt_succ_self 24)⟩)
    h.lp K 0 x (Nat.zero_add K) hU hk (fun t _ ht => hf t ht)

include h hkL hP in
theorem rstage_rej (x : Nat -> List Bool) (hU : UPre w T 0 x) (hk : x 25 = trs K)
    (hf : Exists fun r => r < K /\ (passE xsim (fun _ => []) lg ef r T).2 = false) :
    Exists fun N => Exists fun y => IRuns xs q N o2 x bad y := by
  obtain ⟨t0, h0, h1, h2⟩ := first_bad (fun r => (passE xsim (fun _ => []) lg ef r T).2) K hf
  exact recloop_rej xs q o2 25 o3 (Done + 1) bad K (fun t x => UPre w T t x)
    (fun t => (passE xsim (fun _ => []) lg ef t T).2 = true)
    (fun t x x' hi hx => upre_k w T t x x' hi hx)
    (fun t x _ hi hG => match reg_acc xs xsim q (o2 + 1) o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr
        A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h.bd w lg ef T hkL hP
        t x hi hG with
      | ⟨N, y, R, u, kh⟩ => ⟨N, y, R, u, kh 25 (Nat.lt_succ_self 24)⟩)
    (fun t x _ hi hn => reg_rej xs xsim q (o2 + 1) o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr
        A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h.bd w lg ef T hkL hP
        t x hi (by
          cases e : (passE xsim (fun _ => []) lg ef t T).2 with
          | false => rfl
          | true => exact absurd e hn))
    h.lp t0 h0 (fun hh => by rw [h1] at hh; cases hh) K 0 x (Nat.zero_add K) (Nat.zero_le t0) hU hk
    (fun t _ ht => h2 t ht)

end

end Found.Pnp934

#print axioms Found.Pnp934.upre_k
#print axioms Found.Pnp934.rstage_acc
#print axioms Found.Pnp934.rstage_rej
