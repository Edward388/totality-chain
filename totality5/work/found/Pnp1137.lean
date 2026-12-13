/-
  T330 piece 1137. found/Pnp1137 -- the register stage with the linear pass bound (route (a)-2,
  PNP_MAP note 91 (iv): Pnp1092 with the per-register bound of Pnp1136; the record bound cb only
  has to cover cCoreP + 15 (S0 + w + 1 + cRest + 1), with no counter length J, and the stage bound
  K (cR T cb Sx + 2) + 1 is unchanged).

  rstage_accP, rstage_rejP.
    * rstage_accP, rstage_rejP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1092
import found.Pnp1136

namespace Found.Pnp1137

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
open Found.Pnp1132 (cRest cCoreP)
open Found.Pnp1092 (UPreL upreL_k)
open Found.Pnp1034 (cR)
open Found.Pnp934 (RegStageAt)

section
variable (xs xsim : List (List Bool)) (q : List IIns) (o2 o3 o kL kP f Z O0 F T1 eF eT X : Nat)
  (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done : Nat)
  (h : RegStageAt q o2 o3 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done)
  (w : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (T K : Nat)
  (hkL : nthS xs kL = some (encLog w lg T)) (hP : PcOk xs xsim kP ku0 ku1 ku2 kuN w lg ef T)
  (S0 cb Sx : Nat)
  (hE : forall p1 ins p2 sP, nthS xs kP = some (encP (p1 ++ ins :: p2) sP) -> Found.Pnp1025.eF ins <= S0)
  (hSx : T * (cb + 2) + 1 + T <= Sx)
  (hcbK : forall t, t < K -> forall t' p1 ins p2 sP m, t' < T -> nthS xs kP = some (encP (p1 ++ ins :: p2) sP) ->
      (lg t').pc = p1.length -> w = (lg t').pc + m ->
      cCoreP S0 m (lg t').pc p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1) <= cb)

include h hkL hP hE hSx hcbK in
theorem rstage_accP (x : Nat -> List Bool) (hU : UPreL S0 w T Sx 0 x) (hk : x 25 = trs K)
    (hf : forall r, r < K -> (passE xsim (fun _ => []) lg ef r T).2 = true) :
    Exists fun N => Exists fun y => N <= K * (cR T cb Sx + 2) + 1 /\ IRuns xs q N o2 x o3 y /\ UPreL S0 w T Sx K y :=
  Found.Pnp912.recloop_cost xs q o2 25 o3 (Done + 1) K (cR T cb Sx) (fun t x => UPreL S0 w T Sx t x)
    (fun t => (passE xsim (fun _ => []) lg ef t T).2 = true)
    (fun t x x' hi hx => upreL_k S0 w T Sx t x x' hi hx)
    (fun t x ht hi hG => match Found.Pnp1136.reg_accP (xs := xs) (xsim := xsim) (q := q) (P0 := o2 + 1) (o := o) (Done := Done) (h := h.bd) (w := w)
        (lg := lg) (ef := ef) (T := T) (hkL := hkL) (hP := hP) (S0 := S0) (cb := cb) (hE := hE)
        (t := t) (Sx := Sx) (x := x) (hU := hi.1) (hC := hi.2.1) (h6 := hi.2.2.1) (h17 := hi.2.2.2.1)
        (h18 := hi.2.2.2.2) (hcb := hcbK t ht) (hSx := hSx) (hf := hG) with
      | ⟨N, y, b, R, u, c, l6, l17, l18, kh⟩ => ⟨N, y, b, R, ⟨u, c, l6, l17, l18⟩, kh 25 (Nat.lt_succ_self 24)⟩)
    h.lp K 0 x (Nat.zero_add K) hU hk (fun t _ ht => hf t ht)

include h hkL hP hE hSx hcbK in
theorem rstage_rejP (x : Nat -> List Bool) (hU : UPreL S0 w T Sx 0 x) (hk : x 25 = trs K)
    (hf : Exists fun r => r < K /\ (passE xsim (fun _ => []) lg ef r T).2 = false) :
    Exists fun N => Exists fun y => N <= K * (cR T cb Sx + 2) + 1 /\ IRuns xs q N o2 x bad y := by
  obtain ⟨t0, h0, h1, h2⟩ := first_bad (fun r => (passE xsim (fun _ => []) lg ef r T).2) K hf
  exact Found.Pnp915.recloop_rej_cost xs q o2 25 o3 (Done + 1) bad K (cR T cb Sx) (fun t x => UPreL S0 w T Sx t x)
    (fun t => (passE xsim (fun _ => []) lg ef t T).2 = true)
    (fun t x x' hi hx => upreL_k S0 w T Sx t x x' hi hx)
    (fun t x ht hi hG => match Found.Pnp1136.reg_accP (xs := xs) (xsim := xsim) (q := q) (P0 := o2 + 1) (o := o) (Done := Done) (h := h.bd) (w := w)
        (lg := lg) (ef := ef) (T := T) (hkL := hkL) (hP := hP) (S0 := S0) (cb := cb) (hE := hE)
        (t := t) (Sx := Sx) (x := x) (hU := hi.1) (hC := hi.2.1) (h6 := hi.2.2.1) (h17 := hi.2.2.2.1)
        (h18 := hi.2.2.2.2) (hcb := hcbK t ht) (hSx := hSx) (hf := hG) with
      | ⟨N, y, b, R, u, c, l6, l17, l18, kh⟩ => ⟨N, y, b, R, ⟨u, c, l6, l17, l18⟩, kh 25 (Nat.lt_succ_self 24)⟩)
    (fun t x ht hi hn => match Found.Pnp1136.reg_rejP (xs := xs) (xsim := xsim) (q := q) (P0 := o2 + 1) (o := o) (Done := Done) (h := h.bd) (w := w)
        (lg := lg) (ef := ef) (T := T) (hkL := hkL) (hP := hP) (S0 := S0) (cb := cb) (hE := hE)
        (t := t) (Sx := Sx) (x := x) (hU := hi.1) (hC := hi.2.1) (h6 := hi.2.2.1) (h17 := hi.2.2.2.1)
        (h18 := hi.2.2.2.2) (hcb := hcbK t ht) (hf := (by
          cases e : (passE xsim (fun _ => []) lg ef t T).2 with
          | false => rfl
          | true => exact absurd e hn)) with
      | ⟨N, y, b, R⟩ => ⟨N, y, Nat.le_trans b (Nat.le_succ _), R⟩)
    h.lp t0 h0 (fun hh => by rw [h1] at hh; cases hh) K 0 x (Nat.zero_add K) (Nat.zero_le t0) hU hk
    (fun t _ ht => h2 t ht)

end

end Found.Pnp1137

#print axioms Found.Pnp1137.rstage_accP
#print axioms Found.Pnp1137.rstage_rejP
