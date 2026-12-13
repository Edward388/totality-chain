/-
  T330 piece 1034. found/Pnp1034 -- the register stage within a step bound (route (a)-2, route R1,
  the time count (viii): Pnp934 with the bounded register body of Pnp1033; the invariant UPreB adds
  the empty clL registers and the length bound Sx on 6, 17, 18, so every register costs at most
  cR = 3 (Sx + 1) + 7 T + 2 + T (cb + 2) + 2 steps and the stage at most K (cR + 2) + 1).

  UPreB, cR. upreB_k: UPreB does not look at register 25. rstage_accB, rstage_rejB.
    * UPreB, cR; upreB_k, rstage_accB, rstage_rejB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp934
import found.Pnp1033
import found.Pnp915

namespace Found.Pnp1034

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

def UPreB (w T Sx t : Nat) (x : Nat -> List Bool) : Prop :=
  UPre w T t x /\ (forall m, m < 15 -> x (nthN clL m) = []) /\ (x 6).length <= Sx /\ (x 17).length <= Sx /\
    (x 18).length <= Sx

def cR (T cb Sx : Nat) : Nat := (Sx + 1) + (Sx + 1) + (Sx + 1) + (7 * T + 2) + (T * (cb + 2) + 1) + 1

theorem upreB_k (w T Sx t : Nat) (x x' : Nat -> List Bool) (hi : UPreB w T Sx t x)
    (hx : forall i, Nat.beq i 25 = false -> x' i = x i) : UPreB w T Sx t x' :=
  ⟨Found.Pnp934.upre_k w T t x x' hi.1 hx,
    fun m hm => by rw [hx _ (Found.Pnp928.notIn_nth 25 clL m rfl hm)]; exact hi.2.1 m hm,
    by rw [hx 6 rfl]; exact hi.2.2.1, by rw [hx 17 rfl]; exact hi.2.2.2.1, by rw [hx 18 rfl]; exact hi.2.2.2.2⟩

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
theorem rstage_accB (x : Nat -> List Bool) (hU : UPreB w T Sx 0 x) (hk : x 25 = trs K)
    (hf : forall r, r < K -> (passE xsim (fun _ => []) lg ef r T).2 = true) :
    Exists fun N => Exists fun y => N <= K * (cR T cb Sx + 2) + 1 /\ IRuns xs q N o2 x o3 y /\ UPreB w T Sx K y :=
  Found.Pnp912.recloop_cost xs q o2 25 o3 (Done + 1) K (cR T cb Sx) (fun t x => UPreB w T Sx t x)
    (fun t => (passE xsim (fun _ => []) lg ef t T).2 = true)
    (fun t x x' hi hx => upreB_k w T Sx t x x' hi hx)
    (fun t x ht hi hG => match Found.Pnp1033.reg_accB (xs := xs) (xsim := xsim) (q := q) (P0 := o2 + 1) (o := o) (Done := Done) (h := h.bd) (w := w)
        (lg := lg) (ef := ef) (T := T) (hkL := hkL) (hP := hP) (S0 := S0) (J := J) (cb := cb) (hE := hE) (hJ := hJ)
        (t := t) (Sx := Sx) (x := x) (hU := hi.1) (hC := hi.2.1) (h6 := hi.2.2.1) (h17 := hi.2.2.2.1)
        (h18 := hi.2.2.2.2) (hcb := hcbK t ht) (hSx := hSx) (hf := hG) with
      | ⟨N, y, b, R, u, c, l6, l17, l18, kh⟩ => ⟨N, y, b, R, ⟨u, c, l6, l17, l18⟩, kh 25 (Nat.lt_succ_self 24)⟩)
    h.lp K 0 x (Nat.zero_add K) hU hk (fun t _ ht => hf t ht)

include h hkL hP hE hJ hSx hcbK in
theorem rstage_rejB (x : Nat -> List Bool) (hU : UPreB w T Sx 0 x) (hk : x 25 = trs K)
    (hf : Exists fun r => r < K /\ (passE xsim (fun _ => []) lg ef r T).2 = false) :
    Exists fun N => Exists fun y => N <= K * (cR T cb Sx + 2) + 1 /\ IRuns xs q N o2 x bad y := by
  obtain ⟨t0, h0, h1, h2⟩ := first_bad (fun r => (passE xsim (fun _ => []) lg ef r T).2) K hf
  exact Found.Pnp915.recloop_rej_cost xs q o2 25 o3 (Done + 1) bad K (cR T cb Sx) (fun t x => UPreB w T Sx t x)
    (fun t => (passE xsim (fun _ => []) lg ef t T).2 = true)
    (fun t x x' hi hx => upreB_k w T Sx t x x' hi hx)
    (fun t x ht hi hG => match Found.Pnp1033.reg_accB (xs := xs) (xsim := xsim) (q := q) (P0 := o2 + 1) (o := o) (Done := Done) (h := h.bd) (w := w)
        (lg := lg) (ef := ef) (T := T) (hkL := hkL) (hP := hP) (S0 := S0) (J := J) (cb := cb) (hE := hE) (hJ := hJ)
        (t := t) (Sx := Sx) (x := x) (hU := hi.1) (hC := hi.2.1) (h6 := hi.2.2.1) (h17 := hi.2.2.2.1)
        (h18 := hi.2.2.2.2) (hcb := hcbK t ht) (hSx := hSx) (hf := hG) with
      | ⟨N, y, b, R, u, c, l6, l17, l18, kh⟩ => ⟨N, y, b, R, ⟨u, c, l6, l17, l18⟩, kh 25 (Nat.lt_succ_self 24)⟩)
    (fun t x ht hi hn => match Found.Pnp1033.reg_rejB (xs := xs) (xsim := xsim) (q := q) (P0 := o2 + 1) (o := o) (Done := Done) (h := h.bd) (w := w)
        (lg := lg) (ef := ef) (T := T) (hkL := hkL) (hP := hP) (S0 := S0) (J := J) (cb := cb) (hE := hE) (hJ := hJ)
        (t := t) (Sx := Sx) (x := x) (hU := hi.1) (hC := hi.2.1) (h6 := hi.2.2.1) (h17 := hi.2.2.2.1)
        (h18 := hi.2.2.2.2) (hcb := hcbK t ht) (hf := (by
          cases e : (passE xsim (fun _ => []) lg ef t T).2 with
          | false => rfl
          | true => exact absurd e hn)) with
      | ⟨N, y, b, R⟩ => ⟨N, y, Nat.le_trans b (Nat.le_succ _), R⟩)
    h.lp t0 h0 (fun hh => by rw [h1] at hh; cases hh) K 0 x (Nat.zero_add K) (Nat.zero_le t0) hU hk
    (fun t _ ht => h2 t ht)

end

end Found.Pnp1034

#print axioms Found.Pnp1034.upreB_k
#print axioms Found.Pnp1034.rstage_accB
#print axioms Found.Pnp1034.rstage_rejB
