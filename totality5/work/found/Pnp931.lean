/-
  T330 piece 931. found/Pnp931 -- the register pass of the universal verifier (route (a)-2, route
  R1: the record loop of Pnp904 with the record body of Pnp930; the pass reaches Done exactly when
  the flag of passE is true, and Bad otherwise, with the simulated strings xsim separate from the
  strings xs of the universal machine).

  UInv w d0 t x: the log position on record t, the log registers 1, 2, 4, 5, the work registers 3,
  7, 8, 11, 12, 14 and the fields empty, R = 13 holding d0 ones. Every record t < T has its
  instruction in the program string (PcOk). With the counter 18 holding T ones and stack 17 = x0 d0,
  and a frame property Fm of the registers outside 1..18 and the fields, the loop from o reaches
  Done with UInv T, stack repE x0 ef d0 T and Fm when the flag of
  passE xsim x0 lg ef d0 T is true (upass_acc), and reaches bad when it is false (upass_rej).
    * UInv, PcOk; uinv_k, hg_of, upass_acc, upass_rej.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp930
import found.Pnp906

namespace Found.Pnp931

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp825 (Eff effOf repE)
open Found.Pnp828 (stepE passE passE_flag)
open Found.Pnp849 (Fresh nthN)
open Found.Pnp879 (Avoid)
open Found.Pnp904 (RecLoop recloop_acc recloop_rej)
open Found.Pnp906 (allB allB_true allB_false first_bad)
open Found.Pnp925 (RdAgree)
open Found.Pnp927 (cs20 ne_beq f20)
open Found.Pnp930 (clL BodyAt body_ok body_bad)

def UInv (w d0 t : Nat) (x : Nat -> List Bool) : Prop :=
  binV (x 6) = t * (w + 2) /\ x 1 = [] /\ x 2 = trs w /\ x 3 = [] /\ x 4 = [] /\ x 5 = [] /\ x 7 = [] /\
    x 8 = [] /\ x 11 = [] /\ x 12 = [] /\ x 14 = [] /\ (forall m, m < 5 -> x (cs20 m) = []) /\ x 13 = trs d0

/-- Every record below T has its instruction in the program string. -/
def PcOk (xs xsim : List (List Bool)) (kP ku0 ku1 ku2 kuN w : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (T : Nat) : Prop :=
  forall t, t < T -> (lg t).pc < w /\ Exists fun p1 : List IIns => Exists fun ins : IIns => Exists fun p2 : List IIns =>
    Exists fun sP : List Bool => nthS xs kP = some (encP (p1 ++ ins :: p2) sP) /\ (lg t).pc = p1.length /\
      ef t = effOf (some ins) /\ RdAgree xs xsim ku0 ku1 ku2 kuN ins

theorem uinv_k (w d0 t : Nat) (x x' : Nat -> List Bool) (hi : UInv w d0 t x)
    (hx : forall i, Nat.beq i 18 = false -> x' i = x i) : UInv w d0 t x' := by
  obtain ⟨a6, a1, a2, a3, a4, a5, a7, a8, a11, a12, a14, az, a13⟩ := hi
  refine ⟨by rw [hx 6 rfl]; exact a6, by rw [hx 1 rfl]; exact a1, by rw [hx 2 rfl]; exact a2,
    by rw [hx 3 rfl]; exact a3, by rw [hx 4 rfl]; exact a4, by rw [hx 5 rfl]; exact a5, by rw [hx 7 rfl]; exact a7,
    by rw [hx 8 rfl]; exact a8, by rw [hx 11 rfl]; exact a11, by rw [hx 12 rfl]; exact a12,
    by rw [hx 14 rfl]; exact a14, fun m hm => ?_, by rw [hx 13 rfl]; exact a13⟩
  have ne : Nat.beq (cs20 m) 18 = false := ne_beq (20 + m) 18 (fun e => by
    have h2 : 18 < 20 + m := Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right 20 m)
    rw [e] at h2
    exact Nat.lt_irrefl 18 h2)
  rw [hx (cs20 m) ne]
  exact az m hm

section
variable (xs xsim : List (List Bool)) (q : List IIns) (o Done kL kP f Z O0 F T1 eF eT X : Nat)
  (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N : Nat)
  (hB : BodyAt q (o + 1) kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N)
  (hL : RecLoop q o 18 Done (ok + 15))
  (w : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (T d0 : Nat) (x0 : Nat -> List Bool)
  (hkL : nthS xs kL = some (encLog w lg T)) (hP : PcOk xs xsim kP ku0 ku1 ku2 kuN w lg ef T)
  (Fm : (Nat -> List Bool) -> Prop)
  (hFm : forall x x', Fm x -> (forall r, Avoid r [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] ->
    Fresh cs20 r 5 -> x' r = x r) -> Fm x')

include hB hkL hP hFm in
/-- The body as the good step of the record loop. -/
theorem hg_of (t : Nat) (x : Nat -> List Bool) (ht : t < T) (hi : UInv w d0 t x /\ x 17 = repE x0 ef d0 t /\ Fm x)
    (hG : stepE xsim lg ef d0 t (repE x0 ef d0 t) = true) :
    Exists fun N => Exists fun y => IRuns xs q N (o + 1) x (ok + 15) y /\
      (UInv w d0 (t + 1) y /\ y 17 = repE x0 ef d0 (t + 1) /\ Fm y) /\ y 18 = x 18 := by
  obtain ⟨hpc, p1, ins, p2, sP, hk, hp1, he, ha⟩ := hP t ht
  obtain ⟨m, hw⟩ := Found.Pnp765.le_ex _ _ (Nat.le_of_lt hpc)
  obtain ⟨a6, a1, a2, a3, a4, a5, a7, a8, a11, a12, a14, az, a13⟩ := hi.1
  obtain ⟨N, y, R, y6, y17, y13, y1, y2, y4, y5, cz, yk⟩ := body_ok xs q (o + 1) kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp
    Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w m lg T t hkL ht hw
    hpc p1 p2 ins sP hk hp1 d0 (x 17) x a6 a1 a2 a7 a4 a5 a3 a8 a11 a12 az a13 a14 rfl xsim ef he ha
    (by rw [hi.2.1]; exact hG)
  have c : forall j, j < 15 -> y (nthN clL j) = [] := cz
  refine ⟨N, y, R, ⟨⟨y6, y1, y2, c 0 (Nat.succ_pos 14), y4, y5, c 1 (Nat.le_of_ble_eq_true rfl),
    c 2 (Nat.le_of_ble_eq_true rfl), c 5 (Nat.le_of_ble_eq_true rfl), c 6 (Nat.le_of_ble_eq_true rfl),
    c 7 (Nat.le_of_ble_eq_true rfl), fun j hj => ?_, y13⟩, ?_, ?_⟩, ?_⟩
  · have e : cs20 j = nthN clL (j + 10) := by
      cases j with
      | zero => rfl
      | succ j => cases j with
        | zero => rfl
        | succ j => cases j with
          | zero => rfl
          | succ j => cases j with
            | zero => rfl
            | succ j => cases j with
              | zero => rfl
              | succ j => exact absurd hj (Nat.not_succ_le_zero _ ∘ Nat.le_of_succ_le_succ ∘ Nat.le_of_succ_le_succ ∘
                  Nat.le_of_succ_le_succ ∘ Nat.le_of_succ_le_succ ∘ Nat.le_of_succ_le_succ)
    rw [e]
    exact c (j + 10) (Nat.add_lt_add_right hj 10)
  · rw [y17, hi.2.1]; rfl
  · exact hFm x y hi.2.2 (fun r a fr => by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, _, _⟩ := a
      exact yk r ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, True.intro⟩ fr)
  · exact yk 18 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩
      (f20 18 rfl 5)

include hB hL hkL hP hFm in
theorem upass_acc (x : Nat -> List Bool) (hi : UInv w d0 0 x) (hS : x 17 = x0 d0) (hF : Fm x) (hk : x 18 = trs T)
    (hf : (passE xsim x0 lg ef d0 T).2 = true) :
    Exists fun N => Exists fun y => IRuns xs q N o x Done y /\ UInv w d0 T y /\ y 17 = repE x0 ef d0 T /\ Fm y :=
  match recloop_acc xs q o 18 Done (ok + 15) T (fun t x => UInv w d0 t x /\ x 17 = repE x0 ef d0 t /\ Fm x)
      (fun t => stepE xsim lg ef d0 t (repE x0 ef d0 t) = true)
      (fun t x x' hi hx => ⟨uinv_k w d0 t x x' hi.1 hx, (hx 17 rfl).trans hi.2.1, hFm x x' hi.2.2 (fun r a _ => hx r a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩)
      (fun t x ht hi hG => hg_of xs xsim q o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr'
        PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w lg ef T d0 x0 hkL hP Fm hFm t x ht hi hG)
      hL T 0 x (Nat.zero_add T) ⟨hi, hS, hF⟩ hk
      (fun t _ ht => (passE_flag xsim x0 lg ef d0 T).1 hf t ht) with
  | ⟨N, y, R, hi⟩ => ⟨N, y, R, hi.1, hi.2.1, hi.2.2⟩

include hB hL hkL hP hFm in
theorem upass_rej (x : Nat -> List Bool) (hi : UInv w d0 0 x) (hS : x 17 = x0 d0) (hF : Fm x) (hk : x 18 = trs T)
    (hf : (passE xsim x0 lg ef d0 T).2 = false) :
    Exists fun N => Exists fun y => IRuns xs q N o x bad y := by
  have ex : Exists fun t => t < T /\ stepE xsim lg ef d0 t (repE x0 ef d0 t) = false := by
    cases e : allB (fun t => stepE xsim lg ef d0 t (repE x0 ef d0 t)) T with
    | false => exact allB_false _ T e
    | true =>
      have := (passE_flag xsim x0 lg ef d0 T).2 (allB_true _ T e)
      rw [hf] at this; cases this
  obtain ⟨t0, h0, h1, h2⟩ := first_bad _ T ex
  exact recloop_rej xs q o 18 Done (ok + 15) bad T (fun t x => UInv w d0 t x /\ x 17 = repE x0 ef d0 t /\ Fm x)
    (fun t => stepE xsim lg ef d0 t (repE x0 ef d0 t) = true)
    (fun t x x' hi hx => ⟨uinv_k w d0 t x x' hi.1 hx, (hx 17 rfl).trans hi.2.1, hFm x x' hi.2.2 (fun r a _ => hx r a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩)
    (fun t x ht hi hG => hg_of xs xsim q o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr'
      PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w lg ef T d0 x0 hkL hP Fm hFm t x ht hi hG)
    (fun t x ht hi hn => by
      obtain ⟨hpc, p1, ins, p2, sP, hk', hp1, he, ha⟩ := hP t ht
      obtain ⟨m, hw⟩ := Found.Pnp765.le_ex _ _ (Nat.le_of_lt hpc)
      obtain ⟨a6, a1, a2, a3, a4, a5, a7, a8, a11, a12, a14, az, a13⟩ := hi.1
      have hc : stepE xsim lg ef d0 t (x 17) = false := by
        rw [hi.2.1]
        cases e : stepE xsim lg ef d0 t (repE x0 ef d0 t) with
        | false => rfl
        | true => exact absurd e hn
      exact body_bad xs q (o + 1) kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
        yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w m lg T t hkL ht hw hpc p1 p2 ins sP hk' hp1 d0 (x 17) x
        a6 a1 a2 a7 a4 a5 a3 a8 a11 a12 az a13 a14 rfl xsim ef he ha hc)
    hL t0 h0 (fun hh => by rw [h1] at hh; cases hh) T 0 x (Nat.zero_add T) (Nat.zero_le t0) ⟨hi, hS, hF⟩ hk
    (fun t _ ht => h2 t ht)

end

end Found.Pnp931

#print axioms Found.Pnp931.uinv_k
#print axioms Found.Pnp931.hg_of
#print axioms Found.Pnp931.upass_acc
#print axioms Found.Pnp931.upass_rej
