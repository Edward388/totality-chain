/-
  T330 piece 1031. found/Pnp1031 -- the register pass within a step bound (route (a)-2, route R1,
  the time count (viii): with the work registers clL empty at every record (UInvB), each record
  body takes at most cb steps when cb bounds cCore + 15 (S0 + cCore + 1) at J ones (Pnp1028,
  Pnp1030), so the pass of Pnp931 reaches Done or bad within T (cb + 2) + 1 steps (Pnp912, Pnp915)).

  UInvB: UInv with clL empty. cCore_mono, tot_mono, ones6: the bounds. uinvB_k, hg_ofB, hb_ofB,
  upass_accB, upass_rejB.
    * UInvB; clL_18, uinvB_k, cCore_mono, tot_mono, ones6, hg_ofB, hb_ofB, inv_k, upass_accB, upass_rejB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp931
import found.Pnp1028
import found.Pnp1030
import found.Pnp1012

namespace Found.Pnp1031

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

open Found.Pnp819 (ones)
open Found.Pnp931 (UInv PcOk uinv_k)
open Found.Pnp1028 (cCore)

def UInvB (w d0 t : Nat) (x : Nat -> List Bool) : Prop := UInv w d0 t x /\ forall m, m < 15 -> x (nthN clL m) = []

theorem clL_18 (m : Nat) (hm : m < 15) : Nat.beq (nthN clL m) 18 = false :=
  Found.Pnp928.notIn_nth 18 clL m rfl hm |> fun h => Found.Pnp831.beq_symm _ _ (Found.Pnp831.beq_symm _ _ h)

theorem uinvB_k (w d0 t : Nat) (x x' : Nat -> List Bool) (hi : UInvB w d0 t x)
    (hx : forall i, Nat.beq i 18 = false -> x' i = x i) : UInvB w d0 t x' :=
  ⟨uinv_k w d0 t x x' hi.1 hx, fun m hm => by rw [hx _ (clL_18 m hm)]; exact hi.2 m hm⟩

theorem cCore_mono (S0 m pc o o' : Nat) (p1 : List IIns) (ins : IIns) (d0 : Nat) (h : o <= o') :
    cCore S0 m pc o p1 ins d0 <= cCore S0 m pc o' p1 ins d0 :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 6 h) _) _

theorem tot_mono (S0 a b : Nat) (h : a <= b) : a + 15 * (S0 + a + 1) <= b + 15 * (S0 + b + 1) :=
  Nat.add_le_add h (Nat.mul_le_mul_left 15 (Nat.add_le_add_right (Nat.add_le_add_left h S0) 1))

section
variable (xs xsim : List (List Bool)) (q : List IIns) (o Done kL kP f Z O0 F T1 eF eT X : Nat)
  (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N : Nat)
  (hB : BodyAt q (o + 1) kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N)
  (hL : RecLoop q o 18 Done (ok + 15))
  (w : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (T d0 : Nat) (x0 : Nat -> List Bool)
  (hkL : nthS xs kL = some (encLog w lg T)) (hP : PcOk xs xsim kP ku0 ku1 ku2 kuN w lg ef T)
  (Fm : (Nat -> List Bool) -> Prop) (S0 J cb : Nat)
  (hE : forall p1 ins p2 sP, nthS xs kP = some (encP (p1 ++ ins :: p2) sP) -> Found.Pnp1025.eF ins <= S0)
  (hJ : T * (w + 2) < Found.Pnp9.pow2 J)
  (hcb : forall t p1 ins p2 sP m, t < T -> nthS xs kP = some (encP (p1 ++ ins :: p2) sP) -> (lg t).pc = p1.length ->
    w = (lg t).pc + m -> cCore S0 m (lg t).pc J p1 ins d0 + 15 * (S0 + cCore S0 m (lg t).pc J p1 ins d0 + 1) <= cb)
  (hFm : forall x x', Fm x -> (forall r, Avoid r [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] ->
    Fresh cs20 r 5 -> x' r = x r) -> Fm x')

include hJ in
theorem ones6 {t : Nat} {x : Nat -> List Bool} (a6 : binV (x 6) = t * (w + 2)) (ht : t < T) : ones (x 6) <= J :=
  Found.Pnp1030.ones_le (x 6) J (by
    rw [a6]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (w + 2) (Nat.le_of_lt ht)) hJ)

include hB hkL hP hFm hE hJ hcb in
/-- The body as the good step of the record loop. -/
theorem hg_ofB (t : Nat) (x : Nat -> List Bool) (ht : t < T) (hi : UInvB w d0 t x /\ x 17 = repE x0 ef d0 t /\ Fm x)
    (hG : stepE xsim lg ef d0 t (repE x0 ef d0 t) = true) :
    Exists fun N => Exists fun y => N <= cb /\ IRuns xs q N (o + 1) x (ok + 15) y /\
      (UInvB w d0 (t + 1) y /\ y 17 = repE x0 ef d0 (t + 1) /\ Fm y) /\ y 18 = x 18 := by
  obtain ⟨hpc, p1, ins, p2, sP, hk, hp1, he, ha⟩ := hP t ht
  obtain ⟨m, hw⟩ := Found.Pnp765.le_ex _ _ (Nat.le_of_lt hpc)
  obtain ⟨a6, a1, a2, a3, a4, a5, a7, a8, a11, a12, a14, az, a13⟩ := hi.1.1
  obtain ⟨N, y, bN, R, y6, y17, y13, y1, y2, y4, y5, cz, yk⟩ := Found.Pnp1028.body_okB xs q (o + 1) kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp
    Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w m lg T t hkL ht hw
    hpc p1 p2 ins sP hk hp1 d0 (x 17) x a6 a1 a2 a7 a4 a5 a3 a8 a11 a12 az a13 a14 rfl xsim ef he ha
    (by rw [hi.2.1]; exact hG) S0 (hE p1 ins p2 sP hk) (fun j hj => by rw [hi.1.2 j hj]; exact Nat.zero_le _)
  have c : forall j, j < 15 -> y (nthN clL j) = [] := cz
  refine ⟨N, y, Nat.le_trans bN (Nat.le_trans (tot_mono S0 _ _ (cCore_mono S0 m _ _ J p1 ins d0 (ones6 w T J hJ a6 ht))) (hcb t p1 ins p2 sP m ht hk hp1 hw)), R, ⟨⟨⟨y6, y1, y2, c 0 (Nat.succ_pos 14), y4, y5, c 1 (Nat.le_of_ble_eq_true rfl),
    c 2 (Nat.le_of_ble_eq_true rfl), c 5 (Nat.le_of_ble_eq_true rfl), c 6 (Nat.le_of_ble_eq_true rfl),
    c 7 (Nat.le_of_ble_eq_true rfl), fun j hj => ?_, y13⟩, cz⟩, ?_, ?_⟩, ?_⟩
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

include hB hkL hP hE hJ hcb in
theorem hb_ofB (t : Nat) (x : Nat -> List Bool) (ht : t < T) (hi : UInvB w d0 t x /\ x 17 = repE x0 ef d0 t /\ Fm x)
    (hn : stepE xsim lg ef d0 t (repE x0 ef d0 t) = true -> False) :
    Exists fun N => Exists fun y => N <= cb /\ IRuns xs q N (o + 1) x bad y := by
  obtain ⟨hpc, p1, ins, p2, sP, hk', hp1, he, ha⟩ := hP t ht
  obtain ⟨m, hw⟩ := Found.Pnp765.le_ex _ _ (Nat.le_of_lt hpc)
  obtain ⟨a6, a1, a2, a3, a4, a5, a7, a8, a11, a12, a14, az, a13⟩ := hi.1.1
  have hc : stepE xsim lg ef d0 t (x 17) = false := by
    rw [hi.2.1]
    cases e : stepE xsim lg ef d0 t (repE x0 ef d0 t) with
    | false => rfl
    | true => exact absurd e hn
  have z0 : forall j, j < 15 -> (x (nthN clL j)).length <= S0 := fun j hj => by rw [hi.1.2 j hj]; exact Nat.zero_le _
  obtain ⟨N, y, bN, R⟩ := Found.Pnp1028.body_badB xs q (o + 1) kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B'
    Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w m lg T t hkL ht hw hpc p1 p2 ins sP
    hk' hp1 d0 (x 17) x a6 a1 a2 a7 a4 a5 a3 a8 a11 a12 az a13 a14 rfl xsim ef he ha hc S0 (hE p1 ins p2 sP hk')
    (z0 3 (Nat.le_of_ble_eq_true rfl)) (z0 8 (Nat.le_of_ble_eq_true rfl)) (z0 9 (Nat.le_of_ble_eq_true rfl))
  refine ⟨N, y, Nat.le_trans bN (Nat.le_trans (cCore_mono S0 m _ _ J p1 ins d0 (ones6 w T J hJ a6 ht))
    (Nat.le_trans (Nat.le_add_right _ _) (hcb t p1 ins p2 sP m ht hk' hp1 hw))), R⟩

theorem inv_k (t : Nat) (x x' : Nat -> List Bool) (hi : UInvB w d0 t x /\ x 17 = repE x0 ef d0 t /\ Fm x)
    (hFm' : forall x x', Fm x -> (forall r, Avoid r [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] ->
      Fresh cs20 r 5 -> x' r = x r) -> Fm x')
    (hx : forall i, Nat.beq i 18 = false -> x' i = x i) : UInvB w d0 t x' /\ x' 17 = repE x0 ef d0 t /\ Fm x' :=
  ⟨uinvB_k w d0 t x x' hi.1 hx, (hx 17 rfl).trans hi.2.1,
    hFm' x x' hi.2.2 (fun r a _ => hx r a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩

include hB hL hkL hP hFm hE hJ hcb in
theorem upass_accB (x : Nat -> List Bool) (hi : UInvB w d0 0 x) (hS : x 17 = x0 d0) (hF : Fm x) (hk : x 18 = trs T)
    (hf : (passE xsim x0 lg ef d0 T).2 = true) :
    Exists fun N => Exists fun y => N <= T * (cb + 2) + 1 /\ IRuns xs q N o x Done y /\ UInvB w d0 T y /\
      y 17 = repE x0 ef d0 T /\ Fm y := by
  obtain ⟨N, y, b, R, i⟩ := Found.Pnp912.recloop_cost xs q o 18 Done (ok + 15) T cb
    (fun t x => UInvB w d0 t x /\ x 17 = repE x0 ef d0 t /\ Fm x)
    (fun t => stepE xsim lg ef d0 t (repE x0 ef d0 t) = true)
    (fun t x x' hi hx => inv_k w ef d0 x0 Fm t x x' hi hFm hx)
    (fun t x ht hi hG => hg_ofB xs xsim q o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w lg ef T d0 x0 hkL hP Fm S0 J cb hE hJ hcb hFm t x ht hi hG)
    hL T 0 x (Nat.zero_add T) ⟨hi, hS, hF⟩ hk (fun t _ ht => (passE_flag xsim x0 lg ef d0 T).1 hf t ht)
  exact ⟨N, y, b, R, i.1, i.2.1, i.2.2⟩

include hB hL hkL hP hFm hE hJ hcb in
theorem upass_rejB (x : Nat -> List Bool) (hi : UInvB w d0 0 x) (hS : x 17 = x0 d0) (hF : Fm x) (hk : x 18 = trs T)
    (hf : (passE xsim x0 lg ef d0 T).2 = false) :
    Exists fun N => Exists fun y => N <= T * (cb + 2) + 1 /\ IRuns xs q N o x bad y := by
  have ex : Exists fun t => t < T /\ stepE xsim lg ef d0 t (repE x0 ef d0 t) = false := by
    cases e : allB (fun t => stepE xsim lg ef d0 t (repE x0 ef d0 t)) T with
    | false => exact allB_false _ T e
    | true =>
      have := (passE_flag xsim x0 lg ef d0 T).2 (allB_true _ T e)
      rw [hf] at this; cases this
  obtain ⟨t0, h0, h1, h2⟩ := first_bad _ T ex
  exact Found.Pnp915.recloop_rej_cost xs q o 18 Done (ok + 15) bad T cb
    (fun t x => UInvB w d0 t x /\ x 17 = repE x0 ef d0 t /\ Fm x)
    (fun t => stepE xsim lg ef d0 t (repE x0 ef d0 t) = true)
    (fun t x x' hi hx => inv_k w ef d0 x0 Fm t x x' hi hFm hx)
    (fun t x ht hi hG => hg_ofB xs xsim q o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w lg ef T d0 x0 hkL hP Fm S0 J cb hE hJ hcb hFm t x ht hi hG)
    (fun t x ht hi hn => hb_ofB xs xsim q o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT
      ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w lg ef T d0 x0 hkL hP Fm S0 J cb hE hJ hcb t x ht hi hn)
    hL t0 h0 (fun hh => by rw [h1] at hh; cases hh) T 0 x (Nat.zero_add T) (Nat.zero_le t0) ⟨hi, hS, hF⟩ hk
    (fun t _ ht => h2 t ht)

end

end Found.Pnp1031

#print axioms Found.Pnp1031.clL_18
#print axioms Found.Pnp1031.uinvB_k
#print axioms Found.Pnp1031.cCore_mono
#print axioms Found.Pnp1031.tot_mono
#print axioms Found.Pnp1031.ones6
#print axioms Found.Pnp1031.hg_ofB
#print axioms Found.Pnp1031.hb_ofB
#print axioms Found.Pnp1031.inv_k
#print axioms Found.Pnp1031.upass_accB
#print axioms Found.Pnp1031.upass_rejB
