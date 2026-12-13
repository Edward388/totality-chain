/-
  T330 piece 1134. found/Pnp1134 -- the register pass with a step bound linear in the number of
  records (route (a)-2, PNP_MAP note 91 (iv): Pnp1090 with the potential record loop of Pnp1130 and
  the records of Pnp1133; the potential is six times the ones of the log position register 6, which
  is zero at the start (binary value 0), so the pass costs T (cb + 2) + 1 where cb bounds
  cCoreP + 15 (S0 + w + 1 + cRest + 1) -- no term in the counter length J any more).

  ones_zero: a binary zero has no ones. hg_ofP, hb_ofP, upass_accP, upass_rejP.
    * ones_zero, hg_ofP, hb_ofP, upass_accP, upass_rejP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1090
import found.Pnp1133
import found.Pnp1130

namespace Found.Pnp1134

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

open Found.Pnp1031 (clL_18 cCore_mono tot_mono)

open Found.Pnp1090 (UInvL uinvL_k inv_kL)
open Found.Pnp1132 (cRest cCoreP)

theorem ones_zero : forall l : List Bool, binV l = 0 -> ones l = 0
  | [], _ => rfl
  | false :: t, h => by
    have h' : 2 * binV t = 0 := h
    have ht : binV t = 0 := by
      cases e : binV t with
      | zero => rfl
      | succ k => rw [e] at h'; exact Nat.noConfusion h'
    exact ones_zero t ht
  | true :: t, h => by
    have h' : 2 * binV t + 1 = 0 := h
    exact Nat.noConfusion h'

section
variable (xs xsim : List (List Bool)) (q : List IIns) (o Done kL kP f Z O0 F T1 eF eT X : Nat)
  (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N : Nat)
  (hB : BodyAt q (o + 1) kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N)
  (hL : RecLoop q o 18 Done (ok + 15))
  (w : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (T d0 : Nat) (x0 : Nat -> List Bool)
  (hkL : nthS xs kL = some (encLog w lg T)) (hP : PcOk xs xsim kP ku0 ku1 ku2 kuN w lg ef T)
  (Fm : (Nat -> List Bool) -> Prop) (S0 cb : Nat)
  (hE : forall p1 ins p2 sP, nthS xs kP = some (encP (p1 ++ ins :: p2) sP) -> Found.Pnp1025.eF ins <= S0)
  (hcb : forall t p1 ins p2 sP m, t < T -> nthS xs kP = some (encP (p1 ++ ins :: p2) sP) -> (lg t).pc = p1.length ->
    w = (lg t).pc + m -> cCoreP S0 m (lg t).pc p1 ins d0 + 15 * (S0 + w + 1 + cRest S0 p1 ins d0 + 1) <= cb)
  (hFm : forall x x', Fm x -> (forall r, Avoid r [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] ->
    Fresh cs20 r 5 -> x' r = x r) -> Fm x')

include hB hkL hP hFm hE hcb in
/-- The body as the good step of the record loop. -/
theorem hg_ofP (t : Nat) (x : Nat -> List Bool) (ht : t < T) (hi : UInvL S0 w d0 t x /\ x 17 = repE x0 ef d0 t /\ Fm x)
    (hG : stepE xsim lg ef d0 t (repE x0 ef d0 t) = true) :
    Exists fun N => Exists fun y => N + 6 * ones (y 6) <= cb + 6 * ones (x 6) /\ IRuns xs q N (o + 1) x (ok + 15) y /\
      (UInvL S0 w d0 (t + 1) y /\ y 17 = repE x0 ef d0 (t + 1) /\ Fm y) /\ y 18 = x 18 := by
  obtain ⟨hpc, p1, ins, p2, sP, hk, hp1, he, ha⟩ := hP t ht
  obtain ⟨m, hw⟩ := Found.Pnp765.le_ex _ _ (Nat.le_of_lt hpc)
  obtain ⟨a6, a1, a2, a3, a4, a5, a7, a8, a11, a12, a14, az, a13⟩ := hi.1.1
  obtain ⟨N, y, bN, R, y6, y17, y13, y1, y2, y4, y5, cz, yk⟩ := Found.Pnp1133.body_okP xs q (o + 1) kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp
    Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w m lg T t hkL ht hw
    hpc p1 p2 ins sP hk hp1 d0 (x 17) x a6 a1 a2 a7 a4 a5 a3 a8 a11 a12 az a13 a14 rfl xsim ef he ha
    (by rw [hi.2.1]; exact hG) S0 (hE p1 ins p2 sP hk) hi.1.2
  have c : forall j, j < 15 -> y (nthN clL j) = [] := cz
  refine ⟨N, y, Nat.le_trans bN (Nat.add_le_add_right (hcb t p1 ins p2 sP m ht hk hp1 hw) _), R, ⟨⟨⟨y6, y1, y2, c 0 (Nat.succ_pos 14), y4, y5, c 1 (Nat.le_of_ble_eq_true rfl),
    c 2 (Nat.le_of_ble_eq_true rfl), c 5 (Nat.le_of_ble_eq_true rfl), c 6 (Nat.le_of_ble_eq_true rfl),
    c 7 (Nat.le_of_ble_eq_true rfl), fun j hj => ?_, y13⟩, fun j hj => by rw [c j hj]; exact Nat.zero_le _⟩, ?_, ?_⟩, ?_⟩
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

include hB hkL hP hE hcb in
theorem hb_ofP (t : Nat) (x : Nat -> List Bool) (ht : t < T) (hi : UInvL S0 w d0 t x /\ x 17 = repE x0 ef d0 t /\ Fm x)
    (hn : stepE xsim lg ef d0 t (repE x0 ef d0 t) = true -> False) :
    Exists fun N => Exists fun y => N <= cb + 6 * ones (x 6) /\ IRuns xs q N (o + 1) x bad y := by
  obtain ⟨hpc, p1, ins, p2, sP, hk', hp1, he, ha⟩ := hP t ht
  obtain ⟨m, hw⟩ := Found.Pnp765.le_ex _ _ (Nat.le_of_lt hpc)
  obtain ⟨a6, a1, a2, a3, a4, a5, a7, a8, a11, a12, a14, az, a13⟩ := hi.1.1
  have hc : stepE xsim lg ef d0 t (x 17) = false := by
    rw [hi.2.1]
    cases e : stepE xsim lg ef d0 t (repE x0 ef d0 t) with
    | false => rfl
    | true => exact absurd e hn
  have z0 : forall j, j < 15 -> (x (nthN clL j)).length <= S0 := hi.1.2
  obtain ⟨N, y, bN, R⟩ := Found.Pnp1133.body_badP xs q (o + 1) kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B'
    Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w m lg T t hkL ht hw hpc p1 p2 ins sP
    hk' hp1 d0 (x 17) x a6 a1 a2 a7 a4 a5 a3 a8 a11 a12 az a13 a14 rfl xsim ef he ha hc S0 (hE p1 ins p2 sP hk') z0
  refine ⟨N, y, Nat.le_trans bN (Nat.add_le_add_right
    (Nat.le_trans (Nat.le_add_right _ _) (hcb t p1 ins p2 sP m ht hk' hp1 hw)) _), R⟩

include hB hL hkL hP hFm hE hcb in
theorem upass_accP (x : Nat -> List Bool) (hi : UInvL S0 w d0 0 x) (hS : x 17 = x0 d0) (hF : Fm x) (hk : x 18 = trs T)
    (hf : (passE xsim x0 lg ef d0 T).2 = true) :
    Exists fun N => Exists fun y => N <= T * (cb + 2) + 1 /\ IRuns xs q N o x Done y /\ UInvL S0 w d0 T y /\
      y 17 = repE x0 ef d0 T /\ Fm y := by
  obtain ⟨N, y, b, R, i⟩ := Found.Pnp1130.recloop_costP xs q o 18 Done (ok + 15) T cb
    (fun t x => UInvL S0 w d0 t x /\ x 17 = repE x0 ef d0 t /\ Fm x)
    (fun t => stepE xsim lg ef d0 t (repE x0 ef d0 t) = true) (fun x => 6 * ones (x 6))
    (fun t x x' hi hx => inv_kL w ef d0 x0 Fm S0 t x x' hi hFm hx)
    (fun x x' hx => by show 6 * ones (x' 6) = 6 * ones (x 6); rw [hx 6 rfl])
    (fun t x ht hi hG => hg_ofP xs xsim q o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w lg ef T d0 x0 hkL hP Fm S0 cb hE hcb hFm t x ht hi hG)
    hL T 0 x (Nat.zero_add T) ⟨hi, hS, hF⟩ hk (fun t _ ht => (passE_flag xsim x0 lg ef d0 T).1 hf t ht)
  have z : 6 * ones (x 6) = 0 := by rw [ones_zero (x 6) (by rw [hi.1.1, Nat.zero_mul])]
  rw [z] at b
  exact ⟨N, y, Nat.le_trans (Nat.le_add_right N _) b, R, i.1, i.2.1, i.2.2⟩

include hB hL hkL hP hFm hE hcb in
theorem upass_rejP (x : Nat -> List Bool) (hi : UInvL S0 w d0 0 x) (hS : x 17 = x0 d0) (hF : Fm x) (hk : x 18 = trs T)
    (hf : (passE xsim x0 lg ef d0 T).2 = false) :
    Exists fun N => Exists fun y => N <= T * (cb + 2) + 1 /\ IRuns xs q N o x bad y := by
  have ex : Exists fun t => t < T /\ stepE xsim lg ef d0 t (repE x0 ef d0 t) = false := by
    cases e : allB (fun t => stepE xsim lg ef d0 t (repE x0 ef d0 t)) T with
    | false => exact allB_false _ T e
    | true =>
      have := (passE_flag xsim x0 lg ef d0 T).2 (allB_true _ T e)
      rw [hf] at this; cases this
  obtain ⟨t0, h0, h1, h2⟩ := first_bad _ T ex
  have z : 6 * ones (x 6) = 0 := by rw [ones_zero (x 6) (by rw [hi.1.1, Nat.zero_mul])]
  obtain ⟨N, y, b, R⟩ := Found.Pnp1130.recloop_rejP xs q o 18 Done (ok + 15) bad T cb
    (fun t x => UInvL S0 w d0 t x /\ x 17 = repE x0 ef d0 t /\ Fm x)
    (fun t => stepE xsim lg ef d0 t (repE x0 ef d0 t) = true) (fun x => 6 * ones (x 6))
    (fun t x x' hi hx => inv_kL w ef d0 x0 Fm S0 t x x' hi hFm hx)
    (fun x x' hx => by show 6 * ones (x' 6) = 6 * ones (x 6); rw [hx 6 rfl])
    (fun t x ht hi hG => hg_ofP xs xsim q o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w lg ef T d0 x0 hkL hP Fm S0 cb hE hcb hFm t x ht hi hG)
    (fun t x ht hi hn => hb_ofP xs xsim q o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT
      ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N hB w lg ef T d0 x0 hkL hP Fm S0 cb hE hcb t x ht hi hn)
    hL t0 h0 (fun hh => by rw [h1] at hh; cases hh) T 0 x (Nat.zero_add T) (Nat.zero_le t0) ⟨hi, hS, hF⟩ hk
    (fun t _ ht => h2 t ht)
  have b' : N <= T * (cb + 2) + 1 + 0 := by rw [← z]; exact b
  exact ⟨N, y, b', R⟩

end

end Found.Pnp1134

#print axioms Found.Pnp1134.ones_zero
#print axioms Found.Pnp1134.hg_ofP
#print axioms Found.Pnp1134.hb_ofP
#print axioms Found.Pnp1134.upass_accP
#print axioms Found.Pnp1134.upass_rejP
