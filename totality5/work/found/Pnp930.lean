/-
  T330 piece 930. found/Pnp930 -- one record of the register pass (route (a)-2, route R1: with the
  register map of Pnp927 the record read of Pnp870 puts the pc and the output of record s on 3 and
  8, the fetch and replay of Pnp924 runs instruction pc on stack 17 and checks it, and on success
  the work registers are emptied (Pnp928)).

  BodyAt places the three parts. If the pass check stepE is true for record s and stack sv, the
  run from o reaches ok + 15 with the log position on record s + 1, stack 17 replayed, R kept, the
  log registers 1, 2, 4, 5 as before, the work list clL empty and every other register below 20
  and outside the fields kept (body_ok); if the check is false the run reaches bad (body_bad).
    * clL, BodyAt; body_core, body_ok, body_bad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp925
import found.Pnp927
import found.Pnp928
import found.Pnp929

namespace Found.Pnp930

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp825 (Eff effStep effOf)
open Found.Pnp828 (stepE)
open Found.Pnp849 (Fresh nthN)
open Found.Pnp864 (encOut)
open Found.Pnp870 (ReadRAt readR_run)
open Found.Pnp879 (Avoid)
open Found.Pnp880 (ClrsAt)
open Found.Pnp922 (resX)
open Found.Pnp924 (PassCoreAt passcore_run)
open Found.Pnp925 (RdAgree res_ok res_bad)
open Found.Pnp927 (cs20 f20 um_dist um_regs um_pr um_pr5 um_avoid)
open Found.Pnp928 (ndB clrL_run)

/-- The work registers emptied after a record. -/
def clL : List Nat := [3, 7, 8, 9, 10, 11, 12, 14, 15, 16, 20, 21, 22, 23, 24]

structure BodyAt (q : List IIns) (o kL kP f Z O0 F T1 eF eT X : Nat)
    (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N : Nat) :
    Prop where
  rd : ReadRAt q o kL 1 2 3 4 5 6 7 f Z O0 F T1 8 eF eT X
  pc : PassCoreAt q X kP 9 10 7 3 11 12 E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs20
    13 14 15 16 17 8 ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N
  cl : ClrsAt q ok (nthN clL) 15

section
variable (xs : List (List Bool)) (q : List IIns) (o kL kP f Z O0 F T1 eF eT X : Nat)
  (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N : Nat)
  (h : BodyAt q o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N)
  (w m : Nat) (lg : Nat -> Ev) (T s : Nat) (hkL : nthS xs kL = some (encLog w lg T)) (hs : s < T)
  (hw : w = (lg s).pc + m) (hpc : (lg s).pc < w)
  (p1 p2 : List IIns) (ins : IIns) (sP : List Bool) (hkP : nthS xs kP = some (encP (p1 ++ ins :: p2) sP))
  (hp1 : (lg s).pc = p1.length) (d0 : Nat) (sv : List Bool)
  (x : Nat -> List Bool) (hx : binV (x 6) = s * (w + 2)) (h1 : x 1 = []) (h2 : x 2 = trs w) (h7 : x 7 = [])
  (h4 : x 4 = []) (h5 : x 5 = []) (h3 : x 3 = []) (h8 : x 8 = []) (h11 : x 11 = []) (h12 : x 12 = [])
  (hz : forall m, m < 5 -> x (cs20 m) = []) (h13 : x 13 = trs d0) (h14 : x 14 = []) (h17 : x 17 = sv)

include h hkL hs hw hpc hkP hp1 hx h1 h2 h7 h4 h5 h3 h8 h11 h12 hz h13 h14 h17 in
theorem body_core :
    Exists fun N => Exists fun y => IRuns xs q N o x (resX xs ku0 ku1 ku2 kuN ok bad (lg s).out sv d0 ins) y /\
      binV (y 6) = (s + 1) * (w + 2) /\ y 17 = effStep d0 sv (effOf (some ins)) /\ y 13 = trs d0 /\
      y 1 = [] /\ y 2 = trs w /\ y 4 = [] /\ y 5 = [] /\
      forall r, Avoid r [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] -> Fresh cs20 r 5 -> y r = x r := by
  obtain ⟨N1, y1, _, R1, i1, a1, o1, W1, c1, t1, s21, s31, k1⟩ :=
    readR_run xs q o kL 1 2 3 4 5 6 7 f Z O0 F T1 8 eF eT X h.rd um_dist rfl rfl rfl rfl rfl rfl rfl
      w m lg T s hkL hs hw hpc x hx h1 h2 h7 h4 h5
  have kk : forall r, Nat.beq r 1 = false -> Nat.beq r 2 = false -> Nat.beq r 3 = false -> Nat.beq r 4 = false ->
      Nat.beq r 5 = false -> Nat.beq r 6 = false -> Nat.beq r 7 = false -> Nat.beq r 8 = false -> y1 r = x r := k1
  rw [h3, Found.Pnp785.app_nil', hp1] at a1
  rw [h8, Found.Pnp785.app_nil'] at o1
  have csz : forall m, m < 5 -> y1 (cs20 m) = [] := fun m hm => by
    have fr := Found.Pnp927.avoid_cs m [1, 2, 3, 4, 5, 6, 7, 8] (fun r hr => by
      cases hr with
      | head => exact Nat.le_of_ble_eq_true rfl
      | tail _ hr => cases hr with
        | head => exact Nat.le_of_ble_eq_true rfl
        | tail _ hr => cases hr with
          | head => exact Nat.le_of_ble_eq_true rfl
          | tail _ hr => cases hr with
            | head => exact Nat.le_of_ble_eq_true rfl
            | tail _ hr => cases hr with
              | head => exact Nat.le_of_ble_eq_true rfl
              | tail _ hr => cases hr with
                | head => exact Nat.le_of_ble_eq_true rfl
                | tail _ hr => cases hr with
                  | head => exact Nat.le_of_ble_eq_true rfl
                  | tail _ hr => cases hr with
                    | head => exact Nat.le_of_ble_eq_true rfl
                    | tail _ hr => cases hr)
    rw [kk (cs20 m) fr.1 fr.2.1 fr.2.2.1 fr.2.2.2.1 fr.2.2.2.2.1 fr.2.2.2.2.2.1 fr.2.2.2.2.2.2.1 fr.2.2.2.2.2.2.2.1]
    exact hz m hm
  have AV := um_avoid
  obtain ⟨N2, y, R2, yS, yR, yk⟩ := passcore_run xs q X kP 9 10 7 3 11 12 E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr'
    PdF PdT cs20 13 14 15 16 17 8 ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N h.pc um_regs um_pr um_pr5
    AV.1 AV.2.1 AV.2.2.1 AV.2.2.2.1 AV.2.2.2.2 p1 p2 ins sP sv (lg s).out d0 hkP y1 t1 a1
    (by rw [kk 11 rfl rfl rfl rfl rfl rfl rfl rfl]; exact h11) (by rw [kk 12 rfl rfl rfl rfl rfl rfl rfl rfl]; exact h12)
    csz (by rw [kk 13 rfl rfl rfl rfl rfl rfl rfl rfl]; exact h13) (by rw [kk 14 rfl rfl rfl rfl rfl rfl rfl rfl]; exact h14)
    (by rw [kk 17 rfl rfl rfl rfl rfl rfl rfl rfl]; exact h17) o1
  have keep2 : forall r, Avoid r [9, 10, 7, 3, 11, 12] -> Nat.beq r 14 = false -> Nat.beq r 15 = false ->
      Nat.beq r 16 = false -> Nat.beq r 17 = false -> Nat.beq r 8 = false -> Nat.beq r 13 = false -> Fresh cs20 r 5 ->
      y r = y1 r := fun r av r14 r15 r16 r17 r8 r13 fr =>
    yk r av ⟨av.1, av.2.2.1, fr, r14, av.2.2.2.2.2.1, r15, r16, r17, r8⟩ r13
  have kp : forall r, r = 1 \/ r = 2 \/ r = 4 \/ r = 5 \/ r = 6 -> y r = y1 r := fun r hr => by
    cases hr with
    | inl e => rw [e]; exact keep2 1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩ rfl rfl rfl rfl rfl rfl (f20 1 rfl 5)
    | inr hr => cases hr with
      | inl e => rw [e]; exact keep2 2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩ rfl rfl rfl rfl rfl rfl (f20 2 rfl 5)
      | inr hr => cases hr with
        | inl e => rw [e]; exact keep2 4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩ rfl rfl rfl rfl rfl rfl (f20 4 rfl 5)
        | inr hr => cases hr with
          | inl e => rw [e]; exact keep2 5 ⟨rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩ rfl rfl rfl rfl rfl rfl (f20 5 rfl 5)
          | inr e => rw [e]; exact keep2 6 ⟨rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩ rfl rfl rfl rfl rfl rfl (f20 6 rfl 5)
  refine ⟨N1 + N2, y, iruns_seq xs q N1 N2 o X _ x y1 y R1 R2, ?_, yS, yR, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kp 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]; exact i1
  · rw [kp 1 (Or.inl rfl)]; exact c1
  · rw [kp 2 (Or.inr (Or.inl rfl))]; exact W1
  · rw [kp 4 (Or.inr (Or.inr (Or.inl rfl)))]; exact s21
  · rw [kp 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact s31
  · intro r av fr
    obtain ⟨a1', a2', a3', a4', a5', a6', a7', a8', a9', a10', a11', a12', a13', a14', a15', a16', a17', _⟩ := av
    rw [keep2 r ⟨a9', a10', a7', a3', a11', a12', True.intro⟩ a14' a15' a16' a17' a8' a13' fr]
    exact kk r a1' a2' a3' a4' a5' a6' a7' a8'

include h hkL hs hw hpc hkP hp1 hx h1 h2 h7 h4 h5 h3 h8 h11 h12 hz h13 h14 h17 in
theorem body_ok (xsim : List (List Bool)) (ef : Nat -> Eff) (he : ef s = effOf (some ins))
    (ha : RdAgree xs xsim ku0 ku1 ku2 kuN ins) (hc : stepE xsim lg ef d0 s sv = true) :
    Exists fun N => Exists fun y => IRuns xs q N o x (ok + 15) y /\
      binV (y 6) = (s + 1) * (w + 2) /\ y 17 = effStep d0 sv (ef s) /\ y 13 = trs d0 /\
      y 1 = [] /\ y 2 = trs w /\ y 4 = [] /\ y 5 = [] /\ (forall m, m < 15 -> y (nthN clL m) = []) /\
      forall r, Avoid r [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] -> Fresh cs20 r 5 -> y r = x r := by
  obtain ⟨N1, y1, R1, i1, S1, r1, c1, W1, s41, s51, k1⟩ := body_core xs q o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj
    Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N h w m lg T s hkL hs hw hpc
    p1 p2 ins sP hkP hp1 d0 sv x hx h1 h2 h7 h4 h5 h3 h8 h11 h12 hz h13 h14 h17
  rw [res_ok xs xsim ku0 ku1 ku2 kuN ok bad lg ef d0 s sv ins he ha hc] at R1
  obtain ⟨N2, y, R2, cz, k2⟩ := clrL_run xs q ok clL h.cl rfl y1
  have kk : forall r, Avoid r clL -> y r = y1 r := k2
  have av : forall r, Nat.ble (r + 1) 20 = true -> Avoid r [3, 7, 8, 9, 10, 11, 12, 14, 15, 16] -> Avoid r clL :=
    fun r hr a => by
      have fr := f20 r hr 5
      exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.2.1, fr 0 (Nat.succ_pos 4), fr 1 (Nat.le_of_ble_eq_true rfl),
        fr 2 (Nat.le_of_ble_eq_true rfl), fr 3 (Nat.le_of_ble_eq_true rfl), fr 4 (Nat.le_of_ble_eq_true rfl), True.intro⟩
  refine ⟨N1 + N2, y, iruns_seq xs q N1 N2 o ok _ x y1 y R1 R2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cz, ?_⟩
  · rw [kk 6 (av 6 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩)]; exact i1
  · rw [kk 17 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, he]; exact S1
  · rw [kk 13 (av 13 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩)]; exact r1
  · rw [kk 1 (av 1 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩)]; exact c1
  · rw [kk 2 (av 2 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩)]; exact W1
  · rw [kk 4 (av 4 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩)]; exact s41
  · rw [kk 5 (av 5 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩)]; exact s51
  · intro r a fr
    have a0 := a
    obtain ⟨_, _, a3', _, _, _, a7', a8', a9', a10', a11', a12', _, a14', a15', a16', _, _⟩ := a0
    rw [kk r ⟨a3', a7', a8', a9', a10', a11', a12', a14', a15', a16', fr 0 (Nat.succ_pos 4),
      fr 1 (Nat.le_of_ble_eq_true rfl), fr 2 (Nat.le_of_ble_eq_true rfl), fr 3 (Nat.le_of_ble_eq_true rfl),
      fr 4 (Nat.le_of_ble_eq_true rfl), True.intro⟩]
    exact k1 r a fr

include h hkL hs hw hpc hkP hp1 hx h1 h2 h7 h4 h5 h3 h8 h11 h12 hz h13 h14 h17 in
theorem body_bad (xsim : List (List Bool)) (ef : Nat -> Eff) (he : ef s = effOf (some ins))
    (ha : RdAgree xs xsim ku0 ku1 ku2 kuN ins) (hc : stepE xsim lg ef d0 s sv = false) :
    Exists fun N => Exists fun y => IRuns xs q N o x bad y := by
  obtain ⟨N1, y1, R1, _⟩ := body_core xs q o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj
    Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N h w m lg T s hkL hs hw hpc
    p1 p2 ins sP hkP hp1 d0 sv x hx h1 h2 h7 h4 h5 h3 h8 h11 h12 hz h13 h14 h17
  rw [res_bad xs xsim ku0 ku1 ku2 kuN ok bad lg ef d0 s sv ins he ha hc] at R1
  exact ⟨N1, y1, R1⟩

end

end Found.Pnp930

#print axioms Found.Pnp930.body_core
#print axioms Found.Pnp930.body_ok
#print axioms Found.Pnp930.body_bad
