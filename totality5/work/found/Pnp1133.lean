/-
  T330 piece 1133. found/Pnp1133 -- one record of the register pass, success and failure, in
  potential form (route (a)-2, PNP_MAP note 91 (iv): body_ok and body_bad of Pnp930 from Pnp1132
  body_coreP; on success the fifteen work registers are cleared at cost 15 (S0 + w + 1 + cRest + 1),
  with no counter term, and the bound has the form N + 6 ones (y 6) <= c + 6 ones (x 6) that Pnp1130
  telescopes over the records).

  body_okP, body_badP.
    * body_okP, body_badP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1132

namespace Found.Pnp1133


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

open Found.Pnp930 (clL BodyAt)
open Found.Pnp819 (ones)


open Found.Pnp1132 (cRest cCoreP sumP body_coreP)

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
theorem body_okP (xsim : List (List Bool)) (ef : Nat -> Eff) (he : ef s = effOf (some ins))
    (ha : RdAgree xs xsim ku0 ku1 ku2 kuN ins) (hc : stepE xsim lg ef d0 s sv = true) (S0 : Nat) (heF : Found.Pnp1025.eF ins <= S0)
    (hcl : forall m, m < 15 -> (x (nthN clL m)).length <= S0) :
    Exists fun N => Exists fun y => N + 6 * ones (y 6) <= cCoreP S0 m (lg s).pc p1 ins d0 +
      15 * (S0 + w + 1 + cRest S0 p1 ins d0 + 1) + 6 * ones (x 6) /\ IRuns xs q N o x (ok + 15) y /\
      binV (y 6) = (s + 1) * (w + 2) /\ y 17 = effStep d0 sv (ef s) /\ y 13 = trs d0 /\
      y 1 = [] /\ y 2 = trs w /\ y 4 = [] /\ y 5 = [] /\ (forall m, m < 15 -> y (nthN clL m) = []) /\
      forall r, Avoid r [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] -> Fresh cs20 r 5 -> y r = x r := by
  obtain ⟨N1, y1, bN1, R1, i1, S1, r1, c1, W1, s41, s51, ln1, k1⟩ := body_coreP xs q o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj
    Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N h w m lg T s hkL hs hw hpc
    p1 p2 ins sP hkP hp1 d0 sv x hx h1 h2 h7 h4 h5 h3 h8 h11 h12 hz h13 h14 h17 S0 heF hcl
  rw [res_ok xs xsim ku0 ku1 ku2 kuN ok bad lg ef d0 s sv ins he ha hc] at R1
  obtain ⟨N2, y, bN2, R2, cz, k2⟩ := Found.Pnp1014.clrL_runB xs q ok _ clL h.cl rfl y1 ln1
  have kk : forall r, Avoid r clL -> y r = y1 r := k2
  have av : forall r, Nat.ble (r + 1) 20 = true -> Avoid r [3, 7, 8, 9, 10, 11, 12, 14, 15, 16] -> Avoid r clL :=
    fun r hr a => by
      have fr := f20 r hr 5
      exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.2.1, fr 0 (Nat.succ_pos 4), fr 1 (Nat.le_of_ble_eq_true rfl),
        fr 2 (Nat.le_of_ble_eq_true rfl), fr 3 (Nat.le_of_ble_eq_true rfl), fr 4 (Nat.le_of_ble_eq_true rfl), True.intro⟩
  refine ⟨N1 + N2, y, ?_, iruns_seq xs q N1 N2 o ok _ x y1 y R1 R2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cz, ?_⟩
  · rw [kk 6 (av 6 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩)]
    exact sumP N1 N2 _ _ _ _ bN1 bN2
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
theorem body_badP (xsim : List (List Bool)) (ef : Nat -> Eff) (he : ef s = effOf (some ins))
    (ha : RdAgree xs xsim ku0 ku1 ku2 kuN ins) (hc : stepE xsim lg ef d0 s sv = false) (S0 : Nat) (heF : Found.Pnp1025.eF ins <= S0)
    (hcl : forall m, m < 15 -> (x (nthN clL m)).length <= S0) :
    Exists fun N => Exists fun y => N <= cCoreP S0 m (lg s).pc p1 ins d0 + 6 * ones (x 6) /\ IRuns xs q N o x bad y := by
  obtain ⟨N1, y1, bN1, R1, _⟩ := body_coreP xs q o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj
    Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N h w m lg T s hkL hs hw hpc
    p1 p2 ins sP hkP hp1 d0 sv x hx h1 h2 h7 h4 h5 h3 h8 h11 h12 hz h13 h14 h17 S0 heF hcl
  rw [res_bad xs xsim ku0 ku1 ku2 kuN ok bad lg ef d0 s sv ins he ha hc] at R1
  exact ⟨N1, y1, Nat.le_trans (Nat.le_add_right N1 _) bN1, R1⟩


end

end Found.Pnp1133

#print axioms Found.Pnp1133.body_okP
#print axioms Found.Pnp1133.body_badP
