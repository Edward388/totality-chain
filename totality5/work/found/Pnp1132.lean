/-
  T330 piece 1132. found/Pnp1132 -- one record of the register pass in potential form (route (a)-2,
  PNP_MAP note 91 (iv): the record read of Pnp870 is already in potential form (steps plus six ones
  of the new log position <= 20 pc + 15 m + 28 + six ones of the old); the fetch and replay
  (Pnp1027) costs at most cRest, with no counter term; the fifteen work registers then have length
  at most S0 + w + 1 + cRest, bounded through the replay steps only, so clearing them costs no
  counter term either).

  cRest, cCoreP: the bounds. sumP: the sum of the two parts. body_coreP: the core of Pnp1028 with
  the potential bound and the work register lengths.
    * cRest, cCoreP; sumP, body_coreP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1028

namespace Found.Pnp1132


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

def cRest (S0 : Nat) (p1 : List IIns) (ins : IIns) (d0 : Nat) : Nat :=
  S0 + 7 * p1.length + Found.Pnp847.costP p1 + 34 + 9 + Found.Pnp843.costF (Found.Pnp844.flds ins) +
    (Found.Pnp1018.cRE S0 S0 d0 + 5)

def cCoreP (S0 m pc : Nat) (p1 : List IIns) (ins : IIns) (d0 : Nat) : Nat :=
  20 * pc + 15 * m + 28 + cRest S0 p1 ins d0

theorem sumP (N1 N2 A B P Q : Nat) (h1 : N1 + P <= A + Q) (h2 : N2 <= B) : N1 + N2 + P <= A + B + Q := by
  have S := Nat.add_le_add h1 h2
  have e1 : N1 + P + N2 = N1 + N2 + P := by lib_nat
  have e2 : A + Q + B = A + B + Q := by lib_nat
  rw [e1, e2] at S
  exact S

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
theorem body_coreP (S0 : Nat) (heF : Found.Pnp1025.eF ins <= S0)
    (hcl : forall m, m < 15 -> (x (nthN clL m)).length <= S0) :
    Exists fun N => Exists fun y => N + 6 * ones (y 6) <= cCoreP S0 m (lg s).pc p1 ins d0 + 6 * ones (x 6) /\
      IRuns xs q N o x (resX xs ku0 ku1 ku2 kuN ok bad (lg s).out sv d0 ins) y /\
      binV (y 6) = (s + 1) * (w + 2) /\ y 17 = effStep d0 sv (effOf (some ins)) /\ y 13 = trs d0 /\
      y 1 = [] /\ y 2 = trs w /\ y 4 = [] /\ y 5 = [] /\
      (forall mm, mm < 15 -> (y (nthN clL mm)).length <= S0 + w + 1 + cRest S0 p1 ins d0) /\
      forall r, Avoid r [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] -> Fresh cs20 r 5 -> y r = x r := by
  obtain ⟨N1, y1, bN1, R1, i1, a1, o1, W1, c1, t1, s21, s31, k1⟩ :=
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
  obtain ⟨N2, y, bN2, R2, yS, yR, yk⟩ := Found.Pnp1027.passcore_runB xs q X kP 9 10 7 3 11 12 E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr'
    PdF PdT cs20 13 14 15 16 17 8 ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N h.pc um_regs um_pr um_pr5
    AV.1 AV.2.1 AV.2.2.1 AV.2.2.2.1 AV.2.2.2.2 p1 p2 ins sP sv (lg s).out d0 hkP y1 t1 a1
    (by rw [kk 11 rfl rfl rfl rfl rfl rfl rfl rfl]; exact h11) (by rw [kk 12 rfl rfl rfl rfl rfl rfl rfl rfl]; exact h12)
    csz (by rw [kk 13 rfl rfl rfl rfl rfl rfl rfl rfl]; exact h13) (by rw [kk 14 rfl rfl rfl rfl rfl rfl rfl rfl]; exact h14)
    (by rw [kk 17 rfl rfl rfl rfl rfl rfl rfl rfl]; exact h17) o1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩ S0 heF (by rw [kk 15 rfl rfl rfl rfl rfl rfl rfl rfl]; exact hcl 8 (Nat.le_of_ble_eq_true rfl))
    (by rw [kk 16 rfl rfl rfl rfl rfl rfl rfl rfl]; exact hcl 9 (Nat.le_of_ble_eq_true rfl))
  rw [kk 9 rfl rfl rfl rfl rfl rfl rfl rfl] at bN2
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
  have L3 : (y1 3).length <= S0 + w + 1 := by
    rw [a1, Found.Pnp868.len_trs, ← hp1]
    exact Nat.le_trans (Nat.le_of_lt hpc) (Nat.le_trans (Nat.le_add_left w S0) (Nat.le_add_right _ 1))
  have L7 : (y1 7).length <= S0 + w + 1 := by rw [t1]; exact Nat.zero_le _
  have L8 : (y1 8).length <= S0 + w + 1 := by
    rw [o1]
    have e : (encOut (lg s).out).length <= 1 := by
      cases (lg s).out with
      | none => exact Nat.zero_le _
      | some b => exact Nat.le_refl _
    exact Nat.le_trans e (Nat.le_add_left 1 _)
  have Lx : forall r i, i < 15 -> nthN clL i = r -> y1 r = x r -> (y1 r).length <= S0 + w + 1 := fun r i hi e hr => by
    rw [hr]
    have hh := hcl i hi
    rw [e] at hh
    exact Nat.le_trans hh (Nat.le_trans (Nat.le_add_right S0 w) (Nat.le_add_right _ 1))
  have h9' : (x 9).length <= S0 := hcl 3 (Nat.le_of_ble_eq_true rfl)
  have bN2' : N2 <= cRest S0 p1 ins d0 := Nat.le_trans bN2
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right h9' _) _) _) _) _) _)
  refine ⟨N1 + N2, y, ?_, iruns_seq xs q N1 N2 o X _ x y1 y R1 R2, ?_, yS, yR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kp 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
    exact sumP N1 N2 _ _ _ _ bN1 bN2'
  · rw [kp 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]; exact i1
  · rw [kp 1 (Or.inl rfl)]; exact c1
  · rw [kp 2 (Or.inr (Or.inl rfl))]; exact W1
  · rw [kp 4 (Or.inr (Or.inr (Or.inl rfl)))]; exact s21
  · rw [kp 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact s31
  · intro mm hm
    cases mm with
    | zero =>
      show (y 3).length <= _
      exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 3) (Nat.add_le_add L3 bN2')
    | succ m => cases m with
      | zero =>
        show (y 7).length <= _
        exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 7) (Nat.add_le_add L7 bN2')
      | succ m => cases m with
        | zero =>
          show (y 8).length <= _
          exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 8) (Nat.add_le_add L8 bN2')
        | succ m => cases m with
          | zero =>
            show (y 9).length <= _
            exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 9) (Nat.add_le_add (Lx 9 3 (Nat.le_of_ble_eq_true rfl) rfl (kk 9 rfl rfl rfl rfl rfl rfl rfl rfl)) bN2')
          | succ m => cases m with
            | zero =>
              show (y 10).length <= _
              exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 10) (Nat.add_le_add (Lx 10 4 (Nat.le_of_ble_eq_true rfl) rfl (kk 10 rfl rfl rfl rfl rfl rfl rfl rfl)) bN2')
            | succ m => cases m with
              | zero =>
                show (y 11).length <= _
                exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 11) (Nat.add_le_add (Lx 11 5 (Nat.le_of_ble_eq_true rfl) rfl (kk 11 rfl rfl rfl rfl rfl rfl rfl rfl)) bN2')
              | succ m => cases m with
                | zero =>
                  show (y 12).length <= _
                  exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 12) (Nat.add_le_add (Lx 12 6 (Nat.le_of_ble_eq_true rfl) rfl (kk 12 rfl rfl rfl rfl rfl rfl rfl rfl)) bN2')
                | succ m => cases m with
                  | zero =>
                    show (y 14).length <= _
                    exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 14) (Nat.add_le_add (Lx 14 7 (Nat.le_of_ble_eq_true rfl) rfl (kk 14 rfl rfl rfl rfl rfl rfl rfl rfl)) bN2')
                  | succ m => cases m with
                    | zero =>
                      show (y 15).length <= _
                      exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 15) (Nat.add_le_add (Lx 15 8 (Nat.le_of_ble_eq_true rfl) rfl (kk 15 rfl rfl rfl rfl rfl rfl rfl rfl)) bN2')
                    | succ m => cases m with
                      | zero =>
                        show (y 16).length <= _
                        exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 16) (Nat.add_le_add (Lx 16 9 (Nat.le_of_ble_eq_true rfl) rfl (kk 16 rfl rfl rfl rfl rfl rfl rfl rfl)) bN2')
                      | succ m => cases m with
                        | zero =>
                          show (y 20).length <= _
                          exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 20) (Nat.add_le_add (Lx 20 10 (Nat.le_of_ble_eq_true rfl) rfl (kk 20 rfl rfl rfl rfl rfl rfl rfl rfl)) bN2')
                        | succ m => cases m with
                          | zero =>
                            show (y 21).length <= _
                            exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 21) (Nat.add_le_add (Lx 21 11 (Nat.le_of_ble_eq_true rfl) rfl (kk 21 rfl rfl rfl rfl rfl rfl rfl rfl)) bN2')
                          | succ m => cases m with
                            | zero =>
                              show (y 22).length <= _
                              exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 22) (Nat.add_le_add (Lx 22 12 (Nat.le_of_ble_eq_true rfl) rfl (kk 22 rfl rfl rfl rfl rfl rfl rfl rfl)) bN2')
                            | succ m => cases m with
                              | zero =>
                                show (y 23).length <= _
                                exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 23) (Nat.add_le_add (Lx 23 13 (Nat.le_of_ble_eq_true rfl) rfl (kk 23 rfl rfl rfl rfl rfl rfl rfl rfl)) bN2')
                              | succ m => cases m with
                                | zero =>
                                  show (y 24).length <= _
                                  exact Nat.le_trans (Found.Pnp1016.iruns_len xs q N2 X _ y1 y R2 24) (Nat.add_le_add (Lx 24 14 (Nat.le_of_ble_eq_true rfl) rfl (kk 24 rfl rfl rfl rfl rfl rfl rfl rfl)) bN2')
                                | succ m => cases m with
                                  | zero => exact absurd hm (Nat.lt_irrefl 15)
                                  | succ m => exact absurd hm (fun hh => Nat.lt_irrefl 15 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ 15) (Nat.le_add_left 16 m)) hh))
  · intro r av fr
    obtain ⟨a1', a2', a3', a4', a5', a6', a7', a8', a9', a10', a11', a12', a13', a14', a15', a16', a17', _⟩ := av
    rw [keep2 r ⟨a9', a10', a7', a3', a11', a12', True.intro⟩ a14' a15' a16' a17' a8' a13' fr]
    exact kk r a1' a2' a3' a4' a5' a6' a7' a8'

end

end Found.Pnp1132

#print axioms Found.Pnp1132.sumP
#print axioms Found.Pnp1132.body_coreP
