/-
  T330 piece 1136. found/Pnp1136 -- one register of the universal verifier with the linear pass
  bound (route (a)-2, PNP_MAP note 91 (iv): Pnp1091 with the register pass of Pnp1134; the record
  bound cb now only has to cover cCoreP + 15 (S0 + w + 1 + cRest + 1), with no counter length J).

  reg_accP, reg_rejP.
    * reg_accP, reg_rejP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1091
import found.Pnp1134

namespace Found.Pnp1136

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push)
open Found.Pnp810 (trs)
open Found.Pnp825 (Eff repE)
open Found.Pnp828 (passE)
open Found.Pnp849 (Fresh)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp879 (Avoid)
open Found.Pnp904 (RecLoop)
open Found.Pnp927 (cs20 ne_beq f20)
open Found.Pnp930 (BodyAt)
open Found.Pnp931 (UInv PcOk upass_acc upass_rej)

open Found.Pnp849 (nthN)
open Found.Pnp928 (notIn)
open Found.Pnp930 (clL)
open Found.Pnp931 (UInv PcOk)
open Found.Pnp933 (UPre RegBodyAt FmR fmR_keep)
open Found.Pnp1132 (cRest cCoreP)
open Found.Pnp1090 (UInvL)
open Found.Pnp1033 (len6)
open Found.Pnp822 (encP)

section
variable (xs xsim : List (List Bool)) (q : List IIns) (P0 o kL kP f Z O0 F T1 eF eT X : Nat)
  (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done : Nat)
  (h : RegBodyAt q P0 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done)
  (w : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (T : Nat)
  (hkL : nthS xs kL = some (encLog w lg T)) (hP : PcOk xs xsim kP ku0 ku1 ku2 kuN w lg ef T)
  (S0 cb : Nat)
  (hE : forall p1 ins p2 sP, nthS xs kP = some (encP (p1 ++ ins :: p2) sP) -> Found.Pnp1025.eF ins <= S0)

include h hkL hP hE in
theorem reg_accP (t Sx : Nat) (x : Nat -> List Bool) (hU : UPre w T t x)
    (hC : forall m, m < 15 -> (x (nthN clL m)).length <= S0) (h6 : (x 6).length <= Sx) (h17 : (x 17).length <= Sx)
    (h18 : (x 18).length <= Sx) (hSx : T * (cb + 2) + 1 + T <= Sx) (hcb : forall t' p1 ins p2 sP m, t' < T -> nthS xs kP = some (encP (p1 ++ ins :: p2) sP) ->
      (lg t').pc = p1.length -> w = (lg t').pc + m ->
      cCoreP S0 m (lg t').pc p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1) <= cb)
    (hf : (passE xsim (fun _ => []) lg ef t T).2 = true) :
    Exists fun N => Exists fun y => N <= (Sx + 1) + (Sx + 1) + (Sx + 1) + (7 * T + 2) + (T * (cb + 2) + 1) + 1 /\
      IRuns xs q N P0 x (Done + 1) y /\ UPre w T (t + 1) y /\ (forall m, m < 15 -> (y (nthN clL m)).length <= S0) /\
      (y 6).length <= Sx /\ (y 17).length <= Sx /\ (y 18).length <= Sx /\ forall r, 24 < r -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, u1, s1, k1, b19, b0, z6, kh⟩ := Found.Pnp1091.reg_setupL xs q P0 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq
    Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h w T S0 t Sx x hU hC h6 h17 h18
  obtain ⟨N2, y2, b2, R2, u2, _, ⟨c19, c0, ch⟩⟩ := Found.Pnp1134.upass_accP (xs := xs) (xsim := xsim) (q := q) (o := o) (Done := Done) (hB := h.bd) (hL := h.lp)
    (w := w) (lg := lg) (ef := ef) (T := T) (d0 := t) (x0 := fun _ => []) (hkL := hkL) (hP := hP) (Fm := FmR T y1)
    (S0 := S0) (cb := cb) (hE := hE) (hcb := hcb) (hFm := fmR_keep T y1) (x := y1) (hi := u1)
    (hS := s1) (hF := ⟨b19, b0, fun _ _ => rfl⟩) (hk := k1) (hf := hf)
  have R3 := irun1_push xs q Done 13 true h.ps y2
  obtain ⟨⟨_, a1, a2, a3, a4, a5, a7, a8, a11, a12, a14, az, a13⟩, cl⟩ := u2
  have kuh : forall r, Nat.beq r 13 = false -> forall v, y2 r = v -> upd y2 13 (true :: y2 13) r = v :=
    fun r hr v hv => by rw [upd_other y2 13 r _ hr]; exact hv
  have hP2 : N2 <= Sx := Nat.le_trans b2 (Nat.le_trans (Nat.le_add_right _ T) hSx)
  have hT2 : T + N2 <= Sx := by
    rw [Nat.add_comm]
    exact Nat.le_trans (Nat.add_le_add_right b2 T) hSx
  have L := Found.Pnp1016.iruns_len xs q N2 o Done y1 y2 R2
  refine ⟨_, _, Nat.add_le_add_right (Nat.add_le_add b1 b2) 1,
    iruns_seq xs q _ 1 P0 Done (Done + 1) x y2 _ (iruns_seq xs q N1 N2 P0 o Done x y1 y2 R1 R2) R3,
    ⟨kuh 1 rfl _ a1, kuh 2 rfl _ a2, kuh 3 rfl _ a3, kuh 4 rfl _ a4, kuh 5 rfl _ a5, kuh 7 rfl _ a7, kuh 8 rfl _ a8,
      kuh 11 rfl _ a11, kuh 12 rfl _ a12, kuh 14 rfl _ a14, fun m hm => ?_, ?_, kuh 19 rfl _ c19, kuh 0 rfl _ c0⟩,
    fun m hm => by rw [kuh _ (Found.Pnp928.notIn_nth 13 clL m rfl hm) _ rfl]; exact cl m hm, ?_, ?_, ?_, ?_⟩
  · exact kuh (cs20 m) (Found.Pnp831.beq_symm _ _ (f20 13 rfl 5 m hm)) _ (az m hm)
  · rw [upd_same, a13]; rfl
  · rw [upd_other y2 13 6 _ rfl]
    exact len6 0 N2 N2 Sx (by rw [Nat.zero_add]; exact hP2) (y1 6) (by rw [z6]; rfl) (y2 6) (L 6) (Nat.le_refl _)
  · rw [upd_other y2 13 17 _ rfl]
    exact len6 0 N2 N2 Sx (by rw [Nat.zero_add]; exact hP2) (y1 17) (by rw [s1]; rfl) (y2 17) (L 17) (Nat.le_refl _)
  · rw [upd_other y2 13 18 _ rfl]
    exact len6 T N2 N2 Sx hT2 (y1 18) (by rw [k1]; exact Found.Pnp868.len_trs T) (y2 18) (L 18) (Nat.le_refl _)
  · intro r hr
    have ne : Nat.beq r 13 = false := ne_beq r 13 (fun e => by
      rw [e] at hr
      exact Nat.lt_irrefl 13 (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hr))
    rw [upd_other y2 13 r _ ne, ch r hr]
    exact kh r hr

include h hkL hP hE in
theorem reg_rejP (t Sx : Nat) (x : Nat -> List Bool) (hU : UPre w T t x)
    (hC : forall m, m < 15 -> (x (nthN clL m)).length <= S0) (h6 : (x 6).length <= Sx) (h17 : (x 17).length <= Sx)
    (h18 : (x 18).length <= Sx) (hcb : forall t' p1 ins p2 sP m, t' < T -> nthS xs kP = some (encP (p1 ++ ins :: p2) sP) ->
      (lg t').pc = p1.length -> w = (lg t').pc + m ->
      cCoreP S0 m (lg t').pc p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1) <= cb)
    (hf : (passE xsim (fun _ => []) lg ef t T).2 = false) :
    Exists fun N => Exists fun y => N <= (Sx + 1) + (Sx + 1) + (Sx + 1) + (7 * T + 2) + (T * (cb + 2) + 1) /\
      IRuns xs q N P0 x bad y := by
  obtain ⟨N1, y1, b1, R1, u1, s1, k1, b19, b0, z6, kh⟩ := Found.Pnp1091.reg_setupL xs q P0 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq
    Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h w T S0 t Sx x hU hC h6 h17 h18
  obtain ⟨N2, y2, b2, R2⟩ := Found.Pnp1134.upass_rejP (xs := xs) (xsim := xsim) (q := q) (o := o) (Done := Done) (hB := h.bd) (hL := h.lp)
    (w := w) (lg := lg) (ef := ef) (T := T) (d0 := t) (x0 := fun _ => []) (hkL := hkL) (hP := hP) (Fm := FmR T y1)
    (S0 := S0) (cb := cb) (hE := hE) (hcb := hcb) (hFm := fmR_keep T y1) (x := y1) (hi := u1)
    (hS := s1) (hF := ⟨b19, b0, fun _ _ => rfl⟩) (hk := k1) (hf := hf)
  exact ⟨_, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 P0 o bad x y1 y2 R1 R2⟩

end

end Found.Pnp1136

#print axioms Found.Pnp1136.reg_accP
#print axioms Found.Pnp1136.reg_rejP
