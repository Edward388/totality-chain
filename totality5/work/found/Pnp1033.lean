/-
  T330 piece 1033. found/Pnp1033 -- one register of the universal verifier within a step bound
  (route (a)-2, route R1, the time count (viii): Pnp933 with the bounded register pass of Pnp1031;
  the setup costs three clears and one copy, and the registers 6, 17, 18 left by the pass have
  length at most the pass cost plus T (Pnp1016), so a bound Sx with T (cb + 2) + 1 + T <= Sx is
  kept from register to register).

  reg_setupB: the setup within (Sx + 1) * 3 + 7 T + 2 steps, with the clL registers kept empty.
  reg_accB, reg_rejB: one register within the setup bound plus T (cb + 2) + 2 steps.
    * len6, reg_setupB, reg_accB, reg_rejB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp933
import found.Pnp1031

namespace Found.Pnp1033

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
open Found.Pnp1028 (cCore)
open Found.Pnp1031 (UInvB)
open Found.Pnp822 (encP)

/-- A register left by a run from the empty list, or from trs T, stays below Sx. -/
theorem len6 (a N P Sx : Nat) (hl : a + N <= Sx) (l : List Bool) (hz : l.length = a) (y : List Bool)
    (hy : y.length <= l.length + N) (_ : N <= P) : y.length <= Sx := by
  rw [hz] at hy
  exact Nat.le_trans hy hl

section
variable (xs xsim : List (List Bool)) (q : List IIns) (P0 o kL kP f Z O0 F T1 eF eT X : Nat)
  (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done : Nat)
  (h : RegBodyAt q P0 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done)
  (w : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (T : Nat)
  (hkL : nthS xs kL = some (encLog w lg T)) (hP : PcOk xs xsim kP ku0 ku1 ku2 kuN w lg ef T)
  (S0 J cb : Nat)
  (hE : forall p1 ins p2 sP, nthS xs kP = some (encP (p1 ++ ins :: p2) sP) -> Found.Pnp1025.eF ins <= S0)
  (hJ : T * (w + 2) < Found.Pnp9.pow2 J)

include h in
theorem reg_setupB (t Sx : Nat) (x : Nat -> List Bool) (hU : UPre w T t x)
    (hC : forall m, m < 15 -> x (nthN clL m) = []) (h6 : (x 6).length <= Sx) (h17 : (x 17).length <= Sx)
    (h18 : (x 18).length <= Sx) :
    Exists fun N => Exists fun y => N <= (Sx + 1) + (Sx + 1) + (Sx + 1) + (7 * T + 2) /\ IRuns xs q N P0 x o y /\
      UInvB w t 0 y /\ y 17 = [] /\ y 18 = trs T /\ y 19 = trs T /\ y 0 = [] /\ y 6 = [] /\
      forall r, 24 < r -> y r = x r := by
  obtain ⟨a1, a2, a3, a4, a5, a7, a8, a11, a12, a14, az, a13, a19, a0⟩ := hU
  obtain ⟨y1, R1, e1, k1⟩ := clr_run xs q P0 6 (P0 + 1) h.c6 (x 6) x rfl
  obtain ⟨y2, R2, e2, k2⟩ := clr_run xs q (P0 + 1) 17 (P0 + 2) h.c17 (y1 17) y1 rfl
  obtain ⟨y3, R3, e3, k3⟩ := clr_run xs q (P0 + 2) 18 (P0 + 3) h.c18 (y2 18) y2 rfl
  have kk : forall r, Nat.beq r 6 = false -> Nat.beq r 17 = false -> Nat.beq r 18 = false -> y3 r = x r :=
    fun r r6 r17 r18 => by rw [k3 r r18, k2 r r17, k1 r r6]
  obtain ⟨y, R4, y19, y18, y0, k4⟩ := dup_run xs q (P0 + 3) 19 18 0 h.dp rfl rfl rfl T y3
    (by rw [kk 19 rfl rfl rfl]; exact a19) (by rw [kk 0 rfl rfl rfl]; exact a0)
  have ky : forall r, Nat.beq r 6 = false -> Nat.beq r 17 = false -> Nat.beq r 18 = false -> Nat.beq r 19 = false ->
      Nat.beq r 0 = false -> y r = x r := fun r r6 r17 r18 r19 r0 => by rw [k4 r r19 r18 r0, kk r r6 r17 r18]
  have kx : forall r, Nat.beq r 6 = false -> Nat.beq r 17 = false -> Nat.beq r 18 = false -> Nat.beq r 19 = false ->
      Nat.beq r 0 = false -> forall v, x r = v -> y r = v := fun r r6 r17 r18 r19 r0 v hv => by
    rw [ky r r6 r17 r18 r19 r0]; exact hv
  have R := iruns_seq xs q _ _ P0 (P0 + 3) _ x y3 y (iruns_seq xs q _ _ P0 (P0 + 2) (P0 + 3) x y2 y3
      (iruns_seq xs q _ _ P0 (P0 + 1) (P0 + 2) x y1 y2 R1 R2) R3) R4
  have eo : P0 + 3 + 7 = o := by rw [h.lo]
  rw [eo] at R
  have nc : forall c, notIn c clL = true -> forall m, m < 15 -> Nat.beq (nthN clL m) c = false :=
    fun c hc m hm => Found.Pnp928.notIn_nth c clL m hc hm
  refine ⟨_, y, by
      rw [k1 17 rfl, k2 18 rfl, k1 18 rfl]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ h6) (Nat.succ_le_succ h17))
        (Nat.succ_le_succ h18)) _, R, ⟨⟨?_, kx 1 rfl rfl rfl rfl rfl _ a1, kx 2 rfl rfl rfl rfl rfl _ a2, kx 3 rfl rfl rfl rfl rfl _ a3,
    kx 4 rfl rfl rfl rfl rfl _ a4, kx 5 rfl rfl rfl rfl rfl _ a5, kx 7 rfl rfl rfl rfl rfl _ a7,
    kx 8 rfl rfl rfl rfl rfl _ a8, kx 11 rfl rfl rfl rfl rfl _ a11, kx 12 rfl rfl rfl rfl rfl _ a12,
    kx 14 rfl rfl rfl rfl rfl _ a14, fun m hm => ?_, kx 13 rfl rfl rfl rfl rfl _ a13⟩,
    fun m hm => kx _ (nc 6 rfl m hm) (nc 17 rfl m hm) (nc 18 rfl m hm) (nc 19 rfl m hm) (nc 0 rfl m hm) _ (hC m hm)⟩,
    ?_, ?_, y19, y0, by rw [k4 6 rfl rfl rfl, k3 6 rfl, k2 6 rfl, e1], ?_⟩
  · rw [k4 6 rfl rfl rfl, k3 6 rfl, k2 6 rfl, e1]
    exact (Nat.zero_mul (w + 2)).symm
  · have fr := f20 6 rfl 5
    have f17 := f20 17 rfl 5
    have f18 := f20 18 rfl 5
    have f19 := f20 19 rfl 5
    have f0 := f20 0 rfl 5
    exact kx (cs20 m) (Found.Pnp831.beq_symm _ _ (fr m hm)) (Found.Pnp831.beq_symm _ _ (f17 m hm))
      (Found.Pnp831.beq_symm _ _ (f18 m hm)) (Found.Pnp831.beq_symm _ _ (f19 m hm))
      (Found.Pnp831.beq_symm _ _ (f0 m hm)) _ (az m hm)
  · rw [k4 17 rfl rfl rfl, k3 17 rfl]; exact e2
  · rw [y18, e3]; exact Found.Pnp785.app_nil' _
  · intro r hr
    have ne : forall c, c < 25 -> Nat.beq r c = false := fun c hc => ne_beq r c (fun e => by
      rw [e] at hr
      exact Nat.lt_irrefl c (Nat.lt_of_lt_of_le hc hr))
    exact ky r (ne 6 (Nat.le_of_ble_eq_true rfl)) (ne 17 (Nat.le_of_ble_eq_true rfl)) (ne 18 (Nat.le_of_ble_eq_true rfl))
      (ne 19 (Nat.le_of_ble_eq_true rfl)) (ne 0 (Nat.le_of_ble_eq_true rfl))

include h hkL hP hE hJ in
theorem reg_accB (t Sx : Nat) (x : Nat -> List Bool) (hU : UPre w T t x)
    (hC : forall m, m < 15 -> x (nthN clL m) = []) (h6 : (x 6).length <= Sx) (h17 : (x 17).length <= Sx)
    (h18 : (x 18).length <= Sx) (hSx : T * (cb + 2) + 1 + T <= Sx) (hcb : forall t' p1 ins p2 sP m, t' < T -> nthS xs kP = some (encP (p1 ++ ins :: p2) sP) ->
      (lg t').pc = p1.length -> w = (lg t').pc + m ->
      cCore S0 m (lg t').pc J p1 ins t + 15 * (S0 + cCore S0 m (lg t').pc J p1 ins t + 1) <= cb)
    (hf : (passE xsim (fun _ => []) lg ef t T).2 = true) :
    Exists fun N => Exists fun y => N <= (Sx + 1) + (Sx + 1) + (Sx + 1) + (7 * T + 2) + (T * (cb + 2) + 1) + 1 /\
      IRuns xs q N P0 x (Done + 1) y /\ UPre w T (t + 1) y /\ (forall m, m < 15 -> y (nthN clL m) = []) /\
      (y 6).length <= Sx /\ (y 17).length <= Sx /\ (y 18).length <= Sx /\ forall r, 24 < r -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, u1, s1, k1, b19, b0, z6, kh⟩ := reg_setupB xs q P0 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq
    Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h w T t Sx x hU hC h6 h17 h18
  obtain ⟨N2, y2, b2, R2, u2, _, ⟨c19, c0, ch⟩⟩ := Found.Pnp1031.upass_accB (xs := xs) (xsim := xsim) (q := q) (o := o) (Done := Done) (hB := h.bd) (hL := h.lp)
    (w := w) (lg := lg) (ef := ef) (T := T) (d0 := t) (x0 := fun _ => []) (hkL := hkL) (hP := hP) (Fm := FmR T y1)
    (S0 := S0) (J := J) (cb := cb) (hE := hE) (hJ := hJ) (hcb := hcb) (hFm := fmR_keep T y1) (x := y1) (hi := u1)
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
    fun m hm => kuh _ (Found.Pnp928.notIn_nth 13 clL m rfl hm) _ (cl m hm), ?_, ?_, ?_, ?_⟩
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

include h hkL hP hE hJ in
theorem reg_rejB (t Sx : Nat) (x : Nat -> List Bool) (hU : UPre w T t x)
    (hC : forall m, m < 15 -> x (nthN clL m) = []) (h6 : (x 6).length <= Sx) (h17 : (x 17).length <= Sx)
    (h18 : (x 18).length <= Sx) (hcb : forall t' p1 ins p2 sP m, t' < T -> nthS xs kP = some (encP (p1 ++ ins :: p2) sP) ->
      (lg t').pc = p1.length -> w = (lg t').pc + m ->
      cCore S0 m (lg t').pc J p1 ins t + 15 * (S0 + cCore S0 m (lg t').pc J p1 ins t + 1) <= cb)
    (hf : (passE xsim (fun _ => []) lg ef t T).2 = false) :
    Exists fun N => Exists fun y => N <= (Sx + 1) + (Sx + 1) + (Sx + 1) + (7 * T + 2) + (T * (cb + 2) + 1) /\
      IRuns xs q N P0 x bad y := by
  obtain ⟨N1, y1, b1, R1, u1, s1, k1, b19, b0, z6, kh⟩ := reg_setupB xs q P0 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq
    Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h w T t Sx x hU hC h6 h17 h18
  obtain ⟨N2, y2, b2, R2⟩ := Found.Pnp1031.upass_rejB (xs := xs) (xsim := xsim) (q := q) (o := o) (Done := Done) (hB := h.bd) (hL := h.lp)
    (w := w) (lg := lg) (ef := ef) (T := T) (d0 := t) (x0 := fun _ => []) (hkL := hkL) (hP := hP) (Fm := FmR T y1)
    (S0 := S0) (J := J) (cb := cb) (hE := hE) (hJ := hJ) (hcb := hcb) (hFm := fmR_keep T y1) (x := y1) (hi := u1)
    (hS := s1) (hF := ⟨b19, b0, fun _ _ => rfl⟩) (hk := k1) (hf := hf)
  exact ⟨_, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 P0 o bad x y1 y2 R1 R2⟩

end

end Found.Pnp1033

#print axioms Found.Pnp1033.len6
#print axioms Found.Pnp1033.reg_setupB
#print axioms Found.Pnp1033.reg_accB
#print axioms Found.Pnp1033.reg_rejB
