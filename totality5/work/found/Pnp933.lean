/-
  T330 piece 933. found/Pnp933 -- one register of the universal verifier (route (a)-2, route R1:
  the body of the outer loop over registers of Pnp907; it resets the log position, the stack and the
  record counter, copies T into the counter, runs the register pass of Pnp931 for register d0 = t
  and moves the register number on).

  UPre w T t x: the registers of UInv except the log position, R = 13 holding t ones, 19 holding T
  ones, 0 empty. RegBodyAt: clear 6, 17, 18 at P0, copy 19 into 18 at P0 + 3 (spare 0), the record
  loop of Pnp931 at P0 + 10, and one push of a one on 13 at Done. With empty initial registers,
  from UPre t the run reaches Done + 1 with UPre (t + 1) and every register outside 0..24 kept when
  the flag of register t is true (reg_acc), and reaches bad when it is false (reg_rej).
    * UPre, RegBodyAt, FmR; fresh_hi, reg_setup, fmR_keep, reg_acc, reg_rej.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp931

namespace Found.Pnp933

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

def UPre (w T t : Nat) (x : Nat -> List Bool) : Prop :=
  x 1 = [] /\ x 2 = trs w /\ x 3 = [] /\ x 4 = [] /\ x 5 = [] /\ x 7 = [] /\ x 8 = [] /\ x 11 = [] /\ x 12 = [] /\
    x 14 = [] /\ (forall m, m < 5 -> x (cs20 m) = []) /\ x 13 = trs t /\ x 19 = trs T /\ x 0 = []

structure RegBodyAt (q : List IIns) (P0 o kL kP f Z O0 F T1 eF eT X : Nat)
    (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done : Nat) :
    Prop where
  c6 : ClrAt q P0 6 (P0 + 1)
  c17 : ClrAt q (P0 + 1) 17 (P0 + 2)
  c18 : ClrAt q (P0 + 2) 18 (P0 + 3)
  dp : DupAt q (P0 + 3) 19 18 0
  lo : o = P0 + 10
  bd : BodyAt q (o + 1) kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N
  lp : RecLoop q o 18 Done (ok + 15)
  ps : inthI q Done = some (.base (.push 13 true))

/-- Registers from 25 on avoid the fields. -/
theorem fresh_hi (r : Nat) (h : 24 < r) : Fresh cs20 r 5 := fun m hm => ne_beq r (20 + m) (fun e => by
  rw [e] at h
  have h2 : 20 + m < 25 := Nat.add_lt_add_left hm 20
  exact Nat.lt_irrefl (20 + m) (Nat.lt_of_lt_of_le h2 h))

section
variable (xs xsim : List (List Bool)) (q : List IIns) (P0 o kL kP f Z O0 F T1 eF eT X : Nat)
  (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done : Nat)
  (h : RegBodyAt q P0 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done)
  (w : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (T : Nat)
  (hkL : nthS xs kL = some (encLog w lg T)) (hP : PcOk xs xsim kP ku0 ku1 ku2 kuN w lg ef T)

include h in
theorem reg_setup (t : Nat) (x : Nat -> List Bool) (hU : UPre w T t x) :
    Exists fun N => Exists fun y => IRuns xs q N P0 x o y /\ UInv w t 0 y /\ y 17 = [] /\ y 18 = trs T /\
      y 19 = trs T /\ y 0 = [] /\ forall r, 24 < r -> y r = x r := by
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
  refine ⟨_, y, R, ⟨?_, kx 1 rfl rfl rfl rfl rfl _ a1, kx 2 rfl rfl rfl rfl rfl _ a2, kx 3 rfl rfl rfl rfl rfl _ a3,
    kx 4 rfl rfl rfl rfl rfl _ a4, kx 5 rfl rfl rfl rfl rfl _ a5, kx 7 rfl rfl rfl rfl rfl _ a7,
    kx 8 rfl rfl rfl rfl rfl _ a8, kx 11 rfl rfl rfl rfl rfl _ a11, kx 12 rfl rfl rfl rfl rfl _ a12,
    kx 14 rfl rfl rfl rfl rfl _ a14, fun m hm => ?_, kx 13 rfl rfl rfl rfl rfl _ a13⟩, ?_, ?_, y19, y0, ?_⟩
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

/-- The frame kept by the register pass: 19, 0 and every register from 25 on. -/
def FmR (T : Nat) (x0 : Nat -> List Bool) (x : Nat -> List Bool) : Prop :=
  x 19 = trs T /\ x 0 = [] /\ forall r, 24 < r -> x r = x0 r

theorem fmR_keep (T : Nat) (x0 : Nat -> List Bool) : forall x x', FmR T x0 x ->
    (forall r, Avoid r [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] -> Fresh cs20 r 5 -> x' r = x r) ->
    FmR T x0 x' := fun x x' hF hk => by
  obtain ⟨b19, b0, bh⟩ := hF
  refine ⟨by rw [hk 19 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩
    (f20 19 rfl 5)]; exact b19,
    by rw [hk 0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩
    (f20 0 rfl 5)]; exact b0, fun r hr => ?_⟩
  have ne : forall c, c < 25 -> Nat.beq r c = false := fun c hc => ne_beq r c (fun e => by
    rw [e] at hr
    exact Nat.lt_irrefl c (Nat.lt_of_lt_of_le hc hr))
  have l : forall c, Nat.ble (c + 1) 25 = true -> c < 25 := fun c hc => Nat.le_of_ble_eq_true hc
  rw [hk r ⟨ne 1 (l 1 rfl), ne 2 (l 2 rfl), ne 3 (l 3 rfl), ne 4 (l 4 rfl), ne 5 (l 5 rfl), ne 6 (l 6 rfl),
    ne 7 (l 7 rfl), ne 8 (l 8 rfl), ne 9 (l 9 rfl), ne 10 (l 10 rfl), ne 11 (l 11 rfl), ne 12 (l 12 rfl),
    ne 13 (l 13 rfl), ne 14 (l 14 rfl), ne 15 (l 15 rfl), ne 16 (l 16 rfl), ne 17 (l 17 rfl), ne 18 (l 18 rfl),
    True.intro⟩ (fresh_hi r hr)]
  exact bh r hr

include h hkL hP in
theorem reg_acc (t : Nat) (x : Nat -> List Bool) (hU : UPre w T t x)
    (hf : (passE xsim (fun _ => []) lg ef t T).2 = true) :
    Exists fun N => Exists fun y => IRuns xs q N P0 x (Done + 1) y /\ UPre w T (t + 1) y /\
      forall r, 24 < r -> y r = x r := by
  obtain ⟨N1, y1, R1, u1, s1, k1, b19, b0, kh⟩ := reg_setup xs q P0 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr
    A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h w T t x hU
  obtain ⟨N2, y2, R2, u2, _, ⟨c19, c0, ch⟩⟩ := upass_acc xs xsim q o Done kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr
    A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N h.bd h.lp w lg ef T t
    (fun _ => []) hkL hP (FmR T y1) (fmR_keep T y1) y1 u1 s1 ⟨b19, b0, fun _ _ => rfl⟩ k1 hf
  have R3 := irun1_push xs q Done 13 true h.ps y2
  obtain ⟨_, a1, a2, a3, a4, a5, a7, a8, a11, a12, a14, az, a13⟩ := u2
  have kuh : forall r, Nat.beq r 13 = false -> forall v, y2 r = v -> upd y2 13 (true :: y2 13) r = v :=
    fun r hr v hv => by rw [upd_other y2 13 r _ hr]; exact hv
  refine ⟨_, _, iruns_seq xs q _ 1 P0 Done (Done + 1) x y2 _ (iruns_seq xs q N1 N2 P0 o Done x y1 y2 R1 R2) R3,
    ⟨kuh 1 rfl _ a1, kuh 2 rfl _ a2, kuh 3 rfl _ a3, kuh 4 rfl _ a4, kuh 5 rfl _ a5, kuh 7 rfl _ a7, kuh 8 rfl _ a8,
      kuh 11 rfl _ a11, kuh 12 rfl _ a12, kuh 14 rfl _ a14, fun m hm => ?_, ?_, kuh 19 rfl _ c19, kuh 0 rfl _ c0⟩, ?_⟩
  · exact kuh (cs20 m) (Found.Pnp831.beq_symm _ _ (f20 13 rfl 5 m hm)) _ (az m hm)
  · rw [upd_same, a13]; rfl
  · intro r hr
    have ne : Nat.beq r 13 = false := ne_beq r 13 (fun e => by
      rw [e] at hr
      exact Nat.lt_irrefl 13 (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hr))
    rw [upd_other y2 13 r _ ne, ch r hr]
    exact kh r hr

include h hkL hP in
theorem reg_rej (t : Nat) (x : Nat -> List Bool) (hU : UPre w T t x)
    (hf : (passE xsim (fun _ => []) lg ef t T).2 = false) :
    Exists fun N => Exists fun y => IRuns xs q N P0 x bad y := by
  obtain ⟨N1, y1, R1, u1, s1, k1, b19, b0, _⟩ := reg_setup xs q P0 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr
    A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h w T t x hU
  obtain ⟨N2, y2, R2⟩ := upass_rej xs xsim q o Done kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr
    A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N h.bd h.lp w lg ef T t
    (fun _ => []) hkL hP (FmR T y1) (fmR_keep T y1) y1 u1 s1 ⟨b19, b0, fun _ _ => rfl⟩ k1 hf
  exact ⟨_, y2, iruns_seq xs q N1 N2 P0 o bad x y1 y2 R1 R2⟩

end

end Found.Pnp933

#print axioms Found.Pnp933.fresh_hi
#print axioms Found.Pnp933.reg_setup
#print axioms Found.Pnp933.fmR_keep
#print axioms Found.Pnp933.reg_acc
#print axioms Found.Pnp933.reg_rej
