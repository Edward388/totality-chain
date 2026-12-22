/-
  T330 piece 2430. found/Pnp2430 -- the run of the bounded-witness verifier (cell 3, step (S0')).

  h_dup: hP a j c D (Pnp2429) first copies the input to SD D + 13 and then stands in the relation Rel (SD D) of the
  relocated length check, with every register below SD D as in the input register file. h_mid: after the relocated
  check (Pnp2428.wq_ok, Pnp69.call_run) the decider is at the branch with the flag SD D + 90 satisfying FlagOk and the
  registers below SD D unchanged. h_long: a witness longer than a |x|^j + c is rejected (16 = [false]). h_short: for
  a short witness, if D runs on enc x w to its end within N steps and inside its program, hP runs to its end with the
  same register 16 (clamped D, Pnp289.clamp_runs, run on the registers below SD D, Pnp2406.runs_local).
    * sd_ge, lt16, h_dup, h_mid, h_long, h_short.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2429
import lib.Semi

namespace Found.Pnp2430

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg upd upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13 inpR_other)
open Found.Pnp67 (Rel)
open Found.Pnp68 (Inside)
open Found.Pnp289 (clampP)
open Found.Pnp2346 (memN)
open Found.Pnp2406 (beq_gt beq_true)
open Found.Pnp2415 (beq_lt')
open Found.Pnp2427 (wq wq_len)
open Found.Pnp2428 (wqB FlagOk wq_ok)
open Found.Pnp2429 (SD hq hs hE hP h_len hf_dup hf_wq hf_D at_h0 at_h1 at_h2)

theorem sd_ge (D : List Ins) : 100 <= SD D := Nat.le_add_left 100 _

theorem lt16 (D : List Ins) : 16 < SD D := Nat.lt_of_lt_of_le (Found.Pnp2367.ble_le 17 100 rfl) (sd_ge D)

theorem h_dup (a j c : Nat) (D : List Ins) (x w : List Bool) :
    Exists fun y => Runs (hP a j c D) (10 * (enc x w).length + 3) 0 (inpR (enc x w)) 17 y /\
      Rel (SD D) (inpR (enc x w)) y y /\ (forall i, i < SD D -> y i = inpR (enc x w) i) := by
  have g13 : 13 < SD D := Nat.lt_of_lt_of_le (Found.Pnp2367.ble_le 14 100 rfl) (sd_ge D)
  have b1 : Nat.beq 13 (SD D + 13) = false := beq_lt' 13 _ (Nat.lt_of_lt_of_le g13 (Nat.le_add_right _ _))
  have b2 : Nat.beq 13 (SD D + 94) = false := beq_lt' 13 _ (Nat.lt_of_lt_of_le g13 (Nat.le_add_right _ _))
  have b3 : Nat.beq 13 (SD D + 95) = false := beq_lt' 13 _ (Nat.lt_of_lt_of_le g13 (Nat.le_add_right _ _))
  have b4 : Nat.beq (SD D + 13) (SD D + 94) = false := by
    rw [Nat.add_comm (SD D) 13, Nat.add_comm (SD D) 94, Found.Pnp56.beq_add_r]
    rfl
  have b5 : Nat.beq (SD D + 13) (SD D + 95) = false := by
    rw [Nat.add_comm (SD D) 13, Nat.add_comm (SD D) 95, Found.Pnp56.beq_add_r]
    rfl
  have b6 : Nat.beq (SD D + 94) (SD D + 95) = false := by
    rw [Nat.add_comm (SD D) 94, Nat.add_comm (SD D) 95, Found.Pnp56.beq_add_r]
    rfl
  have hi : forall k, Nat.beq (SD D + k) 13 = false := fun k =>
    beq_gt _ 13 (Nat.lt_of_lt_of_le g13 (Nat.le_add_right _ _))
  obtain ⟨y, r, yA, yB, yT1, yT2, fr⟩ := Found.Pnp2360.dup_run (hP a j c D) 0 13 (SD D + 13) (SD D + 94) (SD D + 95)
    (hf_dup a j c D) b1 b2 b3 b4 b5 b6 (inpR (enc x w)) (inpR_other _ _ (hi 94)) (inpR_other _ _ (hi 95))
  rw [inpR_13] at r
  refine ⟨y, r, ⟨fun i => ?_, fun _ _ => rfl⟩, fun i hlt => ?_⟩
  · cases hb : Nat.beq i 13 with
    | true =>
      rw [beq_true i 13 hb, Nat.add_comm 13 (SD D), yB, inpR_13, inpR_other _ _ (hi 13), Found.Pnp2360.app_nil2]
    | false =>
      rw [inpR_other _ i hb]
      cases h94 : Nat.beq i 94 with
      | true =>
        rw [beq_true i 94 h94, Nat.add_comm 94 (SD D)]
        exact yT1
      | false =>
        cases h95 : Nat.beq i 95 with
        | true =>
          rw [beq_true i 95 h95, Nat.add_comm 95 (SD D)]
          exact yT2
        | false =>
          have l13 : 13 < i + SD D := Nat.lt_of_lt_of_le g13 (Nat.le_add_left _ _)
          have m : memN (i + SD D) [13, SD D + 13, SD D + 94, SD D + 95] = false := by
            show (Nat.beq (i + SD D) 13 || (Nat.beq (i + SD D) (SD D + 13) || (Nat.beq (i + SD D) (SD D + 94) ||
              (Nat.beq (i + SD D) (SD D + 95) || false)))) = false
            rw [beq_gt _ 13 l13, Nat.add_comm (SD D) 13, Nat.add_comm (SD D) 94, Nat.add_comm (SD D) 95,
              Found.Pnp56.beq_add_r, Found.Pnp56.beq_add_r, Found.Pnp56.beq_add_r, hb, h94, h95]
            rfl
          rw [fr _ m]
          exact inpR_other _ _ (beq_gt _ 13 l13)
  · cases hb : Nat.beq i 13 with
    | true =>
      rw [beq_true i 13 hb]
      exact yA
    | false =>
      apply fr
      show (Nat.beq i 13 || (Nat.beq i (SD D + 13) || (Nat.beq i (SD D + 94) || (Nat.beq i (SD D + 95) || false)))) = false
      rw [hb, beq_lt' i _ (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)),
        beq_lt' i _ (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)),
        beq_lt' i _ (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _))]
      rfl

theorem h_mid (a j c : Nat) (D : List Ins) (x w : List Bool) :
    Exists fun M => Exists fun z => M <= 10 * (enc x w).length + 3 + wqB a j c x.length w.length /\
      Runs (hP a j c D) M 0 (inpR (enc x w)) (hq a j c) z /\ FlagOk a j c x w (z (SD D + 90)) /\
      (forall i, i < SD D -> z i = inpR (enc x w) i) := by
  obtain ⟨y, r1, rel, lo⟩ := h_dup a j c D x w
  obtain ⟨Mw, zf, bw, rw', inw, fl⟩ := wq_ok a j c x w
  obtain ⟨z, r2, zhi, zlo⟩ := Found.Pnp69.call_run (hP a j c D) 17 (SD D) (wq a j c) (hf_wq a j c D) Mw
    (inpR (enc x w)) zf y y rel rw' inw
  have R := runs_seq _ _ _ _ _ _ _ _ _ r1 r2
  rw [wq_len] at R
  refine ⟨_, z, Nat.add_le_add_left bw _, R, ?_, fun i hi => (zlo i hi).trans (lo i hi)⟩
  rw [Nat.add_comm (SD D) 90, zhi 90]
  exact fl

theorem h_long (a j c : Nat) (D : List Ins) (x w : List Bool)
    (hb : Nat.ble w.length (a * x.length ^ j + c) = false) :
    Exists fun M => Exists fun z => M <= 10 * (enc x w).length + 3 + wqB a j c x.length w.length + 1 + 1 + 1 /\
      Runs (hP a j c D) M 0 (inpR (enc x w)) (hP a j c D).length z /\ z 16 = [false] := by
  obtain ⟨M, z, b, R, fl, lo⟩ := h_mid a j c D x w
  obtain ⟨t, ht⟩ := fl.2 hb
  have R1 := Found.Pnp2345.pop_after _ M 0 _ _ z R _ _ _ _ (at_h0 a j c D) true t ht
  have R2 := Found.Pnp2345.push_after _ _ 0 _ _ _ R1 16 false (at_h1 a j c D)
  have R3 := Found.Pnp2345.jmp_after _ _ 0 _ _ _ R2 _ (at_h2 a j c D)
  rw [← h_len] at R3
  refine ⟨_, _, Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right b 1) 1) 1, R3, ?_⟩
  rw [upd_same, upd_other _ (SD D + 90) 16 _ (beq_lt' 16 _ (Nat.lt_of_lt_of_le (lt16 D) (Nat.le_add_right _ _))),
    lo 16 (lt16 D), inpR_other _ 16 rfl]

theorem h_short (a j c : Nat) (D : List Ins) (x w : List Bool)
    (hb : Nat.ble w.length (a * x.length ^ j + c) = true) (N : Nat) (yD : Nat -> List Bool)
    (hr : Runs D N 0 (inpR (enc x w)) D.length yD) (hin : Inside D N (Cfg.mk 0 (inpR (enc x w)))) :
    Exists fun M => Exists fun z => M <= 10 * (enc x w).length + 3 + wqB a j c x.length w.length + 1 + N /\
      Runs (hP a j c D) M 0 (inpR (enc x w)) (hP a j c D).length z /\ z 16 = yD 16 := by
  obtain ⟨M, z, b, R, fl, lo⟩ := h_mid a j c D x w
  have R1 := runs_seq _ _ _ _ _ _ _ _ _ R (Found.Pnp70.run1_pop_nil _ _ _ _ _ _ (at_h0 a j c D) z (fl.1 hb))
  have hc := Found.Pnp289.clamp_runs D N _ _ hr hin
  have hci := Found.Pnp289.clamp_inside D N _ _ hr hin
  have hreg : Found.Pnp2406.regsLt (SD D) (clampP D.length D) = true := by
    rw [Found.Pnp2429.regs_clamp]
    exact Found.Pnp2421.regs_mono _ _ (Nat.le_add_right _ _) D (Found.Pnp2429.regs_regB D)
  have ha : Found.Pnp2406.AgreeLt (SD D) (inpR (enc x w)) z := fun i hi => (lo i hi).symm
  have L := Found.Pnp2406.runs_local (SD D) _ hreg N 0 _ _ _ _ hc ha
  have hinL := Found.Pnp2406.inside_local (SD D) _ hreg N _ z ha hci
  have R2 := Found.Pnp68.frag_runs (hP a j c D) (hs a j c) _ (hf_D a j c D) N z _ L.1 hinL
  have R3 := runs_seq _ _ _ _ _ _ _ _ _ R1 R2
  have e : hs a j c + (clampP D.length D).length = (hP a j c D).length := by
    have ecl : (clampP D.length D).length = D.length := Found.Pnp289.len_map _ D
    rw [h_len, ecl]
    rfl
  rw [e] at R3
  refine ⟨_, _, Nat.add_le_add_right (Nat.add_le_add_right b 1) N, R3, ?_⟩
  exact (L.2.1 16 (lt16 D)).symm

end Found.Pnp2430

#print axioms Found.Pnp2430.sd_ge
#print axioms Found.Pnp2430.lt16
#print axioms Found.Pnp2430.h_dup
#print axioms Found.Pnp2430.h_mid
#print axioms Found.Pnp2430.h_long
#print axioms Found.Pnp2430.h_short
