/-
  T330 piece 2423. found/Pnp2423 -- the two branches of the diagonal decider (cell 3, step (S0')).

  g_end: from the state of Pnp2422.g_front with end bit true and takeR z = some c, gP k pops 216, copies 193 -> 313,
  calls the scan relocated to 300 on enc z [] (Pnp69.call_run with Pnp2418.sc_ok), and writes the negation of the
  scan bit to 16; it reaches the end ENDG k within gEnd k z c more steps and 16 = [!scanB k (Z0 c) 0 (Ef B)].
  g_non: with end bit false it jumps to the universal verifier placed at U0 k, which runs on the registers below
  80 of the decider (Pnp2406.runs_local, inside_local and Pnp68.frag_runs) exactly as on the input register file of
  enc z w (Pnp2402.u_run); it reaches ENDG k within uBd k z w + 2 more steps with outBit 16 = uR k z w.
    * gEnd, rel_S, g_end, g_non.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2422
import lib.Semi

namespace Found.Pnp2423

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg run upd upd_same upd_other)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13 inpR_other)
open Found.Pnp67 (Rel)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2360 (dup_run app_nil2)
open Found.Pnp2377 (push_step)
open Found.Pnp2400 (uP uR)
open Found.Pnp2412 (Z0)
open Found.Pnp2413 (uBd)
open Found.Pnp2414 (scP)
open Found.Pnp2416 (scanB)
open Found.Pnp2417 (Ef Bv scB len_enc)
open Found.Pnp2421 (gP ENDG U0 S0 f_dup f_S f_U at_S g70 g71 g89 g90 g91 g92 g93 g94)

def gEnd (k : Nat) (z c : List Bool) : Nat :=
  1 + (10 * (2 * z.length + (0 + 1 + 1)) + 3) + 1 + scB k z [] c + 1 + 1 + 1 + 1

theorem rel_S (z : List Bool) (q y2 : Nat -> List Bool) (y313 : y2 313 = enc z [] ++ [])
    (hf : forall i, memN i [193, 313, 94, 95] = false -> Nat.beq i 216 = false -> y2 i = q i)
    (hhi : forall i, 300 <= i -> q i = []) : Rel 300 (inpR (enc z [])) y2 y2 := by
  refine And.intro (fun i => ?_) (fun _ _ => rfl)
  cases hb : Nat.beq i 13 with
  | true =>
    rw [Found.Pnp2406.beq_true i 13 hb, inpR_13]
    rw [app_nil2] at y313
    exact y313
  | false =>
    rw [inpR_other _ i hb]
    have g300 : 300 <= i + 300 := Nat.le_add_left 300 i
    have e313 : Nat.beq (i + 300) 313 = false := by
      show Nat.beq (i + 300) (13 + 300) = false
      rw [Found.Pnp56.beq_add_r]
      exact hb
    have m : memN (i + 300) [193, 313, 94, 95] = false := by
      show (Nat.beq (i + 300) 193 || (Nat.beq (i + 300) 313 || (Nat.beq (i + 300) 94 ||
        (Nat.beq (i + 300) 95 || false)))) = false
      rw [Found.Pnp2406.beq_gt _ 193 (Nat.lt_of_lt_of_le (Found.Pnp2367.ble_le 194 300 rfl) g300), e313,
        Found.Pnp2406.beq_gt _ 94 (Nat.lt_of_lt_of_le (Found.Pnp2367.ble_le 95 300 rfl) g300),
        Found.Pnp2406.beq_gt _ 95 (Nat.lt_of_lt_of_le (Found.Pnp2367.ble_le 96 300 rfl) g300)]
      rfl
    rw [hf _ m (Found.Pnp2406.beq_gt _ 216 (Nat.lt_of_lt_of_le (Found.Pnp2367.ble_le 217 300 rfl) g300))]
    exact hhi _ g300

theorem g_end (k : Nat) (z w c : List Bool) (hc : Found.Pnp2394.takeR z = some c) (M : Nat) (q : Nat -> List Bool)
    (hR : Runs (gP k) M 0 (inpR (enc z w)) 70 q) (h216 : Found.Owf4.outBit (q 216) = true)
    (q193 : q 193 = enc z []) (hlo : forall i, i < 200 -> memN i [13, 193] = false -> q i = [])
    (hhi : forall i, 300 <= i -> q i = []) :
    Exists fun M' => Exists fun q' => M' <= M + gEnd k z c /\ Runs (gP k) M' 0 (inpR (enc z w)) (ENDG k) q' /\
      q' 16 = [!scanB k (Z0 c) 0 (Ef (Bv k (Z0 c)))] := by
  cases e216 : q 216 with
  | nil =>
    rw [e216] at h216
    cases h216
  | cons b t =>
    cases b with
    | false =>
      rw [e216] at h216
      cases h216
    | true =>
      have R1 : Runs (gP k) (M + 1) 0 (inpR (enc z w)) 72 (upd q 216 t) :=
        Found.Pnp2345.pop_after (gP k) M 0 _ 70 q hR 216 71 71 72 (g70 k) true t e216
      have u94 : upd q 216 t 94 = [] := by rw [upd_other _ 216 94 _ rfl]; exact hlo 94 (Found.Pnp2367.ble_le 95 200 rfl) rfl
      have u95 : upd q 216 t 95 = [] := by rw [upd_other _ 216 95 _ rfl]; exact hlo 95 (Found.Pnp2367.ble_le 96 200 rfl) rfl
      obtain ⟨y2, r2, d193, d313, _, _, g2⟩ := dup_run (gP k) 72 193 313 94 95 (f_dup k) rfl rfl rfl rfl rfl rfl
        (upd q 216 t) u94 u95
      have R2 := runs_seq _ _ _ _ _ _ _ _ _ R1 r2
      have R3 := Found.Pnp2345.jmp_after (gP k) _ 0 _ 89 y2 R2 (S0 k) (g89 k)
      obtain ⟨NS, yS, bS, rS, inS, yS16⟩ := Found.Pnp2418.sc_ok k z [] c hc
      have v193 : upd q 216 t 193 = enc z [] := by rw [upd_other _ 216 193 _ rfl, q193]
      have v313 : upd q 216 t 313 = [] := by rw [upd_other _ 216 313 _ rfl]; exact hhi 313 (Found.Pnp2367.ble_le 300 313 rfl)
      have y313 : y2 313 = enc z [] ++ [] := by rw [d313, v193, v313]
      have hRel := rel_S z q y2 y313 (fun i m b => by rw [g2 i m, upd_other _ 216 i _ b]) hhi
      obtain ⟨z4, r4, z4hi, z4lo⟩ := Found.Pnp69.call_run (gP k) (S0 k) 300 (scP k) (f_S k) NS _ yS y2 y2 hRel rS inS
      have R4 := runs_seq _ _ _ _ _ _ _ _ _ R3 r4
      have R5 := Found.Pnp2345.jmp_after (gP k) _ 0 _ _ z4 R4 90 (at_S k)
      have v316 : z4 316 = [scanB k (Z0 c) 0 (Ef (Bv k (Z0 c)))] := by
        show z4 (16 + 300) = _
        rw [z4hi 16]
        exact yS16
      have v16 : z4 16 = [] := by
        rw [z4lo 16 (Found.Pnp2367.ble_le 17 300 rfl), g2 16 rfl, upd_other _ 216 16 _ rfl]
        exact hlo 16 (Found.Pnp2367.ble_le 17 200 rfl) rfl
      have bnd : forall X, X <= M + 1 + (10 * (upd q 216 t 193).length + 3) + 1 + NS + 1 + 1 + 1 + 1 ->
          X <= M + gEnd k z c := by
        intro X hX
        rw [v193, len_enc] at hX
        have e0 : ([] : List Bool).length = 0 := rfl
        rw [e0] at hX
        have e : M + 1 + (10 * (2 * z.length + (0 + 1 + 1)) + 3) + 1 + NS + 1 + 1 + 1 + 1 =
            M + (1 + (10 * (2 * z.length + (0 + 1 + 1)) + 3) + 1 + NS + 1 + 1 + 1 + 1) := by lib_nat
        rw [e] at hX
        refine Nat.le_trans hX (Nat.add_le_add_left ?_ M)
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_left bS _) 1) 1) 1) 1
      cases hs : scanB k (Z0 c) 0 (Ef (Bv k (Z0 c))) with
      | true =>
        rw [hs] at v316
        have R6 : Runs (gP k) _ 0 (inpR (enc z w)) 91 (upd z4 316 []) :=
          Found.Pnp2345.pop_after (gP k) _ 0 _ 90 z4 R5 316 93 93 91 (g90 k) true [] v316
        obtain ⟨z7, R7, e16, _⟩ := push_step (gP k) _ 0 _ 91 _ R6 16 false (g91 k)
        have R8 := Found.Pnp2345.jmp_after (gP k) _ 0 _ 92 z7 R7 (ENDG k) (g92 k)
        refine Exists.intro _ (Exists.intro z7 (And.intro (bnd _ (Nat.le_refl _)) (And.intro R8 ?_)))
        rw [e16, upd_other _ 316 16 _ rfl, v16]
        rfl
      | false =>
        rw [hs] at v316
        have R6 : Runs (gP k) _ 0 (inpR (enc z w)) 93 (upd z4 316 []) :=
          Found.Pnp2345.pop_after (gP k) _ 0 _ 90 z4 R5 316 93 93 91 (g90 k) false [] v316
        obtain ⟨z7, R7, e16, _⟩ := push_step (gP k) _ 0 _ 93 _ R6 16 true (g93 k)
        have R8 := Found.Pnp2345.jmp_after (gP k) _ 0 _ 94 z7 R7 (ENDG k) (g94 k)
        refine Exists.intro _ (Exists.intro z7 (And.intro (bnd _ (Nat.le_refl _)) (And.intro R8 ?_)))
        rw [e16, upd_other _ 316 16 _ rfl, v16]
        rfl

theorem g_non (k : Nat) (z w : List Bool) (M : Nat) (q : Nat -> List Bool)
    (hR : Runs (gP k) M 0 (inpR (enc z w)) 70 q) (h216 : Found.Owf4.outBit (q 216) = false)
    (q13 : q 13 = enc z w) (hlo : forall i, i < 200 -> memN i [13, 193] = false -> q i = []) :
    Exists fun M' => Exists fun q' => M' <= M + (1 + 1 + uBd k z w) /\
      Runs (gP k) M' 0 (inpR (enc z w)) (ENDG k) q' /\ Found.Owf4.outBit (q' 16) = uR k z w := by
  have st : Exists fun y1 : Nat -> List Bool => Runs (gP k) (M + 1) 0 (inpR (enc z w)) 71 y1 /\
      (forall i, i < 80 -> y1 i = q i) := by
    cases e216 : q 216 with
    | nil =>
      exact ⟨q, runs_seq _ _ _ _ _ _ _ _ _ hR (Found.Pnp70.run1_pop_nil (gP k) 70 216 71 71 72 (g70 k) q e216),
        fun _ _ => rfl⟩
    | cons b t =>
      cases b with
      | true =>
        rw [e216] at h216
        cases h216
      | false =>
        refine ⟨upd q 216 t, Found.Pnp2345.pop_after (gP k) M 0 _ 70 q hR 216 71 71 72 (g70 k) false t e216, ?_⟩
        intro i hi
        exact upd_other _ 216 i _ (Found.Pnp2415.beq_lt' i 216 (Nat.lt_trans hi (Found.Pnp2367.ble_le 81 216 rfl)))
  obtain ⟨y1, R1, f1⟩ := st
  have R2 := Found.Pnp2345.jmp_after (gP k) _ 0 _ 71 y1 R1 (U0 k) (g71 k)
  obtain ⟨NU, xf, rU, oU, bU⟩ := Found.Pnp2402.u_run k z w
  obtain ⟨N', hN', rU', hin⟩ := Found.Pnp2404.u_inside k NU _ xf rU
  have ha : Found.Pnp2406.AgreeLt 80 (inpR (enc z w)) y1 := by
    intro i hi
    rw [f1 i hi]
    cases hb : Nat.beq i 13 with
    | true =>
      rw [Found.Pnp2406.beq_true i 13 hb, inpR_13, q13]
    | false =>
      rw [inpR_other _ i hb]
      refine (hlo i (Nat.lt_trans hi (Found.Pnp2367.ble_le 81 200 rfl)) ?_).symm
      show (Nat.beq i 13 || (Nat.beq i 193 || false)) = false
      rw [hb, Found.Pnp2415.beq_lt' i 193 (Nat.lt_trans hi (Found.Pnp2367.ble_le 81 193 rfl))]
      rfl
  have L := Found.Pnp2406.runs_local 80 (uP k) (Found.Pnp2407.u_regs k) N' 0 (uP k).length _ xf y1 rU' ha
  have hinL := Found.Pnp2406.inside_local 80 (uP k) (Found.Pnp2407.u_regs k) N' _ y1 ha hin
  have R3 := Found.Pnp68.frag_runs (gP k) (U0 k) (uP k) (f_U k) N' y1 _ L.1 hinL
  have R4 := runs_seq _ _ _ _ _ _ _ _ _ R2 R3
  refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro R4 ?_)))
  · have e : M + 1 + 1 + N' <= M + 1 + 1 + uBd k z w := Nat.add_le_add_left (Nat.le_trans hN' bU) _
    have e2 : M + 1 + 1 + uBd k z w = M + (1 + 1 + uBd k z w) := by lib_nat
    rw [e2] at e
    exact e
  · rw [← L.2.1 16 (Found.Pnp2367.ble_le 17 80 rfl)]
    exact oU

end Found.Pnp2423

#print axioms Found.Pnp2423.rel_S
#print axioms Found.Pnp2423.g_end
#print axioms Found.Pnp2423.g_non
