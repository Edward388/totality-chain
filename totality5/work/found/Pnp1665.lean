/-
  T330 piece 1665. found/Pnp1665 -- the second skip check for a source two segments below (route
  (a)-2, PNP_MAP note 91 progress 313): when the window reaches the next segment, its last toucher may
  start two segments below the window (one block pushing across a segment border), so its high chunk
  hi1 is one less than the high chunk h0 of the window and the skip into its list is 2 * 2^s. skA says:
  the claim flag is on, h0 = hi1 + 1 (incB, Pnp1371) and the skip field is 2^(s+1) with zero padding
  (pwzB with one more low bit, Pnp1403). SkAAt checks it on the registers of Sk1Z (Pnp1409): copy and
  pop the flag, copy the two high chunks and compare them (IncAt), copy low and push one more bit, copy
  the skip field and compare it with the power (PowZAt). skA_run: from empty work registers R + 6 ..
  R + 13 it ends at bsel (skA ...) Y Nn, keeping every register below R + 6 or from R + 14 on.

  skA, SkAAt; skA_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1409
import found.Pnp1371
import found.Pnp1403

namespace Found.Pnp1665

set_option autoImplicit false

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_push)
open Found.Pnp70 (bsel)
open Found.Pnp1294 (CopyAt)
open Found.Pnp1393 (nR nR' cp_run)
open Found.Pnp1398 (owz)
open Found.Pnp1371 (incB IncAt inc_run)
open Found.Pnp1403 (pwzB PowZAt powz_run)

/-- The second skip check for a source two segments below. -/
def skA : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool
  | true :: _, h0, hi, low, kb => incB hi h0 && pwzB (false :: low) kb
  | false :: _, _, _, _, _ => false
  | [], _, _, _, _ => false

structure SkAAt (q : List IIns) (o R a1 a2 a3 a4 a5 a6 a7 Y Nn : Nat) : Prop where
  c1 : CopyAt q o (R + 0) (R + 6) (R + 7) a1
  p1 : inthI q a1 = some (.base (.pop (R + 6) Nn Nn a2))
  c2 : CopyAt q a2 (R + 3) (R + 8) (R + 7) a3
  c3 : CopyAt q a3 (R + 2) (R + 9) (R + 7) a4
  ic : IncAt q a4 (R + 8) (R + 9) a5 Nn
  c4 : CopyAt q a5 (R + 4) (R + 10) (R + 7) a6
  ps : inthI q a6 = some (.base (.push (R + 10) false))
  c5 : CopyAt q (a6 + 1) (R + 5) (R + 11) (R + 7) a7
  pz : PowZAt q a7 (R + 10) (R + 11) Y Nn

/-- Keeping the registers outside the work registers. -/
def Kp (R : Nat) (x y : Nat -> List Bool) : Prop := forall i, (i < R + 6 \/ R + 14 <= i) -> y i = x i

theorem kp_tr (R : Nat) (x y z : Nat -> List Bool) (a : Kp R x y) (b : Kp R y z) : Kp R x z :=
  fun i h => (b i h).trans (a i h)

theorem kp_two (R j k : Nat) (x y : Nat -> List Bool) (hj : Nat.ble 6 j = true) (hj' : Nat.ble (j + 1) 14 = true)
    (hk : Nat.ble 6 k = true) (hk' : Nat.ble (k + 1) 14 = true)
    (h : forall i, Nat.beq i (R + j) = false -> Nat.beq i (R + k) = false -> y i = x i) : Kp R x y :=
  fun i hi => h i (owz R i j hj hj' hi) (owz R i k hk hk' hi)

theorem kp_one (R j : Nat) (x y : Nat -> List Bool) (hj : Nat.ble 6 j = true) (hj' : Nat.ble (j + 1) 14 = true)
    (h : forall i, Nat.beq i (R + j) = false -> y i = x i) : Kp R x y :=
  fun i hi => h i (owz R i j hj hj' hi)

theorem skA_run (xs : List (List Bool)) (q : List IIns) (o R a1 a2 a3 a4 a5 a6 a7 Y Nn : Nat)
    (he : SkAAt q o R a1 a2 a3 a4 a5 a6 a7 Y Nn) (fl h0 hi low kb : List Bool) (x : Nat -> List Bool)
    (e0 : x (R + 0) = fl) (e2 : x (R + 2) = h0) (e3 : x (R + 3) = hi) (e4 : x (R + 4) = low) (e5 : x (R + 5) = kb)
    (hz : forall k, Nat.ble 6 k = true -> Nat.ble (k + 1) 14 = true -> x (R + k) = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (bsel (skA fl h0 hi low kb) Y Nn) y /\ Kp R x y := by
  obtain ⟨N1, y1, _, R1, f6, t7, k1⟩ := cp_run xs q o (R + 0) (R + 6) (R + 7) a1 he.c1
    (nR R 0 7 rfl) (nR R 6 7 rfl) (nR R 0 6 rfl) (nR' R 6 0 rfl) (nR' R 7 0 rfl) fl x e0 (hz 6 rfl rfl) (hz 7 rfl rfl)
  have K1 : Kp R x y1 := kp_two R 6 7 x y1 rfl rfl rfl rfl k1
  have v1 : forall j, Nat.beq (R + j) (R + 6) = false -> Nat.beq (R + j) (R + 7) = false -> y1 (R + j) = x (R + j) :=
    fun j a b => k1 _ a b
  cases fl with
  | nil =>
    have s := irun1_pop_nil xs q a1 (R + 6) Nn Nn a2 he.p1 y1 f6
    exact ⟨N1 + 1, y1, iruns_seq xs q _ _ _ _ _ _ _ _ R1 s, K1⟩
  | cons f r =>
    have s := irun1_pop_cons xs q a1 (R + 6) Nn Nn a2 he.p1 y1 f r f6
    have K2 : Kp R x (upd y1 (R + 6) r) := kp_tr R x y1 _ K1 (kp_one R 6 y1 _ rfl rfl (fun i h => upd_other y1 (R + 6) i r h))
    cases f with
    | false => exact ⟨N1 + 1, _, iruns_seq xs q _ _ _ _ _ _ _ _ R1 s, K2⟩
    | true =>
      have w2 : forall j, Nat.beq (R + j) (R + 6) = false -> Nat.beq (R + j) (R + 7) = false ->
          upd y1 (R + 6) r (R + j) = x (R + j) := fun j a b => (upd_other y1 (R + 6) _ r a).trans (v1 j a b)
      obtain ⟨N3, y3, _, R3, f8, t3, k3⟩ := cp_run xs q a2 (R + 3) (R + 8) (R + 7) a3 he.c2
        (nR R 3 7 rfl) (nR' R 8 7 rfl) (nR R 3 8 rfl) (nR' R 8 3 rfl) (nR' R 7 3 rfl) hi _
        ((w2 3 (nR R 3 6 rfl) (nR R 3 7 rfl)).trans e3) ((w2 8 (nR' R 8 6 rfl) (nR' R 8 7 rfl)).trans (hz 8 rfl rfl))
        ((upd_other y1 (R + 6) _ r (nR' R 7 6 rfl)).trans t7)
      have K3 : Kp R x y3 := kp_tr R x _ y3 K2 (kp_two R 8 7 _ y3 rfl rfl rfl rfl k3)
      have w3 : forall j, Nat.beq (R + j) (R + 6) = false -> Nat.beq (R + j) (R + 7) = false ->
          Nat.beq (R + j) (R + 8) = false -> y3 (R + j) = x (R + j) := fun j a b c => (k3 _ c b).trans (w2 j a b)
      obtain ⟨N4, y4, _, R4, f9, t4, k4⟩ := cp_run xs q a3 (R + 2) (R + 9) (R + 7) a4 he.c3
        (nR R 2 7 rfl) (nR' R 9 7 rfl) (nR R 2 9 rfl) (nR' R 9 2 rfl) (nR' R 7 2 rfl) h0 _
        ((w3 2 (nR R 2 6 rfl) (nR R 2 7 rfl) (nR R 2 8 rfl)).trans e2)
        ((w3 9 (nR' R 9 6 rfl) (nR' R 9 7 rfl) (nR' R 9 8 rfl)).trans (hz 9 rfl rfl)) t3
      have K4 : Kp R x y4 := kp_tr R x _ y4 K3 (kp_two R 9 7 _ y4 rfl rfl rfl rfl k4)
      have g8 : y4 (R + 8) = hi := (k4 _ (nR R 8 9 rfl) (nR' R 8 7 rfl)).trans f8
      obtain ⟨N5, y5, _, R5, _, k5⟩ := inc_run xs q a4 (R + 8) (R + 9) a5 Nn he.ic (nR R 8 9 rfl) hi h0 y4 g8 f9
      have K5 : Kp R x y5 := kp_tr R x _ y5 K4 (kp_two R 8 9 _ y5 rfl rfl rfl rfl k5)
      cases hI : incB hi h0 with
      | false =>
        rw [hI] at R5
        refine ⟨N1 + (1 + (N3 + (N4 + N5))), y5, ?_, K5⟩
        rw [show skA (true :: r) h0 hi low kb = false by show (incB hi h0 && _) = false; rw [hI]; rfl]
        exact iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ s (iruns_seq xs q _ _ _ _ _ _ _ _ R3
          (iruns_seq xs q _ _ _ _ _ _ _ _ R4 R5)))
      | true =>
        rw [hI] at R5
        have w5 : forall j, Nat.beq (R + j) (R + 6) = false -> Nat.beq (R + j) (R + 7) = false ->
            Nat.beq (R + j) (R + 8) = false -> Nat.beq (R + j) (R + 9) = false -> y5 (R + j) = x (R + j) :=
          fun j a b c d => (k5 _ c d).trans ((k4 _ d b).trans (w3 j a b c))
        have t5 : y5 (R + 7) = [] := (k5 _ (nR R 7 8 rfl) (nR R 7 9 rfl)).trans t4
        obtain ⟨N6, y6, _, R6, f10, t6, k6⟩ := cp_run xs q a5 (R + 4) (R + 10) (R + 7) a6 he.c4
          (nR R 4 7 rfl) (nR' R 10 7 rfl) (nR R 4 10 rfl) (nR' R 10 4 rfl) (nR' R 7 4 rfl) low _
          ((w5 4 (nR R 4 6 rfl) (nR R 4 7 rfl) (nR R 4 8 rfl) (nR R 4 9 rfl)).trans e4)
          ((w5 10 (nR' R 10 6 rfl) (nR' R 10 7 rfl) (nR' R 10 8 rfl) (nR' R 10 9 rfl)).trans (hz 10 rfl rfl)) t5
        have K6 : Kp R x y6 := kp_tr R x _ y6 K5 (kp_two R 10 7 _ y6 rfl rfl rfl rfl k6)
        have sp := irun1_push xs q a6 (R + 10) false he.ps y6
        have K7 : Kp R x (upd y6 (R + 10) (false :: y6 (R + 10))) :=
          kp_tr R x y6 _ K6 (kp_one R 10 y6 _ rfl rfl (fun i h => upd_other y6 (R + 10) i _ h))
        have g10 : upd y6 (R + 10) (false :: y6 (R + 10)) (R + 10) = false :: low := by
          rw [upd_same, f10]
        have g5 : upd y6 (R + 10) (false :: y6 (R + 10)) (R + 5) = kb := by
          rw [upd_other y6 (R + 10) (R + 5) _ (nR R 5 10 rfl), k6 _ (nR R 5 10 rfl) (nR R 5 7 rfl)]
          exact (w5 5 (nR R 5 6 rfl) (nR R 5 7 rfl) (nR R 5 8 rfl) (nR R 5 9 rfl)).trans e5
        have g11 : upd y6 (R + 10) (false :: y6 (R + 10)) (R + 11) = [] := by
          rw [upd_other y6 (R + 10) (R + 11) _ (nR' R 11 10 rfl), k6 _ (nR' R 11 10 rfl) (nR' R 11 7 rfl)]
          exact (w5 11 (nR' R 11 6 rfl) (nR' R 11 7 rfl) (nR' R 11 8 rfl) (nR' R 11 9 rfl)).trans (hz 11 rfl rfl)
        have g7 : upd y6 (R + 10) (false :: y6 (R + 10)) (R + 7) = [] := by
          rw [upd_other y6 (R + 10) (R + 7) _ (nR R 7 10 rfl)]; exact t6
        obtain ⟨N8, y8, _, R8, f11, _, k8⟩ := cp_run xs q (a6 + 1) (R + 5) (R + 11) (R + 7) a7 he.c5
          (nR R 5 7 rfl) (nR' R 11 7 rfl) (nR R 5 11 rfl) (nR' R 11 5 rfl) (nR' R 7 5 rfl) kb _ g5 g11 g7
        have K8 : Kp R x y8 := kp_tr R x _ y8 K7 (kp_two R 11 7 _ y8 rfl rfl rfl rfl k8)
        have h10 : y8 (R + 10) = false :: low := (k8 _ (nR R 10 11 rfl) (nR' R 10 7 rfl)).trans g10
        obtain ⟨N9, y9, _, R9, k9⟩ := powz_run xs q a7 (R + 10) (R + 11) Y Nn he.pz (nR' R 11 10 rfl) (false :: low) kb y8 h10 f11
        have K9 : Kp R x y9 := kp_tr R x _ y9 K8 (kp_two R 10 11 _ y9 rfl rfl rfl rfl k9)
        refine ⟨N1 + (1 + (N3 + (N4 + (N5 + (N6 + (1 + (N8 + N9))))))), y9, ?_, K9⟩
        rw [show skA (true :: r) h0 hi low kb = pwzB (false :: low) kb by show (incB hi h0 && _) = _; rw [hI]; rfl]
        exact iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ s (iruns_seq xs q _ _ _ _ _ _ _ _ R3
          (iruns_seq xs q _ _ _ _ _ _ _ _ R4 (iruns_seq xs q _ _ _ _ _ _ _ _ R5 (iruns_seq xs q _ _ _ _ _ _ _ _ R6
          (iruns_seq xs q _ _ _ _ _ _ _ _ sp (iruns_seq xs q _ _ _ _ _ _ _ _ R8 R9)))))))

end Found.Pnp1665

#print axioms Found.Pnp1665.kp_tr
#print axioms Found.Pnp1665.kp_two
#print axioms Found.Pnp1665.kp_one
#print axioms Found.Pnp1665.skA_run
