/-
  lib/acc/AccWireLow.lean — T46 shared library, P vs NP cell 5' (round 1151). Superlinear wire lower bound for
  XOR∘MOD_3 circuits (0/1 weights, output XORed with a constant) computing the second count bit, non-constant gates
  with non-empty supports on pairwise different supports. With W the total number of wires, for every U0 >= 3 some
  M has U0*n <= U0*M + 2*W and M*M <= M + 2*U0*W (wires_lower_d: threshold U = U0 + k picked by
  LibAccWirePig.light_band, then LibAccWireBand.gates_band_w, large_wires, band_wires). Taking U0 = 8L + 3:
  if W <= L*n then 9*n <= 9 + 64*(8L + 3)*L (wires_superlin_d), i.e. W is of order at least n^(3/2).
    wires_lower_d, wires_superlin_d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWirePig
import lib.acc.AccGatesLin
import lib.Semi
namespace LibAccWireLow
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS xsF_congr)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashAvg (gsum_le)
open LibAccMaxBound (cnt)
open LibAccDegGe (cnt_congr)
open LibAccBandGates (cnt_imp)
open LibAccMod3GatesAll (neg ev_neg nc_neg fix nc_fix ev_const cnt_false cntS_eqOn' xsF_flip)
open LibAccGatesLin (cnt_ex cancel_l)
open LibAccWireBand (wSel large_wires band_wires gates_band_w)
open LibAccWirePig (light_band)

/-- **Wire inequalities with a free parameter U0 >= 3.** For R + 1 MOD_3 gates (0/1 weights) on n inputs whose XOR
  with a constant is the second count bit, non-constant gates with non-empty supports on pairwise different supports,
  and W the total number of wires: some M has U0*n <= U0*M + 2*W and M*M <= M + 2*U0*W. -/
theorem wires_lower_d (n R : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (c : Bool) (U0 : Nat) (hU0 : 3 ≤ U0)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) (R + 1) y = xor c (b2f (cntB y n)))
    (hdist : ∀ g g', g < R + 1 → g' < R + 1 → g ≠ g' → nc (t g) = true → nc (t g') = true →
      (∃ j, j < n ∧ S g j = true) → (∃ j, j < n ∧ S g' j = true) → ∃ j, j < n ∧ S g j ≠ S g' j) :
    ∃ M, U0 * n ≤ U0 * M + 2 * gsum (fun g => cnt (S g) n) (R + 1) ∧
      M * M ≤ M + 2 * U0 * gsum (fun g => cnt (S g) n) (R + 1) := by
  let S' : Nat → Nat → Bool := fun g j => S g j && nc (t g)
  let t' : Nat → T3 := fun g => cond (Nat.beq g 0 && c) (neg (fix (t g))) (fix (t g))
  have gate : ∀ g (y : Nat → Bool), ev (t' g) (cntS (S' g) y n) = xor (ev (t g) (cntS (S g) y n)) (Nat.beq g 0 && c) := by
    intro g y
    have base : ev (fix (t g)) (cntS (S' g) y n) = ev (t g) (cntS (S g) y n) := by
      cases a : nc (t g)
      · have e0 : cntS (S' g) y n = 0 := by
          rw [cntS_eqOn' (S' g) (fun _ => false) y (fun j => by show (S g j && nc (t g)) = false; rw [a, Bool.and_false]) n]
          exact cnt_false y n
        rw [e0, ev_const _ (t g) a]
        show ev (cond (nc (t g)) (t g) ⟨(t g).a, !(t g).a, (t g).a⟩) 0 = (t g).a
        rw [a]; rfl
      · rw [cntS_eqOn' (S' g) (S g) y (fun j => by show (S g j && nc (t g)) = S g j; rw [a, Bool.and_true]) n]
        show ev (cond (nc (t g)) (t g) _) _ = _
        rw [a]; rfl
    show ev (cond (Nat.beq g 0 && c) (neg (fix (t g))) (fix (t g))) _ = _
    cases Nat.beq g 0 && c
    · show ev (fix (t g)) _ = xor _ false
      rw [base]; cases ev (t g) (cntS (S g) y n) <;> rfl
    · show ev (neg (fix (t g))) _ = _
      rw [ev_neg, base]; cases ev (t g) (cntS (S g) y n) <;> rfl
  have hC' : ∀ y : Nat → Bool, xsF (fun g y => ev (t' g) (cntS (S' g) y n)) (R + 1) y = b2f (cntB y n) := by
    intro y
    rw [xsF_congr _ (fun g y => xor (ev (t g) (cntS (S g) y n)) (Nat.beq g 0 && c)) y (R + 1) (fun g _ => gate g y),
      xsF_flip, hC]
    cases c <;> cases b2f (cntB y n) <;> rfl
  have ncS : ∀ g j, S' g j = true → nc (t g) = true := fun g j h => by
    have h' : (S g j && nc (t g)) = true := h
    cases a : nc (t g)
    · rw [a, Bool.and_false] at h'; exact Bool.noConfusion h'
    · rfl
  have SS : ∀ g j, S' g j = true → S g j = true := fun g j h => by
    have h' : (S g j && nc (t g)) = true := h
    cases a : S g j
    · rw [a] at h'; exact Bool.noConfusion h'
    · rfl
  have SS' : ∀ g j, nc (t g) = true → S' g j = S g j := fun g j a => by
    show (S g j && nc (t g)) = S g j; rw [a, Bool.and_true]
  have Wle : gsum (fun g => cnt (S' g) n) (R + 1) ≤ gsum (fun g => cnt (S g) n) (R + 1) :=
    gsum_le _ _ (R + 1) (fun g _ => cnt_imp _ _ (fun i h => SS g i h) n)
  generalize hW : gsum (fun g => cnt (S g) n) (R + 1) = W at Wle
  generalize hW' : gsum (fun g => cnt (S' g) n) (R + 1) = W' at Wle
  obtain ⟨k, hk, hlight⟩ := light_band n S' (fun _ => true) (U0 + 1) (R + 1) U0 (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) hU0)
  rw [hW'] at hlight
  have hU : U0 + k + 1 = U0 + 1 + k := Nat.add_right_comm U0 k 1
  let U := U0 + k
  have hU3 : 3 ≤ U := Nat.le_trans hU0 (Nat.le_add_right U0 k)
  obtain ⟨M, h1, h2⟩ := gates_band_w n (R + 1) U S' t' (fun g => Nat.ble (U + 1) (cnt (S' g) n)) hU3 hC'
    (fun g _ a => Nat.le_of_lt_succ (Nat.lt_of_not_le (Nat.not_le_of_not_ble_eq_true (by rw [a]; exact Bool.noConfusion))))
    (fun g _ _ => by
      show nc (cond (Nat.beq g 0 && c) (neg (fix (t g))) (fix (t g))) = true
      cases Nat.beq g 0 && c
      · exact nc_fix _
      · exact nc_neg _ (nc_fix _))
    (fun g g' hg hg' a a' hne e => by
      obtain ⟨j1, l1, s1⟩ := cnt_ex _ n (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le U)) (Nat.le_of_ble_eq_true a))
      obtain ⟨j2, l2, s2⟩ := cnt_ex _ n (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le U)) (Nat.le_of_ble_eq_true a'))
      have n1 := ncS g j1 s1
      have n2 := ncS g' j2 s2
      obtain ⟨j, hj, hd⟩ := hdist g g' hg hg' hne n1 n2 ⟨j1, l1, SS g j1 s1⟩ ⟨j2, l2, SS g' j2 s2⟩
      have ej := e j hj
      rw [SS' g j n1, SS' g' j n2] at ej
      exact hd ej)
    (fun g _ a => Nat.le_of_ble_eq_true a)
  rw [hW'] at h2
  have lw := large_wires n U S' (fun g => Nat.ble (U + 1) (cnt (S' g) n)) (R + 1) (fun g _ a => Nat.le_of_ble_eq_true a)
  rw [hW'] at lw
  have bw := band_wires n U S' (fun g => Nat.ble (U + 1) (cnt (S' g) n)) (R + 1)
  have same : wSel n S' (fun g => Nat.ble (U + 1) (cnt (S' g) n) && Nat.beq (cnt (S' g) n) (U + 1)) (R + 1)
      = wSel n S' (fun g => true && Nat.beq (cnt (S' g) n) (U0 + 1 + k)) (R + 1) := by
    refine gsum_congr _ _ (R + 1) (fun g _ => ?_)
    show cond (Nat.ble (U + 1) (cnt (S' g) n) && Nat.beq (cnt (S' g) n) (U + 1)) _ 0 = cond (true && Nat.beq (cnt (S' g) n) (U0 + 1 + k)) _ 0
    rw [← hU]
    cases e : Nat.beq (cnt (S' g) n) (U0 + k + 1)
    · rw [Bool.and_false]; rfl
    · rw [Nat.eq_of_beq_eq_true e, Nat.ble_eq_true_of_le (Nat.le_refl _)]
  rw [same] at bw
  generalize hB : cnt (fun g => Nat.ble (U + 1) (cnt (S' g) n)) (R + 1) = B at h1 lw
  generalize hb : cnt (fun g => Nat.ble (U + 1) (cnt (S' g) n) && Nat.beq (cnt (S' g) n) (U + 1)) (R + 1) = b at h1 bw
  generalize hX : wSel n S' (fun g => true && Nat.beq (cnt (S' g) n) (U0 + 1 + k)) (R + 1) = X at bw hlight
  have u0B : U0 * B ≤ W' := Nat.le_trans (Nat.mul_le_mul_right B (Nat.le_trans (Nat.le_add_right U0 k) (Nat.le_succ _))) lw
  have u0b : U0 * ((U + 1) * b) ≤ W' := Nat.le_trans (Nat.mul_le_mul_left U0 bw) (by rw [Nat.mul_comm] at hlight; exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) hlight)
  refine ⟨M, ?_, ?_⟩
  · have s := Nat.mul_le_mul_left U0 h1
    rw [Nat.left_distrib, Nat.left_distrib] at s
    refine Nat.le_trans s ?_
    rw [Nat.add_assoc]
    refine Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add u0B u0b) ?_) _
    rw [Nat.two_mul]; exact Nat.add_le_add Wle Wle
  · refine Nat.le_trans h2 (Nat.add_le_add_left ?_ M)
    have u2 : U ≤ 2 * U0 := by rw [Nat.two_mul]; exact Nat.add_le_add_left (Nat.le_of_lt hk) U0
    exact Nat.le_trans (Nat.mul_le_mul_right W' u2) (Nat.mul_le_mul_left _ Wle)

/-- **Superlinear wires.** Under the hypotheses of wires_lower_d, if the circuit has at most L*n wires then
  9*n <= 9 + 64*(8*L + 3)*L, so the number of wires is of order at least n^(3/2). -/
theorem wires_superlin_d (n R : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (c : Bool) (L : Nat)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) (R + 1) y = xor c (b2f (cntB y n)))
    (hdist : ∀ g g', g < R + 1 → g' < R + 1 → g ≠ g' → nc (t g) = true → nc (t g') = true →
      (∃ j, j < n ∧ S g j = true) → (∃ j, j < n ∧ S g' j = true) → ∃ j, j < n ∧ S g j ≠ S g' j)
    (hL : gsum (fun g => cnt (S g) n) (R + 1) ≤ L * n) : 9 * n ≤ 9 + 64 * (8 * L + 3) * L := by
  obtain ⟨M, h1, h2⟩ := wires_lower_d n R S t c (8 * L + 3) (Nat.le_add_left 3 _) hC hdist
  generalize gsum (fun g => cnt (S g) n) (R + 1) = W at h1 h2 hL
  generalize hU : 8 * L + 3 = U0 at h1 h2
  have hU0 : 1 ≤ U0 := by rw [← hU]; exact Nat.le_add_left 1 _
  have a : 4 * (U0 * n) ≤ 4 * (U0 * M) + 8 * W := by
    have s := Nat.mul_le_mul_left 4 h1
    rw [Nat.left_distrib, show 4 * (2 * W) = 8 * W by lib_nat] at s
    exact s
  have b : 8 * W ≤ U0 * n := by
    refine Nat.le_trans (Nat.mul_le_mul_left 8 hL) ?_
    rw [show 8 * (L * n) = (8 * L) * n by lib_nat, ← hU]
    exact Nat.mul_le_mul_right n (Nat.le_add_right _ 3)
  have c3 : U0 * (3 * n) ≤ U0 * (4 * M) := by
    have s := Nat.le_trans a (Nat.add_le_add_left b _)
    rw [show 4 * (U0 * n) = U0 * n + U0 * (3 * n) by lib_nat, show 4 * (U0 * M) + U0 * n = U0 * n + U0 * (4 * M) by lib_nat] at s
    exact cancel_l _ _ _ s
  have h34 : 3 * n ≤ 4 * M := Nat.le_of_mul_le_mul_left c3 hU0
  cases Nat.lt_or_ge M 2 with
  | inl lt =>
    cases Nat.lt_or_ge n 2 with
    | inl ln => exact Nat.le_trans (Nat.mul_le_mul_left 9 (Nat.le_of_lt_succ ln)) (Nat.le_add_right 9 _)
    | inr gn =>
      exfalso
      have x1 : 6 ≤ 3 * n := Nat.mul_le_mul_left 3 gn
      have x2 : 4 * M ≤ 4 := Nat.mul_le_mul_left 4 (Nat.le_of_lt_succ lt)
      exact absurd (Nat.le_trans x1 (Nat.le_trans h34 x2)) (by decide)
  | inr ge =>
    have m2 : M + M ≤ M * M := by rw [← Nat.two_mul]; exact Nat.mul_le_mul_right M ge
    have mX : M ≤ 2 * U0 * W := cancel_l M _ _ (Nat.le_trans m2 h2)
    have mm : M * M ≤ 4 * U0 * W := by
      refine Nat.le_trans h2 (Nat.le_trans (Nat.add_le_add_right mX _) (Nat.le_of_eq ?_))
      lib_nat
    have sq : 9 * (n * n) ≤ 16 * (M * M) := by
      have s := Nat.mul_le_mul h34 h34
      rw [show 3 * n * (3 * n) = 9 * (n * n) by lib_nat, show 4 * M * (4 * M) = 16 * (M * M) by lib_nat] at s
      exact s
    have t1 : 9 * (n * n) ≤ (64 * U0 * L) * n := by
      refine Nat.le_trans sq (Nat.le_trans (Nat.mul_le_mul_left 16 mm) ?_)
      rw [show 16 * (4 * U0 * W) = 64 * U0 * W by lib_nat]
      refine Nat.le_trans (Nat.mul_le_mul_left _ hL) (Nat.le_of_eq ?_)
      lib_nat
    cases Nat.lt_or_ge n 1 with
    | inl l0 => rw [Nat.le_antisymm (Nat.le_of_lt_succ l0) (Nat.zero_le n)]; exact Nat.zero_le _
    | inr g1 =>
      rw [show 9 * (n * n) = (9 * n) * n by lib_nat] at t1
      have t2 := Nat.le_of_mul_le_mul_right t1 g1
      exact Nat.le_trans t2 (Nat.le_add_left _ 9)

end LibAccWireLow

#print axioms LibAccWireLow.wires_lower_d
#print axioms LibAccWireLow.wires_superlin_d
