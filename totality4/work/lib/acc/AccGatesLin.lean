/-
  lib/acc/AccGatesLin.lean — T46 shared library, P vs NP cell 5' (round 1145). Linear lower bound on the number of
  gates: if R + 1 MOD_3 gates with 0/1 weights on n inputs, XORed with a constant, compute the second count bit, and
  non-constant gates with non-empty supports have pairwise different supports, then n <= 8*(R + 1) + 3
  (gates_linear). Constant gates are masked to the empty support (as in LibAccMod3GatesAll), the threshold is U = 3,
  and LibAccBandGates.gates_band gives n <= M + 5*(R + 1) with M*M <= M + 9*(R + 1), so M <= 3*(R + 1) + 3
  (sq_small). This replaces the n^(2/3) bound of LibAccMod3GatesAll.gates_lower_all.
    cnt_ex, cancel_l, sq_small, add_mul', lin_arith, gates_linear
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBandGates
import lib.acc.AccMod3GatesAll
namespace LibAccGatesLin
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS xsF_congr)
open LibAccMaxBound (cnt)
open LibAccCoverB (cnt_le_n mul_assoc')
open LibAccMod3GatesAll (neg ev_neg nc_neg fix nc_fix ev_const cnt_false cntS_eqOn' xsF_flip)
open LibAccBandGates (gates_band)

theorem cnt_ex (P : Nat → Bool) : ∀ n, 1 ≤ cnt P n → ∃ j, j < n ∧ P j = true
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | k + 1, h => by
    cases a : P k
    · have h' : 1 ≤ cnt P k + cond (P k) 1 0 := h
      rw [a] at h'
      obtain ⟨j, l, p⟩ := cnt_ex P k h'
      exact ⟨j, Nat.lt_succ_of_lt l, p⟩
    · exact ⟨k, Nat.lt_succ_self k, a⟩

theorem cancel_l : ∀ a b c : Nat, a + b ≤ a + c → b ≤ c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    rw [Nat.add_right_comm a 1 b, Nat.add_right_comm a 1 c] at h
    exact cancel_l a b c (Nat.le_of_succ_le_succ h)

/-- M*M <= M + 9*N forces M <= 3*N + 3. -/
theorem sq_small (M N : Nat) (h : M * M ≤ M + 9 * N) : M ≤ 3 * N + 3 := by
  cases Nat.lt_or_ge M 4 with
  | inl l => exact Nat.le_trans (Nat.le_of_lt_succ l) (Nat.le_add_left 3 _)
  | inr g =>
    have h4 : 4 * M ≤ M + 9 * N := Nat.le_trans (Nat.mul_le_mul_right M g) h
    have e4 : 4 * M = M + 3 * M := by rw [Nat.succ_mul, Nat.add_comm]
    rw [e4] at h4
    have h3 := cancel_l M _ _ h4
    have e9 : 9 * N = 3 * (3 * N) := by rw [mul_assoc']
    rw [e9] at h3
    exact Nat.le_trans (Nat.le_of_mul_le_mul_left h3 (Nat.zero_lt_succ 2)) (Nat.le_add_right _ 3)

theorem add_mul' (a b : Nat) : ∀ N, (a + b) * N = a * N + b * N
  | 0 => rfl
  | N + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, add_mul' a b N, Nat.add_assoc (a * N) a, Nat.add_left_comm a (b * N) b]
    exact Nat.add_assoc _ _ _

theorem lin_arith (M a b N : Nat) (hM : M ≤ 3 * N + 3) (ha : a ≤ N) (hb : b ≤ N) : M + a + 4 * b ≤ 8 * N + 3 := by
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add hM ha) (Nat.mul_le_mul_left 4 hb)) (Nat.le_of_eq ?_)
  show 3 * N + 3 + N + 4 * N = 8 * N + 3
  rw [Nat.add_right_comm (3 * N) 3 N, Nat.add_right_comm (3 * N + N) 3 (4 * N), ← Nat.succ_mul, ← add_mul']

/-- **Linear gate lower bound.** If R + 1 MOD_3 gates (0/1 weights) on inputs below n, XORed with a constant c,
  compute the second count bit, and non-constant gates with non-empty supports have pairwise different supports,
  then n <= 8*(R + 1) + 3. -/
theorem gates_linear (n R : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (c : Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) (R + 1) y = xor c (b2f (cntB y n)))
    (hdist : ∀ g g', g < R + 1 → g' < R + 1 → g ≠ g' → nc (t g) = true → nc (t g') = true →
      (∃ j, j < n ∧ S g j = true) → (∃ j, j < n ∧ S g' j = true) → ∃ j, j < n ∧ S g j ≠ S g' j) :
    n ≤ 8 * (R + 1) + 3 := by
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
  obtain ⟨M, h1, h2⟩ := gates_band n (R + 1) 3 S' t' (fun g => Nat.ble 4 (cnt (S' g) n)) (Nat.le_refl 3) hC'
    (fun g _ a => Nat.le_of_lt_succ (Nat.lt_of_not_le (Nat.not_le_of_not_ble_eq_true (by rw [a]; exact Bool.noConfusion))))
    (fun g _ _ => by
      show nc (cond (Nat.beq g 0 && c) (neg (fix (t g))) (fix (t g))) = true
      cases Nat.beq g 0 && c
      · exact nc_fix _
      · exact nc_neg _ (nc_fix _))
    (fun g g' hg hg' a a' hne e => by
      obtain ⟨j1, l1, s1⟩ := cnt_ex _ n (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 3)) (Nat.le_of_ble_eq_true a))
      obtain ⟨j2, l2, s2⟩ := cnt_ex _ n (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 3)) (Nat.le_of_ble_eq_true a'))
      have n1 := ncS g j1 s1
      have n2 := ncS g' j2 s2
      obtain ⟨j, hj, hd⟩ := hdist g g' hg hg' hne n1 n2 ⟨j1, l1, SS g j1 s1⟩ ⟨j2, l2, SS g' j2 s2⟩
      have ej := e j hj
      rw [SS' g j n1, SS' g' j n2] at ej
      exact hd ej)
    (fun g _ a => Nat.le_of_ble_eq_true a)
  have e9 : (R + 1) * (3 * 3) = 9 * (R + 1) := Nat.mul_comm _ _
  rw [e9] at h2
  exact Nat.le_trans h1 (lin_arith M _ _ (R + 1) (sq_small M (R + 1) h2) (cnt_le_n _ _) (cnt_le_n _ _))

end LibAccGatesLin

#print axioms LibAccGatesLin.cnt_ex
#print axioms LibAccGatesLin.cancel_l
#print axioms LibAccGatesLin.sq_small
#print axioms LibAccGatesLin.add_mul'
#print axioms LibAccGatesLin.lin_arith
#print axioms LibAccGatesLin.gates_linear
