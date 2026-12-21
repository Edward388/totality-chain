/-
  lib/acc/AccMWThm11.lean — T46 shared library, P vs NP cell 4 (A3-EW): the arithmetic of Murray–Williams Theorem 1.1
  (STOC 2018) in the frame of AccEwFrame. Write ε = 1/q and let the PCP circuit have ℓ = q·u inputs. If the witness
  circuit has W·m ≤ u bits (m = log n; Lemma 1.2 gives W = O(k^3)), the composed circuit has size ≤ 2^u = 2^(εℓ), and a
  GAP-UNSAT algorithm in time 2^((1−ε)ℓ) = 2^((q−1)u) gives a nondeterministic solver in time
  2^(W m) + 2^((q−1)u) ≤ 2^((q−1)u) · 2, strictly below the hierarchy time 2^(q u) when u ≥ 2.
    guess_le       W·m ≤ (q−1)·u ⇒ 2^(W m) + 2^((q−1)u) ≤ 2^((q−1)u) · 2
    gap_lt         1 ≤ q, 2 ≤ u ⇒ 2^((q−1)u + 1) < 2^(q u)
    thm11_frame    frame_ew with r = (q−1)u, P = 2, c = 1: a solver from Incl in time 2^r·2 against the hierarchy at 2^(r+1)
                   refutes Incl
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMWSize
import lib.acc.AccEwFrame

namespace LibAccMWThm11
open LibAccEwParam LibAccEwRSWall

theorem guess_le (W m q u : Nat) (h : W * m ≤ (q - 1) * u) :
    2 ^ (W * m) + 2 ^ ((q - 1) * u) ≤ 2 ^ ((q - 1) * u) * 2 := by
  have h1 : 2 ^ (W * m) ≤ 2 ^ ((q - 1) * u) := two_pow_mono h
  generalize 2 ^ ((q - 1) * u) = X at h1 ⊢
  exact Nat.le_trans (Nat.add_le_add_right h1 X) (Nat.le_of_eq (show X + X = X * 2 by lib_nat))

theorem gap_lt (q u : Nat) (hq : 1 ≤ q) (hu : 2 ≤ u) : 2 ^ ((q - 1) * u + 1) < 2 ^ (q * u) := by
  match q, hq with
  | 0, h => exact absurd h (by decide)
  | q' + 1, _ =>
    show 2 ^ (q' * u + 1) < 2 ^ ((q' + 1) * u)
    have e : (q' + 1) * u = q' * u + u := Nat.succ_mul q' u
    rw [e]
    have h2 : 2 ^ (q' * u + 2) ≤ 2 ^ (q' * u + u) := two_pow_mono (Nat.add_le_add_left hu _)
    have hp : 1 ≤ 2 ^ (q' * u + 1) := one_le_pow 2 (by decide) _
    refine Nat.lt_of_lt_of_le ?_ h2
    show 2 ^ (q' * u + 1) < 2 ^ (q' * u + 1) * 2
    generalize 2 ^ (q' * u + 1) = X at hp ⊢
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hp) (Nat.le_of_eq (show X + X = X * 2 by lib_nat))

/-- **Theorem 1.1 in the frame.** -/
theorem thm11_frame {Incl : Prop} (Solv : (Nat → Nat) → Prop) (hM : LibAccEwFrame.Mono Solv) (q u : Nat → Nat)
    (hAlg : Incl → Solv (fun n => 2 ^ ((q n - 1) * u n) * 2))
    (hH : ¬ Solv (fun n => 2 ^ ((q n - 1) * u n + 1))) : ¬ Incl :=
  LibAccEwFrame.frame_ew Solv hM (fun n => (q n - 1) * u n) (fun _ => 2) 1 hAlg hH (fun _ => Nat.le_refl 2)

end LibAccMWThm11

#print axioms LibAccMWThm11.guess_le
#print axioms LibAccMWThm11.gap_lt
#print axioms LibAccMWThm11.thm11_frame
