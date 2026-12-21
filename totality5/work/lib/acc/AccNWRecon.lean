/-
  lib/acc/AccNWRecon.lean — T46 shared library, P vs NP cell 4 (A3-EW), window 5 request (REQUESTS 2026-12-19 19:51
  (1)): the size and value of the Nisan–Wigderson reconstruction formula from an AF distinguisher D. Each variable of
  D (an output bit of the generator) is replaced by an input variable, a constant, or a truth-table lookup over fewer
  than k seed bits (≤ 5·2^(k−1) gates, AccAFTable.sz_lkA); the next-bit predictor with advice bit c keeps D's value when
  c = true and negates it otherwise. So the result is an AF formula with
    szA ≤ szA D + lvA D · 5·2^(k−1) + 1.
    predF, ev_predF, sz_predF     the predictor wrapper, value "if D then c else ¬c", one extra gate
    sub_lk_bound                  every lookup formula over a ≤ k−1 variables has ≤ 5·2^(k−1) gates
    recon_ev, recon_size          value and size of predF c (subA σ D)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAFTable

namespace LibAccNWRecon
open Found.Pnp815 LibAccAFSubst LibAccAFTable LibAccPrgNextBit

def predF (c : Bool) (F : AF) : AF := match c with
  | true => F
  | false => .neg F

theorem ev_predF (x : Nat → Bool) (c : Bool) (F : AF) :
    evA x (predF c F) = (match evA x F with | true => c | false => !c) := by
  cases c <;> cases h : evA x F
  · show (!evA x F) = _; rw [h] <;> rfl
  · show (!evA x F) = _; rw [h] <;> rfl
  · show evA x F = _; rw [h] <;> rfl
  · show evA x F = _; rw [h] <;> rfl

theorem sz_predF (c : Bool) (F : AF) : szA (predF c F) ≤ szA F + 1 := by
  cases c
  · exact Nat.le_refl _
  · exact Nat.le_succ _

theorem sub_lk_bound (k a : Nat) (ha : a + 1 ≤ k) (T : List Bool) (vs : List Nat) :
    szA (lkA a T vs) ≤ 5 * 2 ^ (k - 1) := by
  have h1 : szA (lkA a T vs) ≤ 5 * 2 ^ a := Nat.le_trans (Nat.le_add_right _ 4) (sz_lkA a T vs)
  match k, ha with
  | 0, h => exact absurd h (Nat.not_succ_le_zero a)
  | k' + 1, h =>
    show szA (lkA a T vs) ≤ 5 * 2 ^ k'
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 5 (LibAccEwRSWall.two_pow_mono (Nat.le_of_succ_le_succ h)))

/-- **Value of the reconstruction formula.** -/
theorem recon_ev (x : Nat → Bool) (c : Bool) (σ : Nat → AF) (D : AF) :
    evA x (predF c (subA σ D)) = (match evA (fun i => evA x (σ i)) D with | true => c | false => !c) := by
  rw [ev_predF, ev_sub]

/-- **Size of the reconstruction formula.** -/
theorem recon_size (k : Nat) (c : Bool) (σ : Nat → AF) (D : AF) (hσ : ∀ i, szA (σ i) ≤ 5 * 2 ^ (k - 1)) :
    szA (predF c (subA σ D)) ≤ szA D + lvA D * (5 * 2 ^ (k - 1)) + 1 :=
  Nat.le_trans (sz_predF c _) (Nat.add_le_add_right (sz_sub σ _ hσ D) 1)

end LibAccNWRecon

#print axioms LibAccNWRecon.ev_predF
#print axioms LibAccNWRecon.sz_predF
#print axioms LibAccNWRecon.sub_lk_bound
#print axioms LibAccNWRecon.recon_ev
#print axioms LibAccNWRecon.recon_size
