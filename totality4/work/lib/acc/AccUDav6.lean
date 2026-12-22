/-
  lib/acc/AccUDav6.lean — T46 shared library, P vs NP cell 5' (round 453, wall W60: unsigned quadratic Davenport mod 6).
  (2r+1)(r+1) vectors of length r over Z_6 (block b = r+1 vectors with indices b(r+1)+t) have a nonempty SUBSET whose
  sum vanishes mod 6 (udav6): each block gets a mod-2 dependency C b (coefficients 0/1, AccDepModP with p = 2), and
  Chevalley-Warning over F_3 (AccCW3.cw_exists, 2r < 2r+1 variables) applied to the even block sums gives x in
  {0,1,2}^(2r+1), not zero, with sum of B_b x_b^2 = 0 mod 3; the blocks with x_b /= 0 (d b = 1) form the subset, since
  x^2 = [x /= 0] mod 3 (term3, lin_nat). So D(Z_6^r) <= (2r+1)(r+1) + 1 without signs, replacing 6^r.
    ind, ind_lt, term3, lin_nat, udav6
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSDav6
import lib.acc.AccCW3
namespace LibAccUDav6
set_option autoImplicit false
open LibMod
open LibAccDepModP (natS dep_modp)
open LibAccSDav6 (famT natS_app natS_cong natS_zero lt3)

/-- 0 at 0, else 1. -/
def ind (v : Nat) : Nat := cond (Nat.beq v 0) 0 1

theorem ind_lt (v : Nat) : ind v < 2 := by
  show cond (Nat.beq v 0) 0 1 < 2
  cases Nat.beq v 0 <;> decide

theorem term3 (v c : Nat) (h : v ≤ 2) : md 3 (ind v * c) = md 3 (c * (v * v)) := by
  rw [← md_mul_r (by decide : 0 < 3) c (v * v), ← md_mul_l (by decide : 0 < 3) (ind v) c,
    Nat.mul_comm c (md 3 (v * v))]
  match v, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | n + 3, h => exact absurd h (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 n)))

/-- The CW3 quadratic form with entries <= 2 is the subset sum mod 3. -/
theorem lin_nat (c x : Nat → Nat) (hx : ∀ b, x b ≤ 2) : ∀ N,
    md 3 (natS (fun b => ind (x b) * c b) (LibSum.rng N)) = md 3 (LibAccCW2.linV c x N)
  | 0 => rfl
  | N + 1 => by
    show md 3 (natS (fun b => ind (x b) * c b) (LibSum.rng N ++ [N])) = md 3 (c N * (x N * x N) + LibAccCW2.linV c x N)
    rw [natS_app, md_add (by decide : 0 < 3), lin_nat c x hx N, md_add (by decide : 0 < 3) (c N * (x N * x N)),
      ← term3 (x N) (c N) (hx N)]
    have e : natS (fun b => ind (x b) * c b) [N] = ind (x N) * c N := Nat.add_zero _
    rw [e, Nat.add_comm (md 3 (LibAccCW2.linV c x N)) (md 3 (ind (x N) * c N))]

/-- **Unsigned quadratic Davenport mod 6.** -/
theorem udav6 (r : Nat) (A : Nat → Nat → Nat) :
    ∃ C : Nat → Nat → Nat, ∃ d : Nat → Nat,
      (∀ b, b < 2 * r + 1 → ∀ t, C b t < 2) ∧ (∀ b, d b < 2) ∧
      (∃ b, b < 2 * r + 1 ∧ d b ≠ 0 ∧ ∃ t, t < r + 1 ∧ C b t ≠ 0) ∧
      ∀ j, j < r → md 6 (natS (fun b => d b * natS (fun t => C b t * A (b * (r + 1) + t) j) (LibSum.rng (r + 1)))
        (LibSum.rng (2 * r + 1))) = 0 := by
  obtain ⟨C, hC⟩ := famT (fun b (c : Nat → Nat) => (∀ i, c i < 1 + 1) ∧ (∃ i, i < r + 1 ∧ c i ≠ 0) ∧
      ∀ j, j < r → md (1 + 1) (natS (fun i => c i * A (b * (r + 1) + i) j) (LibSum.rng (r + 1))) = 0)
    (fun b => dep_modp 1 (Nat.le_refl 1) LibF2Data.prime1_one r (fun i j => A (b * (r + 1) + i) j)) (fun _ => 0)
    (2 * r + 1)
  obtain ⟨x, hbox, ⟨b0, hb0, hnz⟩, h3⟩ := LibAccCW3.cw_exists
    (fun j b => natS (fun t => C b t * A (b * (r + 1) + t) j) (LibSum.rng (r + 1))) (2 * r + 1) r (Nat.lt_succ_self _)
  refine ⟨C, fun b => ind (x b), fun b hb t => (hC b hb).1 t, fun b => ind_lt (x b), ⟨b0, hb0, ?_, (hC b0 hb0).2.1⟩, ?_⟩
  · show cond (Nat.beq (x b0) 0) 0 1 ≠ 0
    rw [LibAccMod2Affine.beq_ne hnz]; decide
  intro j hj
  apply md_zero_of_dvd (by decide : 0 < 6)
  apply LibAccAndMod6.six
  · have hc := natS_cong 2 (by decide)
      (fun b => ind (x b) * natS (fun t => C b t * A (b * (r + 1) + t) j) (LibSum.rng (r + 1))) (fun _ => 0) (2 * r + 1)
      (fun b hb => by
        show md 2 (ind (x b) * natS (fun t => C b t * A (b * (r + 1) + t) j) (LibSum.rng (r + 1))) = md 2 0
        rw [← md_mul_r (by decide : 0 < 2), (hC b hb).2.2 j hj, Nat.mul_zero])
    rw [hc, natS_zero]; rfl
  · rw [lin_nat (fun b => natS (fun t => C b t * A (b * (r + 1) + t) j) (LibSum.rng (r + 1))) x hbox (2 * r + 1)]
    exact h3 j hj

end LibAccUDav6

#print axioms LibAccUDav6.ind_lt
#print axioms LibAccUDav6.term3
#print axioms LibAccUDav6.lin_nat
#print axioms LibAccUDav6.udav6
