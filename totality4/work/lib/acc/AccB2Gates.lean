/-
  lib/acc/AccB2Gates.lean — T46 shared library, P vs NP cell 5' (round 1391). **Linear gate bound for the second count
  bit, any weights.** An XOR of r MOD_6 gates (arbitrary weights a g e over Z_6, arbitrary output maps h g) that
  computes the second bit b2 of the number of ones of n inputs has n < 500 (r + 1) (b2_gates): otherwise AccW65ZsPf gives
  a 0/1 selection z with weighted count 0 mod 6 at every gate and |z| = 2 or 3 mod 4, on which the circuit agrees with
  its value at 0^n while b2 differs. This proves the round-867 class statement W65full with c = 500 (w65full), without
  its full-support hypothesis. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW65ZsPf
namespace LibAccB2Gates
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)

theorem xsF_lt (F G : Nat → (Nat → Bool) → Bool) (y y' : Nat → Bool) : ∀ r, (∀ g, g < r → F g y = G g y') → xsF F r y = xsF G r y'
  | 0, _ => rfl
  | r + 1, h => by
    show xor (xsF F r y) (F r y) = xor (xsF G r y') (G r y')
    rw [xsF_lt F G y y' r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]

theorem sw_false (a : Nat → Nat) : ∀ n, sw a (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by show sw a (fun _ => false) n + 0 = 0; rw [sw_false a n]

theorem cntB_false : ∀ n, cntB (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by show cntB (fun _ => false) n + 0 = 0; rw [cntB_false n]

theorem b2f_md : ∀ fuel m, m < fuel → b2f m = b2f (md 4 m)
  | 0, m, h => absurd h (Nat.not_lt_zero m)
  | fuel + 1, m, h => by
    match m with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | m + 4 =>
      show b2f m = b2f (md 4 (m + 4 * 1))
      rw [LibMod.md_add_mul (show (0 : Nat) < 4 by decide)]
      exact b2f_md fuel m (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)) (Nat.le_of_lt_succ h))

theorem b2f_23 (m : Nat) (h : md 4 m = 2 ∨ md 4 m = 3) : b2f m = true := by
  rw [b2f_md (m + 1) m (Nat.lt_succ_self m)]
  cases h with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

/-- **b2_gates**: n < 500 (r + 1) for any XOR-of-MOD_6 circuit with r gates computing b2. -/
theorem b2_gates (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n)) : n < 500 * (r + 1) := by
  cases Nat.lt_or_ge n (500 * (r + 1)) with
  | inl q => exact q
  | inr q =>
    obtain ⟨z, hz, h23⟩ := LibAccW65ZsPf.w65zs_23 r n a q
    have e := xsF_lt (fun g y => h g (md 6 (sw (a g) y n))) (fun g y => h g (md 6 (sw (a g) y n))) z (fun _ => false) r
      (fun g hg => by
        show h g (md 6 (sw (a g) z n)) = h g (md 6 (sw (a g) (fun _ => false) n))
        rw [hz g hg, sw_false]; rfl)
    rw [hC, hC, cntB_false, b2f_23 _ h23] at e
    exact Bool.noConfusion e

/-- **w65full**: the class statement W65full holds with c = 500. -/
theorem w65full : LibAccW65Full.W65full :=
  ⟨500, fun n t h a _ hC => Nat.le_of_lt (b2_gates n t h a hC)⟩

end LibAccB2Gates

#print axioms LibAccB2Gates.w65full
#print axioms LibAccB2Gates.b2_gates
#print axioms LibAccB2Gates.b2f_23
#print axioms LibAccB2Gates.b2f_md
#print axioms LibAccB2Gates.cntB_false
#print axioms LibAccB2Gates.sw_false
#print axioms LibAccB2Gates.xsF_lt
