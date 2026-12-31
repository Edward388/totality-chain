/-
  lib/acc/AccUnc3.lean — T46 shared library, P vs NP cell 5' (round 1188, ladder U1 of slice_unc).
  Uncertainty principle for Z3-valued functions on {0,1}^n with the plus/minus-1 Walsh transform wal:
    unc3: if F is nonzero at some input of length n, then 2^n <= |supp F| * |supp (wal n F)|.
  Proof by induction on the first coordinate: F = (F0, F1), wal F = (W0 + W1, W0 - W1); if one half vanishes the
  spectrum doubles, otherwise each spectrum point of either half survives in one of the two sums (nz_pm, 2 is a unit).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSpars
namespace LibAccUnc3
open LibAccSpars

/-- The field with three elements. -/
inductive Z3 | z0 | z1 | z2
open Z3

def add : Z3 → Z3 → Z3
  | z0, z0 => z0
  | z0, z1 => z1
  | z0, z2 => z2
  | z1, z0 => z1
  | z2, z0 => z2
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z1 => z0
  | z2, z2 => z1

def neg : Z3 → Z3
  | z0 => z0
  | z1 => z2
  | z2 => z1

def sub (a b : Z3) : Z3 := add a (neg b)

/-- 1 if nonzero. -/
def nz : Z3 → Nat
  | z0 => 0
  | z1 => 1
  | z2 => 1

/-- Walsh transform over Z3 (characters plus or minus 1), by the last-added (first) coordinate. -/
def wal : Nat → (List Bool → Z3) → List Bool → Z3
  | 0, F, _ => F []
  | _ + 1, _, [] => z0
  | n + 1, F, b :: m => cond b (sub (wal n (fun x => F (false :: x)) m) (wal n (fun x => F (true :: x)) m))
      (add (wal n (fun x => F (false :: x)) m) (wal n (fun x => F (true :: x)) m))

theorem wal_zero : ∀ (n : Nat) (F : List Bool → Z3), (∀ x, x.length = n → F x = z0) → ∀ m, wal n F m = z0
  | 0, _, h, _ => h [] rfl
  | _ + 1, _, _, [] => rfl
  | n + 1, F, h, b :: m => by
    have h0 := wal_zero n (fun x => F (false :: x)) (fun x hx => h (false :: x) (congrArg (· + 1) hx)) m
    have h1 := wal_zero n (fun x => F (true :: x)) (fun x hx => h (true :: x) (congrArg (· + 1) hx)) m
    show cond b (sub (wal n (fun x => F (false :: x)) m) (wal n (fun x => F (true :: x)) m))
      (add (wal n (fun x => F (false :: x)) m) (wal n (fun x => F (true :: x)) m)) = z0
    rw [h0, h1]; cases b <;> rfl

theorem sumN_eq_zero : ∀ (n : Nat) (F : List Bool → Nat), sumN n F = 0 → ∀ x, x.length = n → F x = 0
  | 0, _, h, [], _ => h
  | 0, _, _, _ :: _, hx => Nat.noConfusion hx
  | _ + 1, _, _, [], hx => Nat.noConfusion hx
  | n + 1, F, h, b :: x, hx => by
    have h' : sumN n (fun x => F (false :: x)) + sumN n (fun x => F (true :: x)) = 0 := h
    have hb : sumN n (fun x => F (true :: x)) = 0 := by
      revert h'; generalize sumN n (fun x => F (true :: x)) = q; intro h'
      cases q with
      | zero => rfl
      | succ q => exact Nat.noConfusion h'
    have ha : sumN n (fun x => F (false :: x)) = 0 := by rw [hb] at h'; exact h'
    cases b
    · exact sumN_eq_zero n (fun x => F (false :: x)) ha x (Nat.succ.inj hx)
    · exact sumN_eq_zero n (fun x => F (true :: x)) hb x (Nat.succ.inj hx)

theorem nz_pm (a b : Z3) : nz a ≤ nz (add a b) + nz (sub a b) ∧ nz b ≤ nz (add a b) + nz (sub a b) := by
  cases a <;> cases b <;> exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

def supp (n : Nat) (F : List Bool → Z3) : Nat := sumN n (fun x => nz (F x))

theorem nz_zero : ∀ (a : Z3), nz a = 0 → a = z0
  | z0, _ => rfl
  | z1, h => Nat.noConfusion h
  | z2, h => Nat.noConfusion h

theorem two_pow (n : Nat) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  show 2 ^ n * 2 = 2 ^ n + 2 ^ n
  generalize 2 ^ n = z; lib_nat

/-- **Uncertainty over Z3.** If F is nonzero somewhere on inputs of length n, then
    2^n <= |supp F| * |supp (wal F)|. -/
theorem unc3 : ∀ (n : Nat) (F : List Bool → Z3), 1 ≤ supp n F → 2 ^ n ≤ supp n F * supp n (wal n F)
  | 0, F, h => by
    show 1 ≤ nz (F []) * nz (F [])
    have h' : 1 ≤ nz (F []) := h
    revert h'
    generalize F [] = a
    intro h'
    cases a
    · exact absurd h' (Nat.not_succ_le_zero 0)
    · exact Nat.le_refl 1
    · exact Nat.le_refl 1
  | n + 1, F, h => by
    have eS : supp (n + 1) (wal (n + 1) F) = sumN n (fun m => nz (add (wal n (fun x => F (false :: x)) m)
        (wal n (fun x => F (true :: x)) m)) + nz (sub (wal n (fun x => F (false :: x)) m) (wal n (fun x => F (true :: x)) m))) :=
      (sumN_add n _ _).symm
    have eA : supp (n + 1) F = supp n (fun x => F (false :: x)) + supp n (fun x => F (true :: x)) := rfl
    rw [eS, eA, two_pow]
    rw [eA] at h
    have ih0 := unc3 n (fun x => F (false :: x))
    have ih1 := unc3 n (fun x => F (true :: x))
    revert h ih0 ih1
    unfold supp
    generalize hW0 : wal n (fun x => F (false :: x)) = W0
    generalize hW1 : wal n (fun x => F (true :: x)) = W1
    generalize ha0 : sumN n (fun x => nz (F (false :: x))) = a0
    generalize ha1 : sumN n (fun x => nz (F (true :: x))) = a1
    intro h ih0 ih1
    match a0, a1, ha0, ha1, h with
    | 0, 0, _, _, h => exact absurd h (Nat.not_succ_le_zero 0)
    | a0 + 1, 0, _, ha1, _ =>
      have hz : ∀ x, x.length = n → F (true :: x) = z0 := fun x hx => nz_zero _ (sumN_eq_zero n _ ha1 x hx)
      have hw : ∀ m, W1 m = z0 := fun m => by rw [← hW1]; exact wal_zero n _ hz m
      have e : sumN n (fun m => nz (add (W0 m) (W1 m)) + nz (sub (W0 m) (W1 m))) =
          sumN n (fun m => nz (W0 m)) + sumN n (fun m => nz (W0 m)) := by
        rw [← sumN_add]
        exact sumN_congr n _ _ (fun m _ => by rw [hw m]; cases W0 m <;> rfl)
      rw [e]
      have i0 := ih0 (Nat.succ_le_succ (Nat.zero_le a0))
      rw [← hW0] at i0 ⊢
      revert i0
      generalize sumN n (fun m => nz (wal n (fun x => F (false :: x)) m)) = b0
      intro i0
      have e2 : (a0 + 1 + 0) * (b0 + b0) = (a0 + 1) * b0 + (a0 + 1) * b0 := by generalize a0 + 1 = c; lib_nat
      rw [e2]
      exact Nat.add_le_add i0 i0
    | 0, a1 + 1, ha0, _, _ =>
      have hz : ∀ x, x.length = n → F (false :: x) = z0 := fun x hx => nz_zero _ (sumN_eq_zero n _ ha0 x hx)
      have hw : ∀ m, W0 m = z0 := fun m => by rw [← hW0]; exact wal_zero n _ hz m
      have e : sumN n (fun m => nz (add (W0 m) (W1 m)) + nz (sub (W0 m) (W1 m))) =
          sumN n (fun m => nz (W1 m)) + sumN n (fun m => nz (W1 m)) := by
        rw [← sumN_add]
        exact sumN_congr n _ _ (fun m _ => by rw [hw m]; cases W1 m <;> rfl)
      rw [e]
      have i1 := ih1 (Nat.succ_le_succ (Nat.zero_le a1))
      rw [← hW1] at i1 ⊢
      revert i1
      generalize sumN n (fun m => nz (wal n (fun x => F (true :: x)) m)) = b1
      intro i1
      have e2 : (0 + (a1 + 1)) * (b1 + b1) = (a1 + 1) * b1 + (a1 + 1) * b1 := by generalize a1 + 1 = c; lib_nat
      rw [e2]
      exact Nat.add_le_add i1 i1
    | a0 + 1, a1 + 1, _, _, _ =>
      have i0 := ih0 (Nat.succ_le_succ (Nat.zero_le a0))
      have i1 := ih1 (Nat.succ_le_succ (Nat.zero_le a1))
      have s0 : sumN n (fun m => nz (W0 m)) ≤ sumN n (fun m => nz (add (W0 m) (W1 m)) + nz (sub (W0 m) (W1 m))) :=
        sumN_le n _ _ (fun m _ => (nz_pm (W0 m) (W1 m)).1)
      have s1 : sumN n (fun m => nz (W1 m)) ≤ sumN n (fun m => nz (add (W0 m) (W1 m)) + nz (sub (W0 m) (W1 m))) :=
        sumN_le n _ _ (fun m _ => (nz_pm (W0 m) (W1 m)).2)
      revert i0 i1 s0 s1
      generalize sumN n (fun m => nz (add (W0 m) (W1 m)) + nz (sub (W0 m) (W1 m))) = S
      generalize sumN n (fun m => nz (W0 m)) = b0
      generalize sumN n (fun m => nz (W1 m)) = b1
      intro i0 i1 s0 s1
      have e2 : (a0 + 1 + (a1 + 1)) * S = (a0 + 1) * S + (a1 + 1) * S := by
        generalize a0 + 1 = c; generalize a1 + 1 = d; lib_nat
      rw [e2]
      exact Nat.add_le_add (Nat.le_trans i0 (Nat.mul_le_mul_left _ s0)) (Nat.le_trans i1 (Nat.mul_le_mul_left _ s1))

end LibAccUnc3

#print axioms LibAccUnc3.unc3
#print axioms LibAccUnc3.wal_zero
#print axioms LibAccUnc3.sumN_eq_zero
#print axioms LibAccUnc3.nz_pm
#print axioms LibAccUnc3.nz_zero
#print axioms LibAccUnc3.two_pow
