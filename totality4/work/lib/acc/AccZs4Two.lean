/-
  lib/acc/AccZs4Two.lean — T46 shared library, P vs NP cell 5' (round 1370, route M of W67: reduction of zs4_hard).
  zs4_two: if a vector family g (n vectors in (Z/6)^B, coordinates t < B) has two disjoint 0/1 selections P, Q, each
  summing to 0 mod 6 in every coordinate and each of size not 0 mod 4, then some 0/1 selection sums to 0 mod 6 in every
  coordinate and has size 2 or 3 mod 4 (P or Q itself, or P + Q when both sizes are 1 mod 4). So zs4_hard reduces to:
  long families have two disjoint zero-sum blocks of size not 0 mod 4 (the open step zs4_core, PNP_MAG round 1370).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZs4Q
namespace LibAccZs4Two
set_option autoImplicit false
open LibMod (md md_add)
open LibAccCoverB (sumN sum_add)

theorem rdist (a b c : Nat) : (a + b) * c = a * c + b * c := by lib_nat

/-- a 0/1 selection of [0, n) whose sum is 0 mod 6 in every coordinate t < B. -/
def ZS (n B : Nat) (g : Nat → Nat → Nat) (P : Nat → Nat) : Prop :=
  (∀ j, P j ≤ 1) ∧ ∀ t, t < B → md 6 (sumN (fun j => P j * g t j) n) = 0

theorem zs_add (n B : Nat) (g : Nat → Nat → Nat) (P Q : Nat → Nat) (hd : ∀ j, P j + Q j ≤ 1)
    (hP : ZS n B g P) (hQ : ZS n B g Q) : ZS n B g (fun j => P j + Q j) := by
  refine ⟨hd, fun t ht => ?_⟩
  have e : sumN (fun j => (P j + Q j) * g t j) n = sumN (fun j => P j * g t j + Q j * g t j) n :=
    LibAccTernPar.sum_congr _ _ n (fun j _ => rdist (P j) (Q j) (g t j))
  rw [e, sum_add, md_add (by decide), hP.2 t ht, hQ.2 t ht]
  rfl

/-- the two-block reduction. -/
theorem zs4_two (n B : Nat) (g : Nat → Nat → Nat) (P Q : Nat → Nat) (hd : ∀ j, P j + Q j ≤ 1)
    (hP : ZS n B g P) (hQ : ZS n B g Q) (hp0 : md 4 (sumN P n) ≠ 0) (hq0 : md 4 (sumN Q n) ≠ 0) :
    Exists fun R : Nat → Nat => ZS n B g R ∧ (md 4 (sumN R n) = 2 ∨ md 4 (sumN R n) = 3) := by
  have lt4 : ∀ a, md 4 a < 4 := fun a => LibMod.md_lt (by decide) a
  have cs : ∀ v, v < 4 → v ≠ 0 → v = 1 ∨ v = 2 ∨ v = 3 := fun v hv h0 => by
    match v, hv with
    | 0, _ => exact absurd rfl h0
    | 1, _ => exact Or.inl rfl
    | 2, _ => exact Or.inr (Or.inl rfl)
    | 3, _ => exact Or.inr (Or.inr rfl)
    | k + 4, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 4 k))
  cases cs _ (lt4 _) hp0 with
  | inr h => exact ⟨P, hP, h⟩
  | inl h1 =>
    cases cs _ (lt4 _) hq0 with
    | inr h => exact ⟨Q, hQ, h⟩
    | inl h2 =>
      refine ⟨fun j => P j + Q j, zs_add n B g P Q hd hP hQ, Or.inl ?_⟩
      rw [sum_add, md_add (by decide), h1, h2]
      rfl

end LibAccZs4Two

#print axioms LibAccZs4Two.zs4_two
#print axioms LibAccZs4Two.zs_add
#print axioms LibAccZs4Two.rdist
