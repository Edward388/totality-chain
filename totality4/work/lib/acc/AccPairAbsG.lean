/-
  lib/acc/AccPairAbsG.lean — T46 shared library, P vs NP cell 5' (round 506, block size apart from the modulus).
  AccPairAbs.pair_abs with the block embedding left abstract (any E w z) and the inner product of length L >= m:
  a top T(sum_g h_g(G_g x mod m) mod m) whose gates each ignore one side of E cannot compute ipB y z L
  (pair_absG). With blocks of B >= m bits this gives the block-pair bound for top modulus m; for B < m it can fail
  (AccPairNoMod).
    pair_absG
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairAbs
namespace LibAccPairAbsG
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add)
open LibAccRowSig (cond_split)
open LibAccPairTouch (ipB uv ip_ev ip_zero)

/-- **No one-sided top layer computes an inner product of length L ≥ m, for any embedding E.** -/
theorem pair_absG (m L : Nat) (hpos : 0 < m) (hmL : m ≤ L) (E : (Nat → Bool) → (Nat → Bool) → Nat → Bool) (r : Nat) (G : Nat → (Nat → Bool) → Nat) (h : Nat → Nat → Nat)
    (T : Nat → Bool) (isA : Nat → Bool)
    (hA : ∀ g, g < r → isA g = true → ∀ w z z' : Nat → Bool,
      md m (G g (E w z)) = md m (G g (E w z')))
    (hB : ∀ g, g < r → isA g = false → ∀ w w' z : Nat → Bool,
      md m (G g (E w z)) = md m (G g (E w' z)))
    (hc : ∀ y z : Nat → Bool, T (md m (gsum (fun g => h g (md m (G g (E y z)))) r)) = ipB y z L) : False := by
  let Z0 : Nat → Bool := fun _ => false
  let As : (Nat → Bool) → Nat := fun w => gsum (fun g => cond (isA g) (h g (md m (G g (E w Z0)))) 0) r
  let Rs : (Nat → Bool) → (Nat → Bool) → Nat := fun w z =>
    gsum (fun g => cond (isA g) 0 (h g (md m (G g (E w z))))) r
  have key : ∀ w z : Nat → Bool, gsum (fun g => h g (md m (G g (E w z)))) r = As w + Rs w z := by
    intro w z
    show _ = gsum _ r + gsum _ r
    rw [← gsum_add]
    apply gsum_congr
    intro g hg
    rw [← cond_split]
    cases ha : isA g
    · rfl
    · show h g (md m (G g (E w z))) = h g (md m (G g (E w Z0)))
      rw [hA g hg ha w z Z0]
  have rest : ∀ y y' z : Nat → Bool, Rs y z = Rs y' z := by
    intro y y' z
    apply gsum_congr
    intro g hg
    cases ha : isA g
    · show h g (md m (G g (E y z))) = h g (md m (G g (E y' z)))
      rw [hB g hg ha y y' z]
    · rfl
  have rows : ∀ y y' z : Nat → Bool, md m (As y) = md m (As y') → ipB y z L = ipB y' z L := by
    intro y y' z he
    rw [← hc y z, ← hc y' z, key y z, key y' z, rest y y' z, md_add hpos, he, ← md_add hpos]
  obtain ⟨i, j, hij, hjm, heq⟩ := LibAccPhpEq.php_eq m (fun i => md m (As (uv i))) (fun i _ => md_lt hpos _)
  match j, hij, hjm with
  | 0, h0, _ => exact absurd h0 (Nat.not_lt_zero i)
  | j' + 1, hij', hjm' =>
    have r1 := rows (uv i) (uv (j' + 1)) (fun s => Nat.beq s j') heq
    have v2 : ipB (uv (j' + 1)) (fun s => Nat.beq s j') L = true := by
      show ipB (fun s => Nat.beq s j') (fun s => Nat.beq s j') L = true
      rw [ip_ev, LibAccSignQ.blt_lt (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hjm') hmL), LibMod.beq_self]; rfl
    have v1 : ipB (uv i) (fun s => Nat.beq s j') L = false := by
      match i, hij' with
      | 0, _ => exact ip_zero _ L
      | i' + 1, hi =>
        show ipB (fun s => Nat.beq s i') (fun s => Nat.beq s j') L = false
        rw [ip_ev, LibAccMod2Affine.beq_ne (Nat.ne_of_lt (Nat.lt_of_succ_lt_succ hi)), Bool.and_false]
    rw [v1, v2] at r1
    exact Bool.noConfusion r1

end LibAccPairAbsG

#print axioms LibAccPairAbsG.pair_absG
