/-
  lib/acc/AccPairAbs.lean — T46 shared library, P vs NP cell 5' (round 491, the block-pair argument for any depth).
  Abstract form: a circuit whose output is T (sum over top gates g of h g (G g x mod m) mod m), with arbitrary
  sub-circuits G g, cannot compute the inner product of two blocks of m inputs (others zero) if every top gate is
  one-sided: its value mod m does not depend on block c (isA) or does not depend on block b (pair_abs). The depth-3
  and depth-2 statements (AccPairModM, AccPairModM3) are instances; for deeper circuits it reduces the lower bound
  to a one-sidedness invariant per layer.
    pair_abs
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairModM3
namespace LibAccPairAbs
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add)
open LibAccRowSig (cond_split)
open LibAccPairTouch (ipB uv ip_ev ip_zero)
open LibAccPairModM (embM)

/-- **No one-sided top layer computes a block inner product.** -/
theorem pair_abs (m : Nat) (hpos : 0 < m) (r : Nat) (G : Nat → (Nat → Bool) → Nat) (h : Nat → Nat → Nat)
    (T : Nat → Bool) (b c : Nat) (isA : Nat → Bool)
    (hA : ∀ g, g < r → isA g = true → ∀ w z z' : Nat → Bool,
      md m (G g (embM m b c w z)) = md m (G g (embM m b c w z')))
    (hB : ∀ g, g < r → isA g = false → ∀ w w' z : Nat → Bool,
      md m (G g (embM m b c w z)) = md m (G g (embM m b c w' z)))
    (hc : ∀ y z : Nat → Bool, T (md m (gsum (fun g => h g (md m (G g (embM m b c y z)))) r)) = ipB y z m) : False := by
  let Z0 : Nat → Bool := fun _ => false
  let As : (Nat → Bool) → Nat := fun w => gsum (fun g => cond (isA g) (h g (md m (G g (embM m b c w Z0)))) 0) r
  let Rs : (Nat → Bool) → (Nat → Bool) → Nat := fun w z =>
    gsum (fun g => cond (isA g) 0 (h g (md m (G g (embM m b c w z))))) r
  have key : ∀ w z : Nat → Bool, gsum (fun g => h g (md m (G g (embM m b c w z)))) r = As w + Rs w z := by
    intro w z
    show _ = gsum _ r + gsum _ r
    rw [← gsum_add]
    apply gsum_congr
    intro g hg
    rw [← cond_split]
    cases ha : isA g
    · rfl
    · show h g (md m (G g (embM m b c w z))) = h g (md m (G g (embM m b c w Z0)))
      rw [hA g hg ha w z Z0]
  have rest : ∀ y y' z : Nat → Bool, Rs y z = Rs y' z := by
    intro y y' z
    apply gsum_congr
    intro g hg
    cases ha : isA g
    · show h g (md m (G g (embM m b c y z))) = h g (md m (G g (embM m b c y' z)))
      rw [hB g hg ha y y' z]
    · rfl
  have rows : ∀ y y' z : Nat → Bool, md m (As y) = md m (As y') → ipB y z m = ipB y' z m := by
    intro y y' z he
    rw [← hc y z, ← hc y' z, key y z, key y' z, rest y y' z, md_add hpos, he, ← md_add hpos]
  obtain ⟨i, j, hij, hjm, heq⟩ := LibAccPhpEq.php_eq m (fun i => md m (As (uv i))) (fun i _ => md_lt hpos _)
  match j, hij, hjm with
  | 0, h0, _ => exact absurd h0 (Nat.not_lt_zero i)
  | j' + 1, hij', hjm' =>
    have r1 := rows (uv i) (uv (j' + 1)) (fun s => Nat.beq s j') heq
    have v2 : ipB (uv (j' + 1)) (fun s => Nat.beq s j') m = true := by
      show ipB (fun s => Nat.beq s j') (fun s => Nat.beq s j') m = true
      rw [ip_ev, LibAccSignQ.blt_lt (Nat.lt_of_succ_le hjm'), LibMod.beq_self]; rfl
    have v1 : ipB (uv i) (fun s => Nat.beq s j') m = false := by
      match i, hij' with
      | 0, _ => exact ip_zero _ m
      | i' + 1, hi =>
        show ipB (fun s => Nat.beq s i') (fun s => Nat.beq s j') m = false
        rw [ip_ev, LibAccMod2Affine.beq_ne (Nat.ne_of_lt (Nat.lt_of_succ_lt_succ hi)), Bool.and_false]
    rw [v1, v2] at r1
    exact Bool.noConfusion r1

end LibAccPairAbs

#print axioms LibAccPairAbs.pair_abs
