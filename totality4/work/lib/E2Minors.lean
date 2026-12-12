/-
  lib/E2Minors.lean — T46 shared library, cycle 631 (G407a): e₂ = sum of principal 2×2 minors (any n).

  Any commutative ring:
    m2 B r s     B_rr B_ss − B_rs B_sr
    e2_minors    e₂(B) = Σ_{r<n} Σ_{s<n} [r < s] m2 B r s       (equals the recursive e₂ of CharQuad, all n)
  Lean 4 core only, no axioms.
-/
import lib.Newton4x4

namespace LibE2Minors
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad

variable {R : Type} (K : CRing R)

def m2 (B : Nat → Nat → R) (r s : Nat) : R := K.add (K.mul (B r r) (B s s)) (K.neg (K.mul (B r s) (B s r)))

def S2m (n : Nat) (B : Nat → Nat → R) : R :=
  sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (m2 K B r s)) (rng n)) (rng n)

theorem e2_minors : ∀ (n : Nat) (B : Nat → Nat → R), e2 K n B = S2m K n B
  | 0, _ => rfl
  | n + 1, B => by
    show K.add (K.add (e2 K n (sh B)) (K.mul (B 0 0) (trace (toSemi K) n (sh B))))
        (K.neg (sum (toSemi K) (fun t => K.mul (B 0 (t + 1)) (B (t + 1) 0)) (rng n))) = S2m K (n + 1) B
    rw [e2_minors n (sh B)]
    unfold S2m
    conv => rhs; rw [LibDetKernel.sum_split0 K n, LibDetKernel.sum_split0 K n (fun s => K.mul (indK (toSemi K) (decide (0 < s))) (m2 K B 0 s))]
    have h00 : K.mul (indK (toSemi K) (decide (0 < 0))) (m2 K B 0 0) = K.zero := by
      rw [decide_eq_false (Nat.lt_irrefl 0)]; exact DetChain.zero_mul' K _
    have h0s : sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (0 < s + 1))) (m2 K B 0 (s + 1))) (rng n)
        = K.add (K.mul (B 0 0) (trace (toSemi K) n (sh B))) (K.neg (sum (toSemi K) (fun t => K.mul (B 0 (t + 1)) (B (t + 1) 0)) (rng n))) := by
      refine Eq.trans (sum_ext (toSemi K) _ (fun s => K.add (K.mul (B 0 0) (B (s + 1) (s + 1))) (K.neg (K.mul (B 0 (s + 1)) (B (s + 1) 0)))) (fun s => by
        rw [decide_eq_true (Nat.succ_pos s)]; unfold m2; show K.mul K.one _ = _
        generalize B 0 0 = a; generalize B (s + 1) (s + 1) = b; generalize B 0 (s + 1) = c; generalize B (s + 1) 0 = d; lib_ring) _) ?_
      refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
      rw [LibSum.sum_neg K]
      exact congr (congrArg K.add (mul_sum (toSemi K) _ _ _).symm) rfl
    have hr : ∀ r, sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r + 1 < s))) (m2 K B (r + 1) s)) (rng (n + 1))
        = sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (m2 K (sh B) r s)) (rng n) := by
      intro r
      rw [LibDetKernel.sum_split0 K n, decide_eq_false (Nat.not_lt_zero _)]
      refine Eq.trans (congrArg (K.add _) (sum_ext (toSemi K) _ (fun s => K.mul (indK (toSemi K) (decide (r < s))) (m2 K (sh B) r s)) (fun s => by
        rw [LibGS.decide_congr (p := r + 1 < s + 1) (q := r < s) Nat.lt_of_succ_lt_succ Nat.succ_lt_succ]; rfl) _)) ?_
      generalize sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (m2 K (sh B) r s)) (rng n) = S
      show K.add (K.mul K.zero _) S = S; generalize m2 K B (r + 1) 0 = z; lib_ring
    rw [h00, h0s, sum_ext (toSemi K) _ _ hr]
    generalize sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (m2 K (sh B) r s)) (rng n)) (rng n) = E
    generalize trace (toSemi K) n (sh B) = T; generalize sum (toSemi K) (fun t => K.mul (B 0 (t + 1)) (B (t + 1) 0)) (rng n) = S
    generalize B 0 0 = a
    lib_ring

end LibE2Minors

#print axioms LibE2Minors.e2_minors
