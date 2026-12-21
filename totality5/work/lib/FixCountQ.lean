/-
  lib/FixCountQ.lean — T46 shared library: at most q elements satisfy a^q = a, q = p^(e+1), in a ring of
  characteristic p without zero divisors (1 ≠ 0).
    q_ge_two     q = q' + 2
    len_xqx      x^q − x has q + 1 coefficients
    fix_count    distinct a_1, …, a_n with a_i^q = a_i ⇒ n ≤ q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FreSum

namespace LibFixCountQ
open DetChain LibRing LibPoly LibSylvRes LibPolyCRing LibPolyEv LibPtMonicProd LibPtXpX

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hc : castN K (k + 1) = K.zero)

omit [DecidableEq R] in
include hc in
theorem q_ge_two (h10 : K.one ≠ K.zero) (e : Nat) : ∃ q', (k + 1) ^ (e + 1) = q' + 2 := by
  obtain ⟨k', hk⟩ := p_ge_two K k hc h10
  obtain ⟨m, hm⟩ := LibFixSubring.pos_pow k e
  refine ⟨m * (k' + 2) + k', ?_⟩
  rw [show (k + 1) ^ (e + 1) = (k + 1) ^ e * (k + 1) from rfl, hm, hk]; lib_nat

include hc in
theorem monic_xqx (h10 : K.one ≠ K.zero) (e : Nat) : Monic K ((k + 1) ^ (e + 1)) (xpx K ((k + 1) ^ (e + 1))) := by
  obtain ⟨q', hq⟩ := q_ge_two K k hc h10 e
  rw [hq]; exact monic_xpx K h10 q'

include hc in
/-- **At most q solutions of a^q = a.** -/
theorem fix_count (hK : NoZD K) (h10 : K.one ≠ K.zero) (e : Nat) (l : List R) (hd : Dist l)
    (hl : ∀ a, a ∈ l → LibFixSubring.Fix K k (e + 1) a) : l.length ≤ (k + 1) ^ (e + 1) := by
  have hm := monic_xqx K k hc h10 e
  have hlen := LibPtDivUnique.len_monic K h10 _ _ hm.1 hm.2
  have hb := LibPtRootBound.root_bound K hK h10 _ (LibPtGcdMonic.monic_ne_zero K h10 _ _ hm) l hd
    (fun a ha => LibPtXqX.root_of_fix K k (e + 1) a (hl a ha))
  rw [hlen] at hb
  exact Nat.le_of_succ_le_succ hb

end LibFixCountQ

#print axioms LibFixCountQ.q_ge_two
#print axioms LibFixCountQ.monic_xqx
#print axioms LibFixCountQ.fix_count
