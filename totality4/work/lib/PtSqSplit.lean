/-
  lib/PtSqSplit.lean — T46 shared library: in a ring of characteristic p = 2m + 1 without zero divisors (1 ≠ 0)
  the nonzero squares split x^m − 1:  x^m − 1 = Π_{i=1}^m (x − i²).
    sql n          [n², …, 1²]
    dist_sql       n ≤ m ⇒ distinct
    root_sq        (i²)^m = 1 for 0 < i < p
    m_pos          m ≥ 1
    sq_split       x^m − 1 = Π_{i=1}^m (x − i²)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SqDistinct

namespace LibPtSqSplit
open DetChain LibRing LibPoly LibPolyCRing LibPolyEv LibPtRoots LibPtMonicProd LibWilsonRing

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- [castN n ², …, castN 1 ²]. -/
def sql : Nat → List R
  | 0 => []
  | n + 1 => K.mul (castN K (n + 1)) (castN K (n + 1)) :: sql n

omit [DecidableEq R] in
theorem len_sql : ∀ n, (sql K n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_sql n)

omit [DecidableEq R] in
theorem mem_sql : ∀ (n : Nat) (b : R), b ∈ sql K n → ∃ i, 0 < i ∧ i ≤ n ∧ b = K.mul (castN K i) (castN K i)
  | 0, _, h => nomatch h
  | n + 1, b, h => by
    cases h with
    | head => exact ⟨n + 1, Nat.zero_lt_succ n, Nat.le_refl _, rfl⟩
    | tail _ h' =>
      obtain ⟨i, h0, hi, e⟩ := mem_sql n b h'
      exact ⟨i, h0, Nat.le_succ_of_le hi, e⟩

variable (m : Nat) (hp : LibZp.Prime1 (m + m)) (hc : castN K (m + m + 1) = K.zero)

omit [DecidableEq R] in
include hp hc in
theorem dist_sql (hK : NoZD K) (h10 : K.one ≠ K.zero) : ∀ n, n ≤ m → Dist (sql K n)
  | 0, _ => trivial
  | n + 1, hn => by
    refine ⟨fun b hb => ?_, dist_sql hK h10 n (Nat.le_of_succ_le hn)⟩
    obtain ⟨i, h0, hi, e⟩ := mem_sql K n b hb
    obtain ⟨d, hd⟩ := Nat.le.dest hi
    rw [e]
    have hn' : n + 1 = i + (d + 1) := by rw [← hd]; lib_nat
    rw [hn']
    exact LibSqDistinct.sq_distinct K m hp hc hK h10 i d h0 (by rw [← hn']; exact hn)

omit [DecidableEq R] in
include hp hc in
theorem root_sq (hK : NoZD K) (h10 : K.one ≠ K.zero) (i : Nat) (h0 : 0 < i) (hi : i < m + m + 1) :
    pw K (K.mul (castN K i) (castN K i)) m = K.one := by
  rw [LibEuler.mul_pw_r, ← LibEuler.pw_add_r]
  exact LibFermatRing.fermat_castN K (m + m) hp hc hK h10 i h0 hi

omit [DecidableEq R] in
include hc in
theorem m_pos (h10 : K.one ≠ K.zero) : ∃ m', m = m' + 1 := by
  obtain ⟨k', hk⟩ := LibPtXpX.p_ge_two K (m + m) hc h10
  cases m with
  | zero => exact absurd hk (fun h => Nat.noConfusion h)
  | succ m' => exact ⟨m', rfl⟩

include hp hc in
/-- **x^m − 1 = Π_{i=1}^m (x − i²)** for p = 2m + 1. -/
theorem sq_split (hK : NoZD K) (h10 : K.one ≠ K.zero) : xm1 K m = prodLin K (sql K m) := by
  obtain ⟨m', hm⟩ := m_pos K m hc h10
  have hmon : Monic K m (xm1 K m) := by rw [hm]; exact monic_xm1 K h10 m'
  exact LibPtSplit.split_monic K hK h10 m (xm1 K m) hmon (sql K m)
    (dist_sql K m hp hc hK h10 m (Nat.le_refl _)) (len_sql K m)
    (fun a ha => by
      obtain ⟨i, h0, hi, e⟩ := mem_sql K m a ha
      rw [e, evP_xm1, root_sq K m hp hc hK h10 i h0
        (Nat.lt_succ_of_le (Nat.le_trans hi (Nat.le_add_left m m)))]; lib_ring)

end LibPtSqSplit

#print axioms LibPtSqSplit.len_sql
#print axioms LibPtSqSplit.mem_sql
#print axioms LibPtSqSplit.dist_sql
#print axioms LibPtSqSplit.root_sq
#print axioms LibPtSqSplit.m_pos
#print axioms LibPtSqSplit.sq_split
