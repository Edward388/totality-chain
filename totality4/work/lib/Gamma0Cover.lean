/-
  lib/Gamma0Cover.lean — T46 shared library: the n + 1 representatives of lib/Gamma0Coset cover SL_2(ℤ) when n = p
  is prime, so Gamma_0(p) has exactly p + 1 right cosets, represented by S and [[1, 0], [j, 1]], 0 ≤ j < p.
    cover_div      N | d_M ⇒ M ~ S                (any commutative ring; the inverse of c is −b)
    e21_shift      [[1, 0], [x, 1]] ~ [[1, 0], [x + N t, 1]]
    cover_unit     over ℤ, n ≥ 1: d_M u ≡ 1 mod n ⇒ M ~ [[1, 0], [j, 1]] for some 0 ≤ j < n
    div_or_not     over ℤ: n | d or ¬ n | d (by the remainder of lib/HeckeRep, no classical logic)
    cover_prime    p prime: every M of det 1 is ~ S or ~ [[1, 0], [j, 1]] with 0 ≤ j < p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Gamma0Coset
import lib.HeckeRep
import lib.Chi11

namespace LibGamma0Cover
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibGamma0 LibGamma0Coset

section gen
variable {R : Type} (K : CRing R) (N : R)

theorem cover_div {M : M2 R} (hM : det2 K M = K.one) (h : dv K N M.m11) : Rel K N M (sR K K.zero) := by
  obtain ⟨k, hk⟩ := h
  refine (coset_iff K N hM (det_sR K _)).2 ⟨K.neg k, ?_⟩
  show K.add (K.mul M.m10 K.zero) (K.neg (K.mul M.m11 K.one)) = _
  rw [hk]; lib_ring

theorem e21_shift (x t : R) : Rel K N (e21 K x) (e21 K (K.add x (K.mul N t))) := by
  refine (coset_iff K N (det_e21 K _) (det_e21 K _)).2 ⟨K.neg t, ?_⟩
  show K.add (K.mul x K.one) (K.neg (K.mul K.one (K.add x (K.mul N t)))) = _
  lib_ring
end gen

section int
open LibHeckeRep

theorem cover_unit (n : Nat) {M : M2 Int} (hM : det2 Z M = Z.one) (u t : Int)
    (hu : Z.mul M.m11 u = Z.add Z.one (Z.mul ((n + 1 : Nat) : Int) t)) :
    ∃ j : Nat, j < n + 1 ∧ Rel Z ((n + 1 : Nat) : Int) M (e21 Z (j : Int)) := by
  obtain ⟨k, B, hB, hk⟩ := red_b (Z.mul M.m10 u) (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  refine ⟨B, hB, coset_trans Z _ (det_e21 Z _) (rep_e21 Z _ hM u t hu) ?_⟩
  have e := e21_shift Z ((n + 1 : Nat) : Int) (Z.mul M.m10 u) k
  have : Z.add (Z.mul M.m10 u) (Z.mul ((n + 1 : Nat) : Int) k) = (B : Int) := by
    rw [← hk]; lib_ring
  rw [this] at e; exact e

theorem div_or_not (n : Nat) (d : Int) :
    dv Z ((n + 1 : Nat) : Int) d ∨ ¬ LibGcd.IDv ((n + 1 : Nat) : Int) d := by
  obtain ⟨k, B, hB, hk⟩ := red_b d (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  cases B with
  | zero =>
    refine Or.inl ⟨Z.neg k, ?_⟩
    have hk' : Z.add d (Z.mul k ((n + 1 : Nat) : Int)) = Z.zero := hk
    calc d = Z.add (Z.add d (Z.mul k ((n + 1 : Nat) : Int))) (Z.mul ((n + 1 : Nat) : Int) (Z.neg k)) := by lib_ring
      _ = _ := by rw [hk']; lib_ring
  | succ B' =>
    refine Or.inr (fun ⟨c, hc⟩ => ?_)
    have hc' : d = Z.mul ((n + 1 : Nat) : Int) c := hc
    have e : ((B' + 1 : Nat) : Int) = Z.mul ((n + 1 : Nat) : Int) (Z.add c k) := by
      rw [← hk, hc']; lib_ring
    exact Nat.noConfusion (small_mult (n + 1) (B' + 1) _ e hB)

/-- **Gamma_0(p) has p + 1 right cosets**: every det-1 matrix is equivalent to S or to some [[1, 0], [j, 1]]. -/
theorem cover_prime (n : Nat) (hP : ∀ d, d ∣ n + 1 → d = 1 ∨ d = n + 1) {M : M2 Int} (hM : det2 Z M = Z.one) :
    Rel Z ((n + 1 : Nat) : Int) M (sR Z Z.zero) ∨
      ∃ j : Nat, j < n + 1 ∧ Rel Z ((n + 1 : Nat) : Int) M (e21 Z (j : Int)) := by
  cases div_or_not n M.m11 with
  | inl h => exact Or.inl (cover_div Z _ hM h)
  | inr h =>
    obtain ⟨w, c, hc⟩ := LibChi11.inv_mod (p := n + 1) hP h
    have e : Z.add (Z.mul w M.m11) (Z.neg Z.one) = Z.mul ((n + 1 : Nat) : Int) c := hc
    refine Or.inr (cover_unit n hM w c ?_)
    calc Z.mul M.m11 w = Z.add (Z.add (Z.mul w M.m11) (Z.neg Z.one)) Z.one := by lib_ring
      _ = _ := by rw [e]; lib_ring
end int

end LibGamma0Cover

#print axioms LibGamma0Cover.cover_div
#print axioms LibGamma0Cover.e21_shift
#print axioms LibGamma0Cover.cover_unit
#print axioms LibGamma0Cover.div_or_not
#print axioms LibGamma0Cover.cover_prime
