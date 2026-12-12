/-
  lib/KumNonres.lean — T46 shared library (G1571): the prime-degree Kummer extension of a finite field exists —
  a primitive root (LibPrimRoot) supplies c with c^((Q−1)/r) ≠ 1, removing that hypothesis of LibKumField.kum_field.

    nonres_of_prim   g of order r·m, 0 < m ⇒ g^m ≠ 1
    fermat_all       x^(|U|+1) = x for all x (U = the nonzero elements, x^|U| = 1 on U)
    inv_of_fermat    x ≠ 0 ⇒ x·x^(|U|−1) = 1
    kum_field_ex     F a finite field of characteristic p (U its nonzero elements, |U| + 1 = p^e), r = N + 1 prime,
                     r ∣ |U|  ⇒  ∃ c, kumR N c has no zero divisors, inverses, Fermat x^((|U|+1)^r) = x, characteristic p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KumField
import lib.PrimRoot

namespace LibKumNonres
open DetChain LibRing LibTPoly LibKumRing LibKumFrob LibKumNorm LibKumField

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem nonres_of_prim (g : R) (r m : Nat) (hr : 2 ≤ r) (hm : 0 < m) (hg : LibOrd.IsOrd (LibSum.toSemi K) g (r * m)) :
    pw K g m ≠ K.one := fun e => by
  have hlt : m < r * m := by
    have : 2 * m ≤ r * m := Nat.mul_le_mul_right m hr
    exact Nat.lt_of_lt_of_le (by rw [show 2 * m = m + m by lib_nat]; exact Nat.lt_add_of_pos_right hm) this
  exact hg.2.2 m hm hlt (by rw [LibPrimRoot.pw_eq]; exact e)

variable (U : List R) (hall : ∀ x, x ≠ K.zero → x ∈ U) (hfer : ∀ x, x ∈ U → pw K x U.length = K.one)

include hall hfer in
theorem fermat_all (x : R) : pw K x (U.length + 1) = x := by
  by_cases hx : x = K.zero
  · rw [hx]; show K.mul (pw K K.zero U.length) K.zero = K.zero; generalize pw K K.zero U.length = z; lib_ring
  · show K.mul (pw K x U.length) x = x
    rw [hfer x (hall x hx)]; exact K.one_mul x

omit [DecidableEq R] in
theorem len_succ {x : R} {V : List R} (h : x ∈ V) : ∃ L, V.length = L + 1 := by
  cases V with
  | nil => exact absurd h List.not_mem_nil
  | cons _ t => exact ⟨t.length, rfl⟩

omit [DecidableEq R] in
include hall hfer in
theorem inv_of_fermat (x : R) (hx : x ≠ K.zero) : ∃ y, K.mul x y = K.one := by
  obtain ⟨L, h⟩ := len_succ (hall x hx)
  refine ⟨pw K x L, ?_⟩
  have e := hfer x (hall x hx)
  rw [h] at e
  rw [← e]; show K.mul x (pw K x L) = K.mul (pw K x L) x; exact K.mul_comm _ _

include hall hfer in
/-- **Prime-degree extensions of a finite field exist.** -/
theorem kum_field_ex (hK : NoZD K) (h10 : K.one ≠ K.zero) (hU : LibPoly.Dist U)
    (N : Nat) (hN : 1 ≤ N) (hr : LibZp.Prime1 N) (p1 : Nat) (hp : LibZp.Prime1 p1) (hch : castN K (p1 + 1) = K.zero)
    (e m : Nat) (hQe : U.length + 1 = (p1 + 1) ^ e) (hUm : U.length = (N + 1) * m) :
    ∃ c : R, c ≠ K.zero ∧ NoZD (kumR K N c) ∧ (∀ x, x ≠ (kumR K N c).zero → ∃ y, (kumR K N c).mul x y = (kumR K N c).one) ∧
      (∀ x, pw (kumR K N c) x ((U.length + 1) ^ (N + 1)) = x) ∧ castN (kumR K N c) (p1 + 1) = (kumR K N c).zero := by
  obtain ⟨g, hgU, hg⟩ := LibPrimRoot.prim_root K hK h10 U hU hall hfer
  have hm : 0 < m := by
    cases m with
    | zero =>
      have hl : U.length = 0 := by rw [hUm]; rfl
      have := LibPrimRoot.len_pos K h10 U hall
      rw [hl] at this; exact absurd this (Nat.lt_irrefl 0)
    | succ m => exact Nat.zero_lt_succ m
  rw [hUm] at hg
  have hw1 := nonres_of_prim K g (N + 1) m (Nat.succ_le_succ hN) hm hg
  have hg0 : g ≠ K.zero := fun e0 => by
    have h1 := hfer g hgU
    obtain ⟨L, hl⟩ := len_succ hgU
    rw [e0, hl] at h1
    exact h10 (by rw [← h1]; show K.mul (pw K K.zero L) K.zero = K.zero; generalize pw K K.zero L = z; lib_ring)
  obtain ⟨hz, hi, hf, hc⟩ := kum_field K hK (inv_of_fermat K U hall hfer) N hN hr p1 hp hch e (U.length + 1) m hQe
    (by rw [hUm]; lib_nat) (fermat_all K U hall hfer) g hg0 hw1
  exact ⟨g, hg0, hz, hi, hf, hc⟩

end LibKumNonres

#print axioms LibKumNonres.len_succ
#print axioms LibKumNonres.nonres_of_prim
#print axioms LibKumNonres.fermat_all
#print axioms LibKumNonres.inv_of_fermat
#print axioms LibKumNonres.kum_field_ex
