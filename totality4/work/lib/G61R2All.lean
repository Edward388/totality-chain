/-
  lib/G61R2All.lean — T46 shared library (G1374k, L6 end): the symmetrized grid coefficients vanish at every grid point.

    symQ_all   i, j ≤ n+1  ⇒  symQ′ n i j (n+1−i) (n+1−j) = 0
    symU_all   x ≤ n, y ≤ n+2  ⇒  symU′ n x y (n−x) (n+2−y) = 0
  (from the fundamental-domain lemmas of G61R2Fund by the reflection/transposition symmetries of G61R2Sym).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.G61R2Fund

namespace LibG61R2All
open DetChain LibRing LibG61R2Pt LibG61R2Sym LibG61R2Fund

variable {R : Type} (K : CRing R)

/-- i ≤ N and ¬ (i + i ≤ N) ⇒ (N − i) + (N − i) ≤ N. -/
theorem refl_half (N i : Nat) (hi : i ≤ N) (h : ¬ (i + i ≤ N)) : (N - i) + (N - i) ≤ N := by
  obtain ⟨k, hk⟩ := LibMacMahon.exists_add hi
  rw [hk, LibMacMahon.sub_left' i k]
  have hlt : k < i := by
    apply Nat.lt_of_not_le; intro hle; apply h
    rw [hk]; exact Nat.add_le_add_left hle i
  exact Nat.add_le_add_right (Nat.le_of_lt hlt) k

theorem symQ_half (n i j : Nat) (hi : i + i ≤ n + 1) (hj : j + j ≤ n + 1) :
    symQ' K n i j (n + 1 - i) (n + 1 - j) = K.zero := by
  cases Nat.le_total i j with
  | inl hij =>
    obtain ⟨d, hd⟩ := LibMacMahon.exists_add hij
    obtain ⟨e, he⟩ := LibMacMahon.exists_add hj
    subst hd
    exact symQ_fund K n i d e he
  | inr hji =>
    obtain ⟨d, hd⟩ := LibMacMahon.exists_add hji
    obtain ⟨e, he⟩ := LibMacMahon.exists_add hi
    subst hd
    rw [symQ'_swap_ij]
    exact symQ_fund K n j d e he

theorem symQ_all (n i j : Nat) (hi : i ≤ n + 1) (hj : j ≤ n + 1) :
    symQ' K n i j (n + 1 - i) (n + 1 - j) = K.zero := by
  have stepj : ∀ i, i + i ≤ n + 1 → symQ' K n i j (n + 1 - i) (n + 1 - j) = K.zero := fun i hi2 => by
    cases Nat.lt_or_ge (n + 1) (j + j) with
    | inl hgt =>
      have h2 := refl_half (n + 1) j hj (Nat.not_le_of_gt hgt)
      have e := sub_sub_self'' (n + 1) j hj
      have := symQ_half K n i (n + 1 - j) hi2 h2
      rw [e] at this
      rw [symQ'_swap_j]
      exact this
    | inr hle => exact symQ_half K n i j hi2 hle
  cases Nat.lt_or_ge (n + 1) (i + i) with
  | inl hgt =>
    have h2 := refl_half (n + 1) i hi (Nat.not_le_of_gt hgt)
    rw [symQ'_swap_i]
    have e := sub_sub_self'' (n + 1) i hi
    have := stepj (n + 1 - i) h2
    rw [e] at this
    exact this
  | inr hle => exact stepj i hle

theorem symU_half (n x y : Nat) (hx : x + x ≤ n) (hy : y + y ≤ n + 2) :
    symU' K n x y (n - x) (n + 2 - y) = K.zero := by
  cases Nat.lt_or_ge x y with
  | inl hxy =>
    obtain ⟨q, hq⟩ := LibMacMahon.exists_add (Nat.succ_le_of_lt hxy)
    subst hq
    obtain ⟨f, hf⟩ := LibMacMahon.exists_add (show x + x + q + q ≤ n by
      have h := hy
      rw [show x + 1 + q + (x + 1 + q) = (x + x + q + q) + 2 by lib_nat] at h
      exact LibSelfConvNB1.le_cancel_r _ _ 2 h)
    exact symU_fundB K n x q f (by rw [hf]; lib_nat)
  | inr hyx =>
    obtain ⟨q, hq⟩ := LibMacMahon.exists_add hyx
    subst hq
    obtain ⟨f, hf⟩ := LibMacMahon.exists_add hx
    exact symU_fundA K n y q f (by rw [hf]; lib_nat)

theorem symU_all (n x y : Nat) (hx : x ≤ n) (hy : y ≤ n + 2) :
    symU' K n x y (n - x) (n + 2 - y) = K.zero := by
  have stepy : ∀ x, x + x ≤ n → symU' K n x y (n - x) (n + 2 - y) = K.zero := fun x hx2 => by
    cases Nat.lt_or_ge (n + 2) (y + y) with
    | inl hgt =>
      have h2 := refl_half (n + 2) y hy (Nat.not_le_of_gt hgt)
      have e := sub_sub_self'' (n + 2) y hy
      have := symU_half K n x (n + 2 - y) hx2 h2
      rw [e] at this
      rw [symU'_swap_y]
      exact this
    | inr hle => exact symU_half K n x y hx2 hle
  cases Nat.lt_or_ge n (x + x) with
  | inl hgt =>
    have h2 := refl_half n x hx (Nat.not_le_of_gt hgt)
    rw [symU'_swap_x]
    have e := sub_sub_self'' n x hx
    have := stepy (n - x) h2
    rw [e] at this
    exact this
  | inr hle => exact stepy x hle

end LibG61R2All

#print axioms LibG61R2All.refl_half
#print axioms LibG61R2All.symQ_half
#print axioms LibG61R2All.symQ_all
#print axioms LibG61R2All.symU_half
#print axioms LibG61R2All.symU_all
