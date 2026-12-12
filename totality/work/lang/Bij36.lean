/-
  lang/Bij36 — T47, cycle 588: the correspondence (x, y) ↦ (j, i), 6j + 1 = x − 3y, 2i + 1 = ±(x + y), for x² + 3y² = n odd, x ≡ 1 (mod 3).

    R x y j i          6j + 1 = x − 3y ∧ 2i + 1 = ±(x + y)   (decidable)
    odd_xy             x² + 3y² odd ⇒ x + y odd
    sq_bound           x² + 3y² = n ⇒ |x|, |y| ≤ n;  (x − 3y)² + 3(x + y)² = 4(x² + 3y²)
    count_R            for P3 n (x, y), n odd: Σ_{j ∈ zl N} Σ_{i < J} [R x y j i] = 1   (N, J ≥ 4n + 1)
  Lean 4 core only, proofs by hand (lib_int, lib_nat, lib_ring), no axioms.
-/
import lang.Theta36
import lang.Ap36

namespace Theta36

open DetChain YMChain FiniteRecChain HeckeMult GaussInt LibGcd Hecke32 Hecke36

def R (x y j : Int) (i : Nat) : Prop := 6 * j + 1 = x - 3 * y ∧ (2 * Int.ofNat i + 1 = x + y ∨ 2 * Int.ofNat i + 1 = -(x + y))

instance (x y j : Int) (i : Nat) : Decidable (R x y j i) := by unfold R; exact inferInstance

def rI (x y j : Int) (i : Nat) : Int := if R x y j i then Z.one else Z.zero

theorem odd_xy (s : Nat) (x y : Int) (h : x * x + 3 * (y * y) = Int.ofNat (2 * s + 1)) : ∃ r, x + y = 2 * r + 1 := by
  cases int_even_odd (x + y) with
  | inr h' => exact h'
  | inl h' =>
    obtain ⟨e, he⟩ := h'
    exfalso
    apply int_odd_ne_even (Int.ofNat s) (2 * e * e - 2 * e * y + 2 * y * y)
    have hx : x = 2 * e - y := by calc x = (x + y) - y := by lib_int
      _ = _ := by rw [he]
    rw [hx] at h
    calc 2 * Int.ofNat s + 1 = Int.ofNat (2 * s + 1) := rfl
      _ = (2 * e - y) * (2 * e - y) + 3 * (y * y) := h.symm
      _ = _ := by lib_int

theorem nat_eq_of (x y : Int) (n : Nat) (h : x * x + 3 * (y * y) = Int.ofNat n) :
    Int.natAbs x * Int.natAbs x + 3 * (Int.natAbs y * Int.natAbs y) = n :=
  Int.ofNat.inj (show Int.ofNat (Int.natAbs x) * Int.ofNat (Int.natAbs x) + 3 * (Int.ofNat (Int.natAbs y) * Int.ofNat (Int.natAbs y)) = Int.ofNat n by
    rw [← sq_natAbs, ← sq_natAbs]; exact h)

theorem abs_bound (x y : Int) (n : Nat) (h : x * x + 3 * (y * y) = Int.ofNat n) : Int.natAbs x ≤ n ∧ Int.natAbs y ≤ n := by
  have hN := nat_eq_of x y n h
  exact ⟨Nat.le_trans (le_sq _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hN)),
    Nat.le_trans (le_sq _) (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ (2 * (Int.natAbs y * Int.natAbs y))) (Nat.le_of_eq (by lib_nat))) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hN)))⟩

theorem rot (x y : Int) : (x - 3 * y) * (x - 3 * y) + 3 * ((x + y) * (x + y)) = 4 * (x * x + 3 * (y * y)) := by lib_int

/-- **For each P3 pair exactly one (j, i).** -/
theorem count_R (s N J : Nat) (hN : 4 * (2 * s + 1) ≤ N) (hJ : 4 * (2 * s + 1) < J) (x y : Int) (h : P3 (2 * s + 1) (x, y)) :
    sumK Z (fun j => sumK Z (fun i => rI x y j i) (jl J)) (zl N) = 1 := by
  obtain ⟨hn, ⟨c, hc⟩⟩ := h
  have hn' : x * x + 3 * (y * y) = Int.ofNat (2 * s + 1) := hn
  obtain ⟨r, hr⟩ := odd_xy s x y hn'
  obtain ⟨j0, hj0'⟩ := j_of x y c hc r hr 1 (Or.inl rfl)
  have hj0 : 6 * j0 + 1 = x - 3 * y := hj0'.symm.trans (by lib_int)
  obtain ⟨i0, hi0⟩ := i_of (x + y) r hr
  -- [R x y j i] = δ(j, j0) δ(i, i0)
  have hR : ∀ j i, rI x y j i = Z.mul (delta Z j j0) (delta Z i i0) := fun j i => by
    unfold rI
    by_cases hj : j = j0
    · by_cases hi : i = i0
      · rw [ite_pos' _ _ (show R x y j i by rw [hj, hi]; exact ⟨hj0, hi0⟩)]
        unfold delta; rw [ite_pos' _ _ hj, ite_pos' _ _ hi]; rfl
      · rw [ite_neg' _ _ (fun hh => hi (pos_eq i i0 (x + y) hh.2 hi0))]
        unfold delta; rw [ite_neg' _ _ hi]; show (0 : Int) = _ * 0; lib_int
    · rw [ite_neg' _ _ (fun hh => hj (j_eq j j0 (hh.1.trans hj0.symm)))]
      unfold delta; rw [ite_neg' _ _ hj]; show (0 : Int) = 0 * _; lib_int
  -- bounds
  have h4 : Int.natAbs (6 * j0 + 1) * Int.natAbs (6 * j0 + 1) + 3 * ((2 * i0 + 1) * (2 * i0 + 1)) = 4 * (2 * s + 1) := by
    have e := rot x y
    rw [hn', ← hj0] at e
    have e2 : (x + y) * (x + y) = (2 * Int.ofNat i0 + 1) * (2 * Int.ofNat i0 + 1) := by
      rcases hi0 with h1 | h1
      · rw [h1]
      · rw [show x + y = -(2 * Int.ofNat i0 + 1) by rw [h1]; lib_int]; lib_int
    rw [e2] at e
    exact nat_eq_of (6 * j0 + 1) (2 * Int.ofNat i0 + 1) (4 * (2 * s + 1)) e |>.trans rfl |> fun hh => by
      rw [show Int.natAbs (2 * Int.ofNat i0 + 1) = 2 * i0 + 1 from rfl] at hh; exact hh
  have bj : Int.natAbs j0 ≤ N := Nat.le_trans (natAbs_le6 j0) (Nat.le_trans (le_sq _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq h4) hN)))
  have bi : i0 < J := by
    have s1 : i0 ≤ 2 * i0 + 1 := Nat.le_trans (Nat.le_add_right i0 (i0 + 1)) (Nat.le_of_eq (by lib_nat))
    have s2 : (2 * i0 + 1) * (2 * i0 + 1) ≤ 3 * ((2 * i0 + 1) * (2 * i0 + 1)) :=
      Nat.le_trans (Nat.le_add_right _ (2 * ((2 * i0 + 1) * (2 * i0 + 1)))) (Nat.le_of_eq (by lib_nat))
    have s3 : 3 * ((2 * i0 + 1) * (2 * i0 + 1)) ≤ 4 * (2 * s + 1) := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h4)
    exact Nat.lt_of_le_of_lt (Nat.le_trans s1 (Nat.le_trans (le_sq _) (Nat.le_trans s2 s3))) hJ
  rw [sumK_ext Z _ (fun j => Z.mul (delta Z j j0) (sumK Z (fun i => delta Z i i0) (jl J))) (fun j => by
    rw [mul_sumK]; exact sumK_ext Z _ _ (fun i => hR j i) _)]
  rw [sumK_ext Z _ (fun j => Z.mul (delta Z j j0) Z.one) (fun j => by rw [count_jl i0 J bi]), ← sumK_mul, count_zl Z j0 N bj]
  rfl

end Theta36

#print axioms Theta36.odd_xy
#print axioms Theta36.nat_eq_of
#print axioms Theta36.abs_bound
#print axioms Theta36.rot
#print axioms Theta36.count_R
