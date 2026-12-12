/-
  lang/All36 — T47, cycle 589: **η(6z)⁴ = Σ_{x ≡ 1 (3)} x q^(x² + 3y²) at every odd coefficient**:
    etaC36 n = c3 n   for every odd n
  (the n < 200 evaluation row theta-eta for 36a, now at every odd n).

    eta36_sum      etaC36 (n+1) = Σ_{j ∈ zl(2M)} Σ_{i < 2M+2} T(j, i)       (Coef36, GzGen; M = 2(n+1) + 1)
    inner_R        Σ_{(x,y) ∈ box} [R x y j i]·H3 = T(j, i)                  (the inverse x = (u ± 3v)/4, y = (±v − u)/4)
    eta36_odd
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Bij36

namespace Theta36

open DetChain YMChain FiniteRecChain HeckeMult GaussInt LibGcd Hecke32 Hecke36

def T36 (n : Nat) (j : Int) (i : Nat) : Int :=
  Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs j)) (Z.mul (Frobenius.pw Z (Z.neg Z.one) i) (Z.mul (Cheb.emb Z (2 * i + 1))
    (delta Z (6 * QBinom.Gj g36 j + 3 * (i * i + i)) n)))

theorem eta36_sum (n : Nat) : etaC36 (n + 1) =
    sumK Z (fun j => sumK Z (fun i => T36 n j i) (jl (2 * (2 * (n + 1) + 1) + 2))) (zl (2 * (2 * (n + 1) + 1))) := by
  have hn : n + 1 < 2 * (n + 1) + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_right _ (n + 1)) (Nat.le_of_eq (by lib_nat)))
  let F : Nat → Int := fun e => sumK Z (fun i => Z.mul (Frobenius.pw Z (Z.neg Z.one) i) (Z.mul (Cheb.emb Z (2 * i + 1))
    (delta Z (6 * e + 3 * (i * i + i)) n))) (jl (2 * (2 * (n + 1) + 1) + 2))
  calc etaC36 (n + 1)
      = sumK Z (fun m' => Z.mul (F (g36 (2 * (2 * (n + 1) + 1)) m')) (Frobenius.pw Z (Z.neg Z.one) m'))
          (jl (2 * (2 * (2 * (n + 1) + 1)) + 1)) := coef36 _ n hn
    _ = QBinom.es Z (fun m' => F (g36 (2 * (2 * (n + 1) + 1)) m')) (Z.neg Z.one) (2 * (2 * (2 * (n + 1) + 1)) + 1) := (es_jl _ _).symm
    _ = Z.mul (Frobenius.pw Z (Z.neg Z.one) (2 * (2 * (n + 1) + 1))) (QBinom.Bg Z F g36 (2 * (2 * (n + 1) + 1))) := QBinom.gzg Z F g36 g36_shift _
    _ = QBinom.Bg Z F g36 (2 * (2 * (n + 1) + 1)) := by rw [QBinom.pm_even]; lib_ring
    _ = _ := by
      apply sumK_ext; intro j
      show Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs j)) (F (QBinom.Gj g36 j)) = _
      rw [mul_sumK]; rfl

theorem cancel4 (a b : Int) (h : 4 * a = 4 * b) : a = b := HeckeInert.int_cancel' a b 3 (by show a * 4 = b * 4; calc a * 4 = 4 * a := by lib_int
  _ = 4 * b := h
  _ = b * 4 := by lib_int)

theorem inner_R (s : Nat) (N : Nat) (hN : 2 * s + 1 ≤ N) (j : Int) (i : Nat) :
    sumK Z (fun x => sumK Z (fun y => Z.mul (rI x y j i) (H3 (2 * s + 1) (x, y))) (zl N)) (zl N) = T36 (2 * s) j i := by
  unfold T36
  rw [pw_neg_one, pw_neg_one, emb_int, show Int.ofNat (2 * i + 1) = 2 * Int.ofNat i + 1 from rfl]
  by_cases hcnd : 6 * QBinom.Gj g36 j + 3 * (i * i + i) = 2 * s
  · have hd : delta Z (6 * QBinom.Gj g36 j + 3 * (i * i + i)) (2 * s) = Z.one := by unfold delta; rw [ite_pos' _ _ hcnd]
    rw [hd]
    have hI := (cond_iff j i (2 * s)).mp hcnd
    -- the unique (x0, y0)
    have key : ∃ x0 y0 : Int, (∀ x y, R x y j i ↔ (x = x0 ∧ y = y0)) ∧ x0 * x0 + 3 * (y0 * y0) = Int.ofNat (2 * s + 1) ∧
        IDv 3 (x0 - 1) ∧ sg2 (Int.natAbs j) * (sg2 i * (2 * Int.ofNat i + 1)) = x0 + y0 := by
      cases int_even_odd (3 * j - Int.ofNat i) with
      | inl he =>
        obtain ⟨e, he⟩ := he
        have hu : 6 * j + 1 = 4 * e + (2 * Int.ofNat i + 1) := by calc 6 * j + 1 = 2 * (3 * j - Int.ofNat i) + (2 * Int.ofNat i + 1) := by lib_int
          _ = _ := by rw [he]; lib_int
        refine ⟨e + (2 * Int.ofNat i + 1), -e, fun x y => ⟨fun hr => ?_, fun hxy => ?_⟩, ?_, ⟨2 * j - e, by rw [show e + (2 * Int.ofNat i + 1) = 6 * j + 1 - 3 * e by rw [hu]; lib_int]; lib_int⟩, ?_⟩
        · obtain ⟨h1, h2⟩ := hr
          rcases h2 with h2 | h2
          · have hy : y = -e := cancel4 y (-e) (by calc 4 * y = (x + y) - (x - 3 * y) := by lib_int
              _ = (2 * Int.ofNat i + 1) - (6 * j + 1) := by rw [h1, h2]
              _ = _ := by rw [hu]; lib_int)
            exact ⟨by calc x = (x + y) - y := by lib_int
              _ = _ := by rw [← h2, hy]; lib_int, hy⟩
          · exfalso
            have hX : 2 * Int.ofNat i + 1 = -(4 * e + (2 * Int.ofNat i + 1)) - 4 * y := by
              calc 2 * Int.ofNat i + 1 = -(x + y) := h2
                _ = -(x - 3 * y) - 4 * y := by lib_int
                _ = _ := by rw [← h1, hu]
            exact int_odd_ne_even (Int.ofNat i) (-e - y) (two_cancel _ _ (by
              calc 2 * (2 * Int.ofNat i + 1) = (2 * Int.ofNat i + 1) + (2 * Int.ofNat i + 1) := by lib_int
                _ = (2 * Int.ofNat i + 1) + (-(4 * e + (2 * Int.ofNat i + 1)) - 4 * y) := by rw [← hX]
                _ = _ := by lib_int))
        · obtain ⟨hx, hy⟩ := hxy
          rw [hx, hy]
          exact ⟨by rw [hu]; lib_int, Or.inl (by lib_int)⟩
        · have e1 := rot (e + (2 * Int.ofNat i + 1)) (-e)
          rw [show e + (2 * Int.ofNat i + 1) - 3 * -e = 6 * j + 1 by rw [hu]; lib_int,
            show e + (2 * Int.ofNat i + 1) + -e = 2 * Int.ofNat i + 1 by lib_int, hI] at e1
          exact cancel4 _ _ (e1.symm.trans rfl)
        · exact weight j i _ (Int.ofNat i) (by lib_int) ⟨e, by rw [hu]; lib_int⟩ (Or.inl (by lib_int))
      | inr he =>
        obtain ⟨e, he⟩ := he
        have hu : 6 * j + 1 = 4 * (e + Int.ofNat i + 1) - (2 * Int.ofNat i + 1) := by
          calc 6 * j + 1 = 2 * (3 * j - Int.ofNat i) + 2 * Int.ofNat i + 1 := by lib_int
            _ = _ := by rw [he]; lib_int
        generalize e + Int.ofNat i + 1 = f at hu
        refine ⟨f - (2 * Int.ofNat i + 1), -f, fun x y => ⟨fun hr => ?_, fun hxy => ?_⟩, ?_, ⟨2 * j - f, by rw [show f - (2 * Int.ofNat i + 1) = 6 * j + 1 - 3 * f by rw [hu]; lib_int]; lib_int⟩, ?_⟩
        · obtain ⟨h1, h2⟩ := hr
          rcases h2 with h2 | h2
          · exfalso
            have hX : 2 * Int.ofNat i + 1 = (4 * f - (2 * Int.ofNat i + 1)) + 4 * y := by
              calc 2 * Int.ofNat i + 1 = x + y := h2
                _ = (x - 3 * y) + 4 * y := by lib_int
                _ = _ := by rw [← h1, hu]
            exact int_odd_ne_even (Int.ofNat i) (f + y) (two_cancel _ _ (by
              calc 2 * (2 * Int.ofNat i + 1) = (2 * Int.ofNat i + 1) + (2 * Int.ofNat i + 1) := by lib_int
                _ = (2 * Int.ofNat i + 1) + ((4 * f - (2 * Int.ofNat i + 1)) + 4 * y) := by rw [← hX]
                _ = _ := by lib_int))
          · have hy : y = -f := cancel4 y (-f) (by calc 4 * y = (x + y) - (x - 3 * y) := by lib_int
              _ = -(2 * Int.ofNat i + 1) - (6 * j + 1) := by rw [h1, show x + y = -(2 * Int.ofNat i + 1) by rw [h2]; lib_int]
              _ = _ := by rw [hu]; lib_int)
            exact ⟨by calc x = (x + y) - y := by lib_int
              _ = _ := by rw [show x + y = -(2 * Int.ofNat i + 1) by rw [h2]; lib_int, hy]; lib_int, hy⟩
        · obtain ⟨hx, hy⟩ := hxy
          rw [hx, hy]
          exact ⟨by rw [hu]; lib_int, Or.inr (by lib_int)⟩
        · have e1 := rot (f - (2 * Int.ofNat i + 1)) (-f)
          rw [show f - (2 * Int.ofNat i + 1) - 3 * -f = 6 * j + 1 by rw [hu]; lib_int,
            show (f - (2 * Int.ofNat i + 1) + -f) * (f - (2 * Int.ofNat i + 1) + -f) = (2 * Int.ofNat i + 1) * (2 * Int.ofNat i + 1) by lib_int, hI] at e1
          exact cancel4 _ _ (e1.symm.trans rfl)
        · exact weight j i _ (-Int.ofNat i - 1) (by lib_int) ⟨f, by rw [hu]; lib_int⟩ (Or.inr (by lib_int))
    obtain ⟨x0, y0, hR, hn0, h30, hw⟩ := key
    have hP : P3 (2 * s + 1) (x0, y0) := ⟨hn0, h30⟩
    have hb := abs_bound x0 y0 _ hn0
    have hpt : ∀ x y, Z.mul (rI x y j i) (H3 (2 * s + 1) (x, y)) = Z.mul (delta Z x x0) (Z.mul (delta Z y y0) (H3 (2 * s + 1) (x, y))) := fun x y => by
      unfold rI
      by_cases hx : x = x0
      · by_cases hy : y = y0
        · rw [ite_pos' _ _ ((hR x y).mpr ⟨hx, hy⟩)]; unfold delta; rw [ite_pos' _ _ hx, ite_pos' _ _ hy]; lib_ring
        · rw [ite_neg' _ _ (fun hh => hy ((hR x y).mp hh).2)]; unfold delta; rw [ite_neg' _ _ hy]; lib_ring
      · rw [ite_neg' _ _ (fun hh => hx ((hR x y).mp hh).1)]; unfold delta; rw [ite_neg' _ _ hx]; lib_ring
    rw [sumK_ext Z _ _ (fun x => sumK_ext Z _ _ (fun y => hpt x y) _)]
    rw [sumK_ext Z _ (fun x => Z.mul (delta Z x x0) (H3 (2 * s + 1) (x, y0))) (fun x => by
      rw [← mul_sumK, delta_sum, count_zl Z y0 N (Nat.le_trans hb.2 hN)]; lib_ring)]
    rw [delta_sum, count_zl Z x0 N (Nat.le_trans hb.1 hN)]
    unfold H3; rw [ite_pos' _ _ hP]
    show _ = sg2 (Int.natAbs j) * (sg2 i * ((2 * Int.ofNat i + 1) * 1))
    rw [show (2 * Int.ofNat i + 1) * 1 = 2 * Int.ofNat i + 1 by lib_int, hw]; show 1 * (x0 + y0) = x0 + y0; lib_int
  · have hd : delta Z (6 * QBinom.Gj g36 j + 3 * (i * i + i)) (2 * s) = Z.zero := by unfold delta; rw [ite_neg' _ _ hcnd]
    rw [hd]
    have hz : ∀ x y, Z.mul (rI x y j i) (H3 (2 * s + 1) (x, y)) = Z.zero := fun x y => by
      unfold rI
      by_cases hr : R x y j i
      · rw [ite_pos' _ _ hr]
        have hnP : ¬ P3 (2 * s + 1) (x, y) := fun hP => hcnd ((cond_iff j i (2 * s)).mpr (by
          obtain ⟨h1, h2⟩ := hr
          have e1 := rot x y
          have hP1 : x * x + 3 * (y * y) = Int.ofNat (2 * s + 1) := hP.1
          rw [hP1, ← h1] at e1
          rw [show (2 * Int.ofNat i + 1) * (2 * Int.ofNat i + 1) = (x + y) * (x + y) by rcases h2 with h2 | h2 <;> rw [h2] <;> lib_int]
          exact e1.trans rfl))
        unfold H3; rw [ite_neg' _ _ hnP]; exact DetChain.mul_zero Z _
      · rw [ite_neg' _ _ hr]; lib_ring
    rw [sumK_ext Z _ (fun _ => Z.zero) (fun x => by rw [sumK_ext Z _ (fun _ => Z.zero) (fun y => hz x y)]; exact HeckePrime.zsumR Z _),
      HeckePrime.zsumR Z]
    lib_ring

/-- **36a: η(6z)⁴ = Σ_{x≡1 (3)} x q^(x²+3y²) at every odd n.** -/
theorem eta36_odd (s : Nat) : etaC36 (2 * s + 1) = c3 (2 * s + 1) := by
  have hN : 4 * (2 * s + 1) ≤ 2 * (2 * (2 * s + 1) + 1) := Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_of_eq (by lib_nat))
  have hJ : 4 * (2 * s + 1) < 2 * (2 * (2 * s + 1) + 1) + 2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_of_eq (by lib_nat)))
  rw [eta36_sum, c3_xy]
  -- c3 = Σ_x Σ_y H·(Σ_j Σ_i rI)
  have hpt : ∀ x y, H3 (2 * s + 1) (x, y) = sumK Z (fun j => sumK Z (fun i => Z.mul (rI x y j i) (H3 (2 * s + 1) (x, y)))
      (jl (2 * (2 * (2 * s + 1) + 1) + 2))) (zl (2 * (2 * (2 * s + 1) + 1))) := fun x y => by
    rw [sumK_ext Z _ (fun j => Z.mul (sumK Z (fun i => rI x y j i) (jl (2 * (2 * (2 * s + 1) + 1) + 2))) (H3 (2 * s + 1) (x, y)))
      (fun j => (sumK_mul Z _ _ _).symm), ← sumK_mul]
    by_cases hP : P3 (2 * s + 1) (x, y)
    · rw [count_R s _ _ hN hJ x y hP]; exact (Z.one_mul _).symm
    · unfold H3; rw [ite_neg' _ _ hP]; exact (DetChain.mul_zero Z _).symm
  rw [sumK_ext Z _ _ (fun x => sumK_ext Z _ _ (fun y => hpt x y) _)]
  let G : Int → Int → Int → Nat → Int := fun x y j i => Z.mul (rI x y j i) (H3 (2 * s + 1) (x, y))
  let Nj := 2 * (2 * (2 * s + 1) + 1)
  let Ji := 2 * (2 * (2 * s + 1) + 1) + 2
  let Nx := 2 * s + 1
  have s1 : sumK Z (fun x => sumK Z (fun y => sumK Z (fun j => sumK Z (fun i => G x y j i) (jl Ji)) (zl Nj)) (zl Nx)) (zl Nx) =
      sumK Z (fun x => sumK Z (fun j => sumK Z (fun y => sumK Z (fun i => G x y j i) (jl Ji)) (zl Nx)) (zl Nj)) (zl Nx) :=
    sumK_ext Z _ _ (fun x => sumK_swap Z (fun y j => sumK Z (fun i => G x y j i) (jl Ji)) (zl Nj) (zl Nx)) _
  have s2 : sumK Z (fun x => sumK Z (fun j => sumK Z (fun y => sumK Z (fun i => G x y j i) (jl Ji)) (zl Nx)) (zl Nj)) (zl Nx) =
      sumK Z (fun j => sumK Z (fun x => sumK Z (fun y => sumK Z (fun i => G x y j i) (jl Ji)) (zl Nx)) (zl Nx)) (zl Nj) :=
    sumK_swap Z (fun x j => sumK Z (fun y => sumK Z (fun i => G x y j i) (jl Ji)) (zl Nx)) (zl Nj) (zl Nx)
  have s3 : ∀ j, sumK Z (fun x => sumK Z (fun y => sumK Z (fun i => G x y j i) (jl Ji)) (zl Nx)) (zl Nx) =
      sumK Z (fun i => sumK Z (fun x => sumK Z (fun y => G x y j i) (zl Nx)) (zl Nx)) (jl Ji) := fun j => by
    rw [sumK_ext Z _ _ (fun x => sumK_swap Z (fun y i => G x y j i) (jl Ji) (zl Nx))]
    exact sumK_swap Z (fun x i => sumK Z (fun y => G x y j i) (zl Nx)) (jl Ji) (zl Nx)
  rw [s1, s2, sumK_ext Z _ _ s3]
  apply sumK_ext; intro j
  apply sumK_ext; intro i
  exact (inner_R s (2 * s + 1) (Nat.le_refl _) j i).symm

end Theta36

#print axioms Theta36.eta36_sum
#print axioms Theta36.cancel4
#print axioms Theta36.inner_R
#print axioms Theta36.eta36_odd
