/-
  lib/FermatTwoSq.lean — T46 shared library (G1515d1, Jacobi's two-square formula): Fermat's two-square theorem.

    neg_one_even   (−1)^(2i) = 1
    sqrt_neg_one   p = 4j + 5 prime ⇒ ∃ y ∈ 𝔽_p, y² = −1          (Euler's criterion, lib EulerCrit)
    diff_sq        a = a' + u or a' = a + u ⇒ (castN a − castN a')² = castN (u²)
    thue_step      A + yB = A' + yB', y² = −1 ⇒ (A − A')² + (B − B')² = 0
    eq_of_dvd_lt2  p ∣ t, 0 < t < 2p ⇒ t = p
    fermat_two_sq  p = 4j + 5 prime ⇒ ∃ u v, u² + v² = p            (Thue's lemma via LibPigeonhole.collide)
  The same statement is proved by agent1 in lang/TwoSquares (Thue + Pigeon + GaussSplit); this is the lib version.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerCrit
import lib.ISqrt
import lib.Pigeonhole
import lib.SumSqPrime
import lib.TwoSqUniq

namespace LibFermatTwoSq
open DetChain LibRing LibMod LibZp LibFermat

theorem neg_one_even {R : Type} (K : CRing R) : ∀ i, pw K (K.neg K.one) (2 * i) = K.one
  | 0 => rfl
  | i + 1 => by
    show K.mul (K.mul (pw K (K.neg K.one) (2 * i)) (K.neg K.one)) (K.neg K.one) = K.one
    rw [neg_one_even K i]; lib_ring

theorem thue_step {R : Type} (K : CRing R) (y A B A' B' : R) (hy : K.mul y y = K.neg K.one)
    (h : K.add A (K.mul y B) = K.add A' (K.mul y B')) :
    K.add (K.mul (K.add A (K.neg A')) (K.add A (K.neg A'))) (K.mul (K.add B (K.neg B')) (K.add B (K.neg B'))) = K.zero := by
  have hX : K.add A (K.neg A') = K.mul y (K.add B' (K.neg B)) := by
    have e : K.add A (K.neg A') = K.add (K.add (K.add A (K.mul y B)) (K.neg A')) (K.neg (K.mul y B)) := by lib_ring
    rw [e, h]; lib_ring
  rw [hX]
  have e2 : K.add (K.mul (K.mul y (K.add B' (K.neg B))) (K.mul y (K.add B' (K.neg B))))
      (K.mul (K.add B (K.neg B')) (K.add B (K.neg B')))
      = K.mul (K.add (K.mul y y) K.one) (K.mul (K.add B' (K.neg B)) (K.add B' (K.neg B))) := by lib_ring
  rw [e2, hy]; lib_ring

theorem diff_sq {R : Type} (K : CRing R) {a a' u : Nat} (h : a = a' + u ∨ a' = a + u) :
    K.mul (K.add (castN K a) (K.neg (castN K a'))) (K.add (castN K a) (K.neg (castN K a'))) = castN K (u * u) := by
  rw [LibFrob.castN_mul]
  cases h with
  | inl e => subst e; rw [LibBinom.castN_add]; generalize castN K a' = X; generalize castN K u = U; lib_ring
  | inr e => subst e; rw [LibBinom.castN_add]; generalize castN K a = X; generalize castN K u = U; lib_ring

theorem dist_exists (a a' : Nat) : ∃ u, a = a' + u ∨ a' = a + u := by
  cases Nat.lt_or_ge a a' with
  | inl h => obtain ⟨u, hu⟩ := LibHeckeRel.ex_add (Nat.le_of_lt h); exact ⟨u, Or.inr (by rw [hu]; lib_nat)⟩
  | inr h => obtain ⟨u, hu⟩ := LibHeckeRel.ex_add h; exact ⟨u, Or.inl (by rw [hu]; lib_nat)⟩

theorem dist_le {a a' u s : Nat} (ha : a ≤ s) (ha' : a' ≤ s) (h : a = a' + u ∨ a' = a + u) : u ≤ s := by
  cases h with
  | inl e => exact Nat.le_trans (by rw [e]; exact Nat.le_add_left u a') ha
  | inr e => exact Nat.le_trans (by rw [e]; exact Nat.le_add_left u a) ha'

theorem eq_of_dvd_lt2 {t p : Nat} (hd : p ∣ t) (h0 : 0 < t) (h2 : t < p + p) : t = p := by
  obtain ⟨c, hc⟩ := hd
  subst hc
  cases c with
  | zero => exact absurd h0 (by rw [Nat.mul_zero]; exact Nat.lt_irrefl 0)
  | succ c' =>
    cases c' with
    | zero => exact Nat.mul_one p
    | succ c'' =>
      exfalso
      rw [show p * (c'' + 1 + 1) = p + p + p * c'' by lib_nat] at h2
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2)

theorem sqrt_neg_one (j : Nat) (hp : Prime1 (LibEulerCrit.k (2 * j + 1))) :
    ∃ y : ZN (LibEulerCrit.k (2 * j + 1)), (znR (LibEulerCrit.k (2 * j + 1))).mul y y
      = (znR (LibEulerCrit.k (2 * j + 1))).neg (znR (LibEulerCrit.k (2 * j + 1))).one := by
  let F := znR (LibEulerCrit.k (2 * j + 1))
  have hk1 : 1 < LibEulerCrit.k (2 * j + 1) + 1 := Nat.succ_lt_succ (Nat.zero_lt_succ _)
  have hne : F.neg F.one ≠ F.zero := fun e => by
    have h1 : castN F 1 = F.zero := by
      show F.add F.one F.zero = F.zero
      have e2 : F.add F.one F.zero = F.neg (F.neg F.one) := by lib_ring
      rw [e2, e]; lib_ring
    have hv := val_of_eq_zero _ h1
    rw [castN_val, md_of_lt (Nat.lt_trans (Nat.zero_lt_succ 0) hk1) hk1] at hv
    exact Nat.noConfusion hv
  refine (LibEulerCrit.euler_criterion (2 * j + 1) hp (F.neg F.one) hne).1 ?_
  exact (congrArg (pw F (F.neg F.one)) (show 2 * j + 1 + 1 = 2 * (j + 1) by lib_nat)).trans (neg_one_even F (j + 1))

theorem fermat_two_sq (j : Nat) (hp : Prime1 (LibEulerCrit.k (2 * j + 1))) :
    ∃ u v, u * u + v * v = LibEulerCrit.k (2 * j + 1) + 1 := by
  let F := znR (LibEulerCrit.k (2 * j + 1))
  generalize hPdef : LibEulerCrit.k (2 * j + 1) + 1 = P
  have hpr : LibPrimePow.Prime P := by
    rw [← hPdef]; exact ⟨Nat.succ_lt_succ (Nat.zero_lt_succ _), hp⟩
  obtain ⟨y, hy⟩ := sqrt_neg_one j hp
  have hs := LibISqrt.isqrt_spec P
  generalize LibISqrt.isqrt P = s at hs
  have hs0 : 0 < s + 1 := Nat.zero_lt_succ s
  let f : Nat → Nat := fun i => (F.add (castN F (dv (s + 1) i)) (F.mul y (castN F (md (s + 1) i)))).val
  have hf : ∀ i, i < (s + 1) * (s + 1) → f i < P := fun i _ => by
    rw [← hPdef]; exact (F.add (castN F (dv (s + 1) i)) (F.mul y (castN F (md (s + 1) i)))).property
  obtain ⟨i, i', hi, hi', hii, hfe⟩ := LibPigeonhole.collide _ P f hf hs.2
  have heq := LibMod.ext _ hfe
  have hdv : ∀ t, t < (s + 1) * (s + 1) → dv (s + 1) t ≤ s := fun t ht => by
    have sp := spec (s + 1) t
    cases Nat.lt_or_ge s (dv (s + 1) t) with
    | inr h => exact h
    | inl h =>
      exfalso
      have : (s + 1) * (s + 1) ≤ t := by
        rw [sp]; exact Nat.le_trans (Nat.mul_le_mul_left (s + 1) h) (Nat.le_add_right _ _)
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ht this)
  have hmd : ∀ t, md (s + 1) t ≤ s := fun t => Nat.le_of_lt_succ (md_lt hs0 t)
  obtain ⟨u, hu⟩ := dist_exists (dv (s + 1) i) (dv (s + 1) i')
  obtain ⟨v, hv⟩ := dist_exists (md (s + 1) i) (md (s + 1) i')
  have hring := thue_step F y _ _ _ _ hy heq
  rw [diff_sq F hu, diff_sq F hv, ← LibBinom.castN_add] at hring
  have hdvd : P ∣ u * u + v * v := by rw [← hPdef]; exact LibSumSqPrime.dvd_of_castN_zero _ hring
  have hpos : 0 < u * u + v * v := by
    cases u with
    | succ u' => exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_succ u') (Nat.zero_lt_succ u')) (Nat.le_add_right _ _)
    | zero =>
      cases v with
      | succ v' => exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_succ v') (Nat.zero_lt_succ v')) (Nat.le_add_left _ _)
      | zero =>
        exfalso; apply hii
        have ea : dv (s + 1) i = dv (s + 1) i' := by cases hu with | inl e => exact e | inr e => exact e.symm
        have eb : md (s + 1) i = md (s + 1) i' := by cases hv with | inl e => exact e | inr e => exact e.symm
        rw [spec (s + 1) i, spec (s + 1) i', ea, eb]
  have hss : s * s < P := by
    cases Nat.lt_or_ge (s * s) P with
    | inl h => exact h
    | inr h =>
      exfalso
      have e : 0 * 0 + s * s = P := by rw [Nat.le_antisymm hs.1 h]; lib_nat
      exact Nat.lt_irrefl 0 (LibTwoSqUniq.pos_of_prime_sq hpr e)
  have hu' := dist_le (hdv i hi) (hdv i' hi') hu
  have hv' := dist_le (hmd i) (hmd i') hv
  have hlt : u * u + v * v < P + P :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul hu' hu') (Nat.mul_le_mul hv' hv'))
      (Nat.add_lt_add hss hss)
  exact ⟨u, v, eq_of_dvd_lt2 hdvd hpos hlt⟩

end LibFermatTwoSq

#print axioms LibFermatTwoSq.neg_one_even
#print axioms LibFermatTwoSq.thue_step
#print axioms LibFermatTwoSq.diff_sq
#print axioms LibFermatTwoSq.dist_exists
#print axioms LibFermatTwoSq.dist_le
#print axioms LibFermatTwoSq.eq_of_dvd_lt2
#print axioms LibFermatTwoSq.sqrt_neg_one
#print axioms LibFermatTwoSq.fermat_two_sq
