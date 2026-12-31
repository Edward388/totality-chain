/-
  lib/HeckeMultS.lean — T46 shared library (G1580): Hecke eigenvectors with a(1) = u (not necessarily 1) —
  theta series and cusp forms with several units have a(1) = 2, 4, 6.

    mult_pow2S   u·a(p^r m) = a(p^r)·a(m)   (p ∤ m), any commutative ring
    hecke_multS  R without zero divisors, u ≠ 0, no prime divides both m and n ⇒ u·a(mn) = a(m)·a(n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeMult

namespace LibHeckeMultS
open DetChain LibRing LibMod LibHeckeOp LibHeckeEigen LibHeckeMultPow LibPrimePow LibVal LibHeckeMult

variable {R : Type} (K : CRing R)

theorem mult_pow2S {p m s : Nat} (hp1 : 1 < p) (c l u : R) (a : Nat → R) (heig : ∀ n, hk K p c a n = K.mul l (a n))
    (h1 : a 1 = u) (hm : md p m = s + 1) : ∀ r,
    K.mul u (a (pp p r * m)) = K.mul (a (pp p r)) (a m) ∧ K.mul u (a (pp p (r + 1) * m)) = K.mul (a (pp p (r + 1))) (a m)
  | 0 => by
    have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp1
    have e0 : pp p 0 * m = m := by show 1 * m = m; lib_nat
    have e1 : pp p 1 * m = p * m := by show p * 1 * m = p * m; lib_nat
    have ep : a p = K.mul l u := by
      have hm1 : md p 1 = 0 + 1 := md_of_lt hp0 hp1
      have e := eig_coprime K c l a heig hm1
      rw [show p * 1 = p by lib_nat, h1] at e; exact e
    refine ⟨?_, ?_⟩
    · rw [e0, show pp p 0 = 1 from rfl, h1]
    · rw [e1, eig_coprime K c l a heig hm, show pp p 1 = p * 1 from rfl, show p * 1 = p by lib_nat, ep]; lib_ring
  | r + 1 => by
    have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp1
    obtain ⟨ih0, ih1⟩ := mult_pow2S hp1 c l u a heig h1 hm r
    refine ⟨ih1, ?_⟩
    have e := heig (pp p (r + 1) * m)
    rw [show pp p (r + 1) * m = p * (pp p r * m) by show p * pp p r * m = p * (pp p r * m); lib_nat, hk_mul K hp0] at e
    have ep := eig_pow K hp0 c l a heig r
    have ex : pp p (r + 1 + 1) * m = p * (p * (pp p r * m)) := by
      show p * (p * pp p r) * m = p * (p * (pp p r * m)); lib_nat
    have ex1 : pp p (r + 1) * m = p * (pp p r * m) := by show p * pp p r * m = p * (pp p r * m); lib_nat
    rw [ex]
    rw [ex1] at ih1
    rw [show r + 1 + 1 = r + 2 from rfl, ep]
    have e' : a (p * (p * (pp p r * m))) = K.add (K.mul l (a (p * (pp p r * m)))) (K.neg (K.mul c (a (pp p r * m)))) := by
      rw [← e]; lib_ring
    rw [e']
    have t : K.mul u (K.add (K.mul l (a (p * (pp p r * m)))) (K.neg (K.mul c (a (pp p r * m)))))
        = K.add (K.mul l (K.mul u (a (p * (pp p r * m))))) (K.neg (K.mul c (K.mul u (a (pp p r * m))))) := by lib_ring
    rw [t, ih1, ih0]
    lib_ring

theorem mult_powS {p m s : Nat} (hp1 : 1 < p) (c l u : R) (a : Nat → R) (heig : ∀ n, hk K p c a n = K.mul l (a n))
    (h1 : a 1 = u) (hm : md p m = s + 1) (r : Nat) : K.mul u (a (pp p r * m)) = K.mul (a (pp p r)) (a m) :=
  (mult_pow2S K hp1 c l u a heig h1 hm r).1

theorem cancel (hK : NoZD K) {u x y : R} (hu : u ≠ K.zero) (h : K.mul u x = K.mul u y) : x = y := by
  have z : K.mul u (LibRing.sub K x y) = K.zero := by
    have e : K.mul u (LibRing.sub K x y) = LibRing.sub K (K.mul u x) (K.mul u y) := by lib_ring
    rw [e, h]; lib_ring
  cases hK _ _ z with
  | inl h' => exact absurd h' hu
  | inr h' => rw [show x = K.add (LibRing.sub K x y) y by lib_ring, h']; lib_ring

theorem hecke_multS_aux (hK : NoZD K) (c l : Nat → R) (u : R) (hu : u ≠ K.zero) (a : Nat → R)
    (heig : ∀ q, Prime q → ∀ n, hk K q (c q) a n = K.mul (l q) (a n)) (h1 : a 1 = u) :
    ∀ N m n, m ≤ N → 0 < m → (∀ q, Prime q → q ∣ m → ¬ q ∣ n) → K.mul u (a (m * n)) = K.mul (a m) (a n)
  | 0, m, _, hmN, hm, _ => absurd (Nat.lt_of_lt_of_le hm hmN) (Nat.lt_irrefl 0)
  | N + 1, m, n, hmN, hm, hcop => by
    cases m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ m0 =>
      cases m0 with
      | zero =>
        rw [show 0 + 1 = 1 from rfl, h1, show 1 * n = n by lib_nat]
      | succ m1 =>
        have hm2 : 2 ≤ m1 + 1 + 1 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m1))
        obtain ⟨q, hqP, hqm⟩ := exists_prime_dvd (m1 + 1 + 1) (m1 + 1 + 1) (Nat.le_refl _) hm2
        have hq1 : 1 < q := hqP.1
        have hq0 : 0 < q := Nat.lt_trans (Nat.zero_lt_succ 0) hq1
        obtain ⟨hsp, hqr⟩ := vp_spec hq1 hm
        generalize vp q (m1 + 1 + 1) = v at hsp
        generalize vpRest q (m1 + 1 + 1) = m' at hsp hqr
        -- v ≥ 1
        cases v with
        | zero =>
          rw [show q ^ 0 * m' = m' by show 1 * m' = m'; lib_nat] at hsp
          rw [hsp] at hqm
          exact absurd hqm hqr
        | succ w =>
          have hqn : ¬ q ∣ n := hcop q hqP hqm
          -- m' > 0 and m' < m
          have hm'0 : 0 < m' := by
            cases m' with
            | zero => rw [show q ^ (w + 1) * 0 = 0 by lib_nat] at hsp; exact absurd hsp (fun h => Nat.noConfusion h)
            | succ k => exact Nat.zero_lt_succ k
          have h2 : 2 ≤ q ^ (w + 1) := by
            show 2 ≤ q ^ w * q
            have := Nat.mul_le_mul (pow_pos' hq0 w) hq1
            exact this
          have hlt : m' < m1 + 1 + 1 := by
            rw [hsp]
            have a1 : 2 * m' ≤ q ^ (w + 1) * m' := Nat.mul_le_mul_right m' h2
            have a2 : m' < 2 * m' := by
              rw [show 2 * m' = m' + m' by lib_nat]
              exact Nat.lt_of_lt_of_le (show m' < m' + 1 from Nat.lt_succ_self m') (Nat.add_le_add_left hm'0 m')
            exact Nat.lt_of_lt_of_le a2 a1
          have hm'N : m' ≤ N := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hmN)
          have hcop' : ∀ d, Prime d → d ∣ m' → ¬ d ∣ n := fun d hd hdm' =>
            hcop d hd (by rw [hsp]; exact dvd_mul_l hdm' _)
          have ih := hecke_multS_aux hK c l u hu a heig h1 N m' n hm'N hm'0 hcop'
          have heq := heig q hqP
          obtain ⟨s1, hs1⟩ := LibHeckeOp.md_ne_of_not_dvd hq0 hqr
          obtain ⟨s2, hs2⟩ := LibHeckeOp.md_ne_of_not_dvd hq0 (LibHeckeOp.nd_mul hqP.2 hqr hqn)
          have e1 := mult_powS K hq1 (c q) (l q) u a heq h1 hs1 (w + 1)
          have e2 := mult_powS K hq1 (c q) (l q) u a heq h1 hs2 (w + 1)
          rw [pp_pow] at e1 e2
          rw [hsp, show q ^ (w + 1) * m' * n = q ^ (w + 1) * (m' * n) by lib_nat]
          apply cancel K hK hu
          rw [e2, show K.mul u (K.mul (a (q ^ (w + 1) * m')) (a n)) = K.mul (K.mul u (a (q ^ (w + 1) * m'))) (a n) by lib_ring, e1]
          rw [show K.mul (K.mul (a (q ^ (w + 1))) (a m')) (a n) = K.mul (a (q ^ (w + 1))) (K.mul (a m') (a n)) by lib_ring, ← ih]
          lib_ring

/-- **Multiplicativity with a(1) = u.** -/
theorem hecke_multS (hK : NoZD K) (c l : Nat → R) (u : R) (hu : u ≠ K.zero) (a : Nat → R)
    (heig : ∀ q, Prime q → ∀ n, hk K q (c q) a n = K.mul (l q) (a n)) (h1 : a 1 = u)
    {m n : Nat} (hm : 0 < m) (hcop : ∀ q, Prime q → q ∣ m → ¬ q ∣ n) : K.mul u (a (m * n)) = K.mul (a m) (a n) :=
  hecke_multS_aux K hK c l u hu a heig h1 m m n (Nat.le_refl m) hm hcop

end LibHeckeMultS

#print axioms LibHeckeMultS.mult_pow2S
#print axioms LibHeckeMultS.cancel
#print axioms LibHeckeMultS.hecke_multS

#print axioms LibHeckeMultS.mult_powS
#print axioms LibHeckeMultS.hecke_multS_aux
