/-
  lang/Jac3 — T48, cycle 728: **Σ_c T(c)² = 4p(p − 1)** for T(c) = Σχ(x⁵ + cx), when i² = −1 and s² = −i exist in 𝔽_p (J2).
    nz4         x ≠ 0: x, −x, ix, −ix are pairwise distinct (2 ≠ 0, i ≠ ±1)
    four_delta  x ≠ 0: [y⁴ = x⁴] = [y = x] + [y = −x] + [y = ix] + [y = −ix]
    row         x ≠ 0: Σ_y χ(x)χ(y)[x⁴ = y⁴] = 4   (χ(−1) = χ(i²), χ(±i) = χ((si)²), χ(s²))
    jac_moment  Σ_c T(c)² = 4p(p − 1)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Jac2

namespace Jac3

open FTAChain ZMod YMChain FiniteRecChain DetChain QChar SqCount ConicSum

variable (m : Nat)

theorem fact4 (x y i : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) :
    (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg x)) ((ring (2 * m + 1 + 1)).add y x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x))) ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).mul i x))) := by
  have e : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg x)) ((ring (2 * m + 1 + 1)).add y x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x))) ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).mul i x))))
      ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i i) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x))))) := by lib_ring
  rw [e, show ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i i) (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero from hi]; lib_ring

theorem ne_of_mul (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b c x : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) (hc : c ≠ (ring (2 * m + 1 + 1)).zero)
    (h : (ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg b) = (ring (2 * m + 1 + 1)).mul c x) : a ≠ b := fun e => by
  rw [e, show (ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).neg b) = (ring (2 * m + 1 + 1)).zero by lib_ring] at h
  rcases G4Gen.mul_eq_zero m hpr c x h.symm with e1 | e1
  · exact hc e1
  · exact hx e1

theorem dl (a b : Zp (2 * m + 1 + 1)) (h : a = b) : delta LibInt.intR a b = 1 := by unfold delta; rw [ite_pos' _ _ h]; rfl
theorem dz (a b : Zp (2 * m + 1 + 1)) (h : a ≠ b) : delta LibInt.intR a b = 0 := by unfold delta; rw [ite_neg' _ _ h]; rfl

theorem four_delta (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero)
    (x y : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) :
    delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y)) = delta LibInt.intR y x + delta LibInt.intR y ((ring (2 * m + 1 + 1)).neg x) + delta LibInt.intR y ((ring (2 * m + 1 + 1)).mul i x) + delta LibInt.intR y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x)) := by
  obtain ⟨hi0, _, _, h2⟩ := Genus2.nz m hpr h hh i s hi hs
  have one_nz := PowerSum.one_ne_zero' (2 * m + 1)
  have h1i : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg i) ≠ (ring (2 * m + 1 + 1)).zero := fun e => h2 (by
    have ei : i = (ring (2 * m + 1 + 1)).one := by rw [show i = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg i))) (ring (2 * m + 1 + 1)).one by lib_ring, e]; lib_ring
    rw [show (K m).add (K m).one (K m).one = (K m).add ((K m).add ((K m).mul i i) (K m).one) ((K m).add (K m).one ((K m).neg ((K m).mul i i))) by lib_ring, hi, ei]; lib_ring)
  have h1i' : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one i ≠ (ring (2 * m + 1 + 1)).zero := fun e => h2 (by
    have ei : i = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := by rw [show i = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one i) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) by lib_ring, e]; lib_ring
    rw [show (K m).add (K m).one (K m).one = (K m).add ((K m).add ((K m).mul i i) (K m).one) ((K m).add (K m).one ((K m).neg ((K m).mul i i))) by lib_ring, hi, ei]; lib_ring)
  have h2i : (ring (2 * m + 1 + 1)).add i i ≠ (ring (2 * m + 1 + 1)).zero := fun e => hi0 (by
    rw [show i = (ring (2 * m + 1 + 1)).mul h ((ring (2 * m + 1 + 1)).add i i) by rw [show (ring (2 * m + 1 + 1)).mul h ((ring (2 * m + 1 + 1)).add i i) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add h h) i by lib_ring, hh]; lib_ring, e]; lib_ring)
  -- the four candidate roots are pairwise distinct
  have d12 : x ≠ (ring (2 * m + 1 + 1)).neg x := ne_of_mul m hpr _ _ _ x hx h2 (by lib_ring)
  have d13 : x ≠ (ring (2 * m + 1 + 1)).mul i x := ne_of_mul m hpr _ _ _ x hx h1i (by lib_ring)
  have d14 : x ≠ (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x) := ne_of_mul m hpr _ _ _ x hx h1i' (by lib_ring)
  have d23 : (ring (2 * m + 1 + 1)).neg x ≠ (ring (2 * m + 1 + 1)).mul i x := ne_of_mul m hpr _ _ ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one i)) x hx (fun e => h1i' (by rw [show (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one i = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one i)) by lib_ring, e]; lib_ring)) (by lib_ring)
  have d24 : (ring (2 * m + 1 + 1)).neg x ≠ (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x) := ne_of_mul m hpr _ _ ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg i))) x hx (fun e => h1i (by rw [show (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg i) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg i))) by lib_ring, e]; lib_ring)) (by lib_ring)
  have d34 : (ring (2 * m + 1 + 1)).mul i x ≠ (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x) := ne_of_mul m hpr _ _ _ x hx h2i (by lib_ring)
  have f4 : ∀ z, ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul z z) ((ring (2 * m + 1 + 1)).mul z z)) = ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) → z = x ∨ z = (ring (2 * m + 1 + 1)).neg x ∨ z = (ring (2 * m + 1 + 1)).mul i x ∨ z = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x) := fun z hz => by
    have e0 := fact4 m x z i hi
    rw [hz, show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x))) = (ring (2 * m + 1 + 1)).zero by lib_ring] at e0
    rcases G4Gen.mul_eq_zero m hpr _ _ e0.symm with e1 | e1
    · rcases G4Gen.mul_eq_zero m hpr _ _ e1 with e2 | e2
      · exact Or.inl (by rw [show z = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add z ((ring (2 * m + 1 + 1)).neg x)) x by lib_ring, e2]; lib_ring)
      · exact Or.inr (Or.inl (by rw [show z = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add z x) ((ring (2 * m + 1 + 1)).neg x) by lib_ring, e2]; lib_ring))
    · rcases G4Gen.mul_eq_zero m hpr _ _ e1 with e2 | e2
      · exact Or.inr (Or.inr (Or.inl (by rw [show z = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add z ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x))) ((ring (2 * m + 1 + 1)).mul i x) by lib_ring, e2]; lib_ring)))
      · exact Or.inr (Or.inr (Or.inr (by rw [show z = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add z ((ring (2 * m + 1 + 1)).mul i x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x)) by lib_ring, e2]; lib_ring)))
  have q4ix : ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul i x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul i x))) = ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) := by
    rw [show ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul i x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul i x))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i i) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i i) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))))) by lib_ring,
      show ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i i) (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero from hi]; lib_ring
  by_cases hy : ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y)) = ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x))
  · rw [dl m _ _ hy.symm]
    rcases f4 y hy with e | e | e | e <;> rw [e]
    · rw [dl m _ _ rfl, dz m _ _ d12, dz m _ _ d13, dz m _ _ d14]; rfl
    · rw [dz m _ _ (fun e' => d12 e'.symm), dl m _ _ rfl, dz m _ _ d23, dz m _ _ d24]; rfl
    · rw [dz m _ _ (fun e' => d13 e'.symm), dz m _ _ (fun e' => d23 e'.symm), dl m _ _ rfl, dz m _ _ d34]; rfl
    · rw [dz m _ _ (fun e' => d14 e'.symm), dz m _ _ (fun e' => d24 e'.symm), dz m _ _ (fun e' => d34 e'.symm), dl m _ _ rfl]; rfl
  · rw [dz m _ _ (fun e => hy e.symm)]
    have n1 : y ≠ x := fun e => hy (by rw [e])
    have n2 : y ≠ (ring (2 * m + 1 + 1)).neg x := fun e => hy (by rw [e]; lib_ring)
    have n3 : y ≠ (ring (2 * m + 1 + 1)).mul i x := fun e => hy (by rw [e]; exact q4ix)
    have n4 : y ≠ (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x) := fun e => hy (by rw [e, show ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x)))) = ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul i x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul i x))) by lib_ring]; exact q4ix)
    rw [dz m _ _ n1, dz m _ _ n2, dz m _ _ n3, dz m _ _ n4]; rfl


theorem row (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero)
    (x : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun y => chi m x * chi m y * delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y))) (L m) = 4 := by
  obtain ⟨hi0, hs0, hsi, h2⟩ := Genus2.nz m hpr h hh i s hi hs
  have hcomp : Complete LibInt.intR (L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  have pk : ∀ z, sumK LibInt.intR (fun y => LibInt.intR.mul (delta LibInt.intR y z) (chi m x * chi m y)) (L m) = chi m x * chi m z :=
    fun z => pick LibInt.intR _ hcomp (fun y => chi m x * chi m y) z
  rw [sumK_ext LibInt.intR _ (fun y => LibInt.intR.add (LibInt.intR.add (LibInt.intR.add
      (LibInt.intR.mul (delta LibInt.intR y x) (chi m x * chi m y)) (LibInt.intR.mul (delta LibInt.intR y ((ring (2 * m + 1 + 1)).neg x)) (chi m x * chi m y)))
      (LibInt.intR.mul (delta LibInt.intR y ((ring (2 * m + 1 + 1)).mul i x)) (chi m x * chi m y))) (LibInt.intR.mul (delta LibInt.intR y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x))) (chi m x * chi m y))) (fun y => by
    rw [four_delta m hpr h hh i s hi hs x y hx, Genus2.addI, Genus2.addI, Genus2.addI, Genus2.mulI, Genus2.mulI, Genus2.mulI, Genus2.mulI]; lib_int)]
  rw [sumK_add, sumK_add, sumK_add, pk, pk, pk, pk]
  have hxx : chi m x * chi m x = 1 := by rw [← chi_mul m hpr]; exact QChar.chi_sq m hpr x hx
  have hm1 : chi m ((K m).neg (K m).one) = 1 := by
    rw [show (K m).neg (K m).one = (K m).mul i i by rw [show (K m).mul i i = (K m).add ((K m).add ((K m).mul i i) (K m).one) ((K m).neg (K m).one) by lib_ring, hi]; lib_ring]
    exact QChar.chi_sq m hpr i hi0
  have hci : chi m i = 1 := by rw [← Genus2.c5b m i s hi hs]; exact QChar.chi_sq m hpr _ hsi
  have hcni : chi m ((K m).neg i) = 1 := by
    rw [show (K m).neg i = (K m).mul s s by rw [show (K m).mul s s = (K m).add ((K m).add ((K m).mul s s) i) ((K m).neg i) by lib_ring, hs]; lib_ring]
    exact QChar.chi_sq m hpr s hs0
  have v2 : chi m x * chi m ((ring (2 * m + 1 + 1)).neg x) = 1 := by
    rw [show (ring (2 * m + 1 + 1)).neg x = (ring (2 * m + 1 + 1)).mul ((K m).neg (K m).one) x by lib_ring, chi_mul m hpr, hm1]
    show chi m x * (1 * chi m x) = 1; rw [show chi m x * (1 * chi m x) = chi m x * chi m x by lib_int, hxx]
  have v3 : chi m x * chi m ((ring (2 * m + 1 + 1)).mul i x) = 1 := by
    rw [chi_mul m hpr, hci, show chi m x * (1 * chi m x) = chi m x * chi m x by lib_int, hxx]
  have v4 : chi m x * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x)) = 1 := by
    rw [show (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i x) = (ring (2 * m + 1 + 1)).mul ((K m).neg i) x by lib_ring, chi_mul m hpr, hcni,
      show chi m x * (1 * chi m x) = chi m x * chi m x by lib_int, hxx]
  rw [Genus2.addI, Genus2.addI, Genus2.addI, hxx, v2, v3, v4]; rfl

/-- **J2: Σ_c T(c)² = 4p(p − 1).** -/
theorem jac_moment (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero) :
    sumK LibInt.intR (fun c => Jac1.T m c * Jac1.T m c) (L m) = 4 * JacobMoment.P m * (JacobMoment.P m + -1) := by
  have hcomp : Complete LibInt.intR (L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  have hT : ∀ c, Jac1.T m c = sumK LibInt.intR (fun x => chi m x * chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)))) (L m) := fun c =>
    sumK_ext LibInt.intR _ _ (fun x => by
      rw [show ((K m).add ((K m).mul ((K m).mul ((K m).mul ((K m).mul x x) x) x) x) ((K m).mul c x)) = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x))) by lib_ring, chi_mul m hpr]) _
  rw [sumK_ext LibInt.intR _ _ (fun c => by rw [hT c])]
  rw [Jac2.wmoment m hpr (chi m) (fun x => ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)))]
  have hs0 : sumK LibInt.intR (chi m) (L m) = 0 := QChar.chi_sum m hpr
  rw [hs0]
  have hrow : ∀ x, sumK LibInt.intR (fun y => chi m x * chi m y * delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y))) (L m) = 4 + -4 * delta LibInt.intR x (ring (2 * m + 1 + 1)).zero := fun x => by
    by_cases hx : x = (ring (2 * m + 1 + 1)).zero
    · rw [hx, dl m _ _ rfl, chi_zero]
      rw [sumK_ext LibInt.intR _ (fun _ => LibInt.intR.zero) (fun y => by show 0 * chi m y * _ = 0; lib_int)]
      rw [zsum0]; rfl
    · rw [row m hpr h hh i s hi hs x hx, dz m _ _ hx]; rfl
  rw [sumK_ext LibInt.intR _ _ hrow, PencilMoment.sum_lin m 4 (-4) (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).zero), hcomp]
  show -(0 * 0) + JacobMoment.P m * (4 * JacobMoment.P m + -4 * 1) = _
  lib_int

end Jac3
#print axioms Jac3.fact4
#print axioms Jac3.ne_of_mul
#print axioms Jac3.dl
#print axioms Jac3.dz
#print axioms Jac3.four_delta
#print axioms Jac3.row
#print axioms Jac3.jac_moment
