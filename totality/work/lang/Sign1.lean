/-
  lang/Sign1 — T48, cycle 735: **the fourth-power transform R(t) = Σ_{x⁴ = t} χ(x)** (sign of 256a, OPEN 256a-split), in 𝔽_p with
  i² = −1, s² = −i:
    sum_ne      a nonzero sum has a nonzero term
    R_pow       R(y⁴) = 4χ(y) for y ≠ 0;   R_zero  R(0) = 0
    H_val       H(t) = χ(t + 1)R(t) ∈ {0, 4, −4}
    R_inv, H_inv   R(1/t) = R(t), H(1/t) = H(t)
    RR_sum      Σ_t R(t)² = 4(p − 1)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Curve256Split

namespace Sign1

open FTAChain ZMod YMChain FiniteRecChain DetChain QChar SqCount ConicSum

variable (m : Nat)

def R (t : Zp (2 * m + 1 + 1)) : Int := sumK LibInt.intR (fun x => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) t * chi m x) (L m)
def H (t : Zp (2 * m + 1 + 1)) : Int := chi m ((ring (2 * m + 1 + 1)).add t (ring (2 * m + 1 + 1)).one) * R m t

theorem sum_ne {A : Type} (f : A → Int) : ∀ l : List A, sumK LibInt.intR f l ≠ 0 → ∃ a, f a ≠ 0
  | [], h => absurd rfl h
  | a :: l, h => by
    by_cases ha : f a = 0
    · exact sum_ne f l (fun e => h (by show LibInt.intR.add (f a) (sumK LibInt.intR f l) = 0; rw [ha, e]; rfl))
    · exact ⟨a, ha⟩

theorem chi_pm (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (y : Zp (2 * m + 1 + 1)) (hy : y ≠ (ring (2 * m + 1 + 1)).zero) : chi m y = 1 ∨ chi m y = -1 := by
  rcases Euler.euler_pm m hpr y hy with e | e
  · exact Or.inl (chi_one_of m y hy e)
  · exact Or.inr (chi_neg_of m y hy (by rw [e]; exact ne_pm m))

theorem R_pow (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero) (y : Zp (2 * m + 1 + 1)) (hy : y ≠ (ring (2 * m + 1 + 1)).zero) : R m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y)) = 4 * chi m y := by
  have hcomp : Complete LibInt.intR (L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  obtain ⟨hi0, hs0, hsi, _⟩ := Genus2.nz m hpr h hh i s hi hs
  have m1 := Jac6.hm1 m hpr i hi
  have hci : chi m i = 1 := by rw [← Genus2.c5b m i s hi hs]; exact QChar.chi_sq m hpr _ hsi
  have hcni : chi m ((K m).neg i) = 1 := by
    rw [show (K m).neg i = (K m).mul s s by rw [show (K m).mul s s = (K m).add ((K m).add ((K m).mul s s) i) ((K m).neg i) by lib_ring, hs]; lib_ring]
    exact QChar.chi_sq m hpr s hs0
  have pk : ∀ z, sumK LibInt.intR (fun x => LibInt.intR.mul (delta LibInt.intR x z) (chi m x)) (L m) = chi m z := fun z => pick LibInt.intR _ hcomp (chi m) z
  unfold R
  rw [sumK_ext LibInt.intR _ (fun x => LibInt.intR.add (LibInt.intR.add (LibInt.intR.add
      (LibInt.intR.mul (delta LibInt.intR x y) (chi m x)) (LibInt.intR.mul (delta LibInt.intR x ((ring (2 * m + 1 + 1)).neg y)) (chi m x)))
      (LibInt.intR.mul (delta LibInt.intR x ((ring (2 * m + 1 + 1)).mul i y)) (chi m x))) (LibInt.intR.mul (delta LibInt.intR x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i y))) (chi m x))) (fun x => by
    rw [delta_symm, Jac3.four_delta m hpr h hh i s hi hs y x hy, Genus2.addI, Genus2.addI, Genus2.addI, Genus2.mulI, Genus2.mulI, Genus2.mulI, Genus2.mulI]; lib_int)]
  rw [sumK_add, sumK_add, sumK_add, pk, pk, pk, pk]
  rw [show (ring (2 * m + 1 + 1)).neg y = (ring (2 * m + 1 + 1)).mul ((K m).neg (K m).one) y by lib_ring, show (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i y) = (ring (2 * m + 1 + 1)).mul ((K m).neg i) y by lib_ring,
    chi_mul m hpr, chi_mul m hpr, chi_mul m hpr, m1, hci, hcni, Genus2.addI, Genus2.addI, Genus2.addI]
  lib_int

theorem q4_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) ≠ (ring (2 * m + 1 + 1)).zero :=
  Jac5.nz_mul m hpr _ _ (Jac5.nz_mul m hpr _ _ hx hx) (Jac5.nz_mul m hpr _ _ hx hx)

theorem R_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : R m (ring (2 * m + 1 + 1)).zero = 0 := by
  unfold R
  rw [sumK_ext LibInt.intR _ (fun _ => LibInt.intR.zero) (fun x => by
    by_cases hx : x = (ring (2 * m + 1 + 1)).zero
    · rw [hx, chi_zero]; show _ * 0 = 0; lib_int
    · rw [Jac3.dz m _ _ (q4_zero m hpr x hx)]; show 0 * _ = 0; lib_int)]
  exact zsum0 _

/-- R(t) ≠ 0 ⇒ t = x⁴ with x ≠ 0. -/
theorem R_ne (t : Zp (2 * m + 1 + 1)) (hR : R m t ≠ 0) : ∃ x, x ≠ (ring (2 * m + 1 + 1)).zero ∧ ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) = t := by
  obtain ⟨x, hx⟩ := sum_ne _ _ hR
  refine ⟨x, fun e => hx (by rw [e, chi_zero]; show _ * 0 = 0; lib_int), ?_⟩
  by_cases e : ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) = t
  · exact e
  · exact absurd (by rw [Jac3.dz m _ _ e]; show (0 : Int) * _ = 0; lib_int) hx

theorem H_val (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero) (t : Zp (2 * m + 1 + 1)) : H m t = 0 ∨ H m t = 4 ∨ H m t = -4 := by
  unfold H
  by_cases hR : R m t = 0
  · rw [hR]; exact Or.inl (by lib_int)
  · obtain ⟨x, hx, ht⟩ := R_ne m t hR
    rw [← ht, R_pow m hpr h hh i s hi hs x hx]
    by_cases h1 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).zero
    · rw [h1, chi_zero]; exact Or.inl (by lib_int)
    · rcases chi_pm m hpr _ h1 with e1 | e1 <;> rcases chi_pm m hpr x hx with e2 | e2 <;> rw [e1, e2]
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)


theorem chi_iv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) : chi m (CharSumGen.iv (2 * m) x) = chi m x := by
  by_cases hx : x = (ring (2 * m + 1 + 1)).zero
  · rw [hx, CharSumGen.iv_zero]
  · have e := congrArg (chi m) (CharSumGen.iv_mul (2 * m) hpr x hx)
    rw [chi_mul m hpr] at e
    have hone : chi m (ring (2 * m + 1 + 1)).one = 1 := by
      have := QChar.chi_sq m hpr (ring (2 * m + 1 + 1)).one (PowerSum.one_ne_zero' (2 * m + 1))
      rwa [show (ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).one by lib_ring] at this
    rw [hone] at e
    have hivx : (CharSumGen.iv (2 * m) x) ≠ (ring (2 * m + 1 + 1)).zero := fun e0 => by
      rw [e0, chi_zero] at e
      have h10 : (1 : Int) = 0 := by rw [← e]; lib_int
      exact Nat.noConfusion (Int.ofNat.inj h10)
    rcases chi_pm m hpr _ hivx with a | a <;> rcases chi_pm m hpr x hx with b | b <;> rw [a, b] at e ⊢
    · exact absurd e (fun e' => Int.noConfusion e')
    · exact absurd e (fun e' => Int.noConfusion e')

theorem q4_iv (x : Zp (2 * m + 1 + 1)) : ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) x) (CharSumGen.iv (2 * m) x)) ((ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) x) (CharSumGen.iv (2 * m) x))) = (CharSumGen.iv (2 * m) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x))) := by
  rw [CharSumGen.iv_mulmul, CharSumGen.iv_mulmul]

theorem iv_inj (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (e : (CharSumGen.iv (2 * m) a) = (CharSumGen.iv (2 * m) b)) : a = b := by
  rw [← CharSumGen.iv_iv (2 * m) hpr a, e, CharSumGen.iv_iv (2 * m) hpr b]

theorem R_inv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t : Zp (2 * m + 1 + 1)) : R m (CharSumGen.iv (2 * m) t) = R m t := by
  have hcomp : Complete LibInt.intR (L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  unfold R
  rw [← reindex LibInt.intR _ hcomp (fun x => (CharSumGen.iv (2 * m) x)) (fun x => (CharSumGen.iv (2 * m) x)) (CharSumGen.iv_iv (2 * m) hpr) (CharSumGen.iv_iv (2 * m) hpr)]
  refine sumK_ext LibInt.intR _ _ (fun x => ?_) _
  show delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) x) (CharSumGen.iv (2 * m) x)) ((ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) x) (CharSumGen.iv (2 * m) x))) (CharSumGen.iv (2 * m) t) * chi m (CharSumGen.iv (2 * m) x) = _
  rw [q4_iv, chi_iv m hpr]
  by_cases e : ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) = t
  · rw [e, Jac3.dl m _ _ rfl, Jac3.dl m _ _ rfl]
  · rw [Jac3.dz m _ _ e, Jac3.dz m _ _ (fun e' => e (iv_inj m hpr _ _ e'))]

theorem H_inv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t : Zp (2 * m + 1 + 1)) : H m (CharSumGen.iv (2 * m) t) = H m t := by
  unfold H
  rw [R_inv m hpr]
  by_cases hR : R m t = 0
  · rw [hR]; lib_int
  · obtain ⟨x, hx, ht⟩ := R_ne m t hR
    have ht0 : t ≠ (ring (2 * m + 1 + 1)).zero := fun e => by rw [← ht] at e; exact q4_zero m hpr x hx e
    have hct : chi m t = 1 := by rw [← ht]; exact QChar.chi_sq m hpr _ (Jac5.nz_mul m hpr _ _ hx hx)
    have hw := CharSumGen.iv_mul (2 * m) hpr t ht0
    rw [show (ring (2 * m + 1 + 1)).add (CharSumGen.iv (2 * m) t) (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) t) ((ring (2 * m + 1 + 1)).add t (ring (2 * m + 1 + 1)).one) by
      rw [show (ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) t) ((ring (2 * m + 1 + 1)).add t (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) t) t) (CharSumGen.iv (2 * m) t) by lib_ring, hw]; lib_ring,
      chi_mul m hpr, chi_iv m hpr, hct]
    lib_int

theorem RR_sum (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero) : sumK LibInt.intR (fun t => R m t * R m t) (L m) = 4 * (JacobMoment.P m + -1) := by
  have hcomp : Complete LibInt.intR (L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  -- R t · R t = Σ_x Σ_y χ(x)χ(y)[x⁴ = t][y⁴ = t]
  rw [sumK_ext LibInt.intR _ (fun t => sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => chi m x * chi m y * (delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) t * delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y)) t)) (L m)) (L m)) (fun t => by
    unfold R
    show LibInt.intR.mul _ _ = _
    rw [sumK_mul]
    exact sumK_ext LibInt.intR _ _ (fun x => by
      show LibInt.intR.mul _ _ = _
      rw [mul_sumK]
      exact sumK_ext LibInt.intR _ _ (fun y => by rw [Genus2.mulI]; lib_int) _) _)]
  rw [sumK_swap]
  rw [sumK_ext LibInt.intR _ (fun x => sumK LibInt.intR (fun y => chi m x * chi m y * delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y))) (L m)) (fun x => by
    rw [sumK_swap]
    exact sumK_ext LibInt.intR _ _ (fun y => by
      rw [show sumK LibInt.intR (fun t => chi m x * chi m y * (delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) t * delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y)) t)) (L m)
          = LibInt.intR.mul (chi m x * chi m y) (sumK LibInt.intR (fun t => LibInt.intR.mul (delta LibInt.intR t ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y))) (delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) t)) (L m)) by
            rw [mul_sumK]; exact sumK_ext LibInt.intR _ _ (fun t => by rw [delta_symm LibInt.intR t, Genus2.mulI, Genus2.mulI]; lib_int) _,
        pick LibInt.intR _ hcomp (fun t => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) t), Genus2.mulI]) _)]
  have hrow : ∀ x, sumK LibInt.intR (fun y => chi m x * chi m y * delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul y y))) (L m) = 4 + -4 * delta LibInt.intR x (ring (2 * m + 1 + 1)).zero := fun x => by
    by_cases hx : x = (ring (2 * m + 1 + 1)).zero
    · rw [hx, Jac3.dl m _ _ rfl, chi_zero]
      rw [sumK_ext LibInt.intR _ (fun _ => LibInt.intR.zero) (fun y => by show 0 * chi m y * _ = 0; lib_int)]
      rw [zsum0]; rfl
    · rw [Jac3.row m hpr h hh i s hi hs x hx, Jac3.dz m _ _ hx]; rfl
  rw [sumK_ext LibInt.intR _ _ hrow, PencilMoment.sum_lin m 4 (-4) (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).zero), hcomp]
  show 4 * JacobMoment.P m + -4 * 1 = _; lib_int

end Sign1
#print axioms Sign1.R
#print axioms Sign1.H
#print axioms Sign1.sum_ne
#print axioms Sign1.chi_pm
#print axioms Sign1.R_pow
#print axioms Sign1.q4_zero
#print axioms Sign1.R_zero
#print axioms Sign1.R_ne
#print axioms Sign1.H_val
#print axioms Sign1.chi_iv
#print axioms Sign1.q4_iv
#print axioms Sign1.iv_inj
#print axioms Sign1.R_inv
#print axioms Sign1.H_inv
#print axioms Sign1.RR_sum
