/-
  lang/Quint6 — T49, cycle 753 (ℓ = 5 symbol project, step 6): reduction ℤ[ζ₅] → T[ζ₅] and the inputs of the n-th power
  residue criterion (CharSumGen.nth_recip, NthRecipInert) for the quintic character.
    ph5, ph5_add, ph5_mul, ph5_neg, ph5_one, ph5_zero, ph5_sum, ph5_pow, ph5_zeta
                        the componentwise reduction z ↦ (castZ z₀, …, castZ z₃) is a ring map ℤ[ζ₅] → T[ζ₅], ζ ↦ ζ
    chi_pow_sum2/3/4    Σ_a χ(a)^r = 0 for r = 2, 3, 4 (χ^r is a nontrivial character)
    chi_pow4            χ(x)⁴ = conj χ(x) = χ(x⁻¹)
    psi_*               the same for ψ = ph5 ∘ χ with values in T[ζ₅]: multiplicative, ψ(1) = 1, ψ(0) = 0,
                        Σ ψ^(i+2) = 0 (i < 3), ψ⁴ = ψ ∘ ι — the hypotheses of nth_recip / nth_recip_inert with n = 5
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Quint5
import lang.QuartRecip

namespace Quint6

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open LibRing (castZ castN)

section Gen
variable {R : Type} (T : CRing R)

def ph5 (z : Int × Int × Int × Int) : R × R × R × R := (castZ T z.1, castZ T z.2.1, castZ T z.2.2.1, castZ T z.2.2.2)

theorem ph5_add : ∀ x y : Int × Int × Int × Int, ph5 T ((Cyclo5.cyc5 LibInt.intR).add x y) = (Cyclo5.cyc5 T).add (ph5 T x) (ph5 T y)
  | (a0, a1, a2, a3), (b0, b1, b2, b3) => by
    apply Prod.ext
    · exact IntCast.castZ_add T a0 b0
    apply Prod.ext
    · exact IntCast.castZ_add T a1 b1
    apply Prod.ext
    · exact IntCast.castZ_add T a2 b2
    · exact IntCast.castZ_add T a3 b3

theorem ph5_mul : ∀ x y : Int × Int × Int × Int, ph5 T ((Cyclo5.cyc5 LibInt.intR).mul x y) = (Cyclo5.cyc5 T).mul (ph5 T x) (ph5 T y)
  | (a0, a1, a2, a3), (b0, b1, b2, b3) => by
    apply Prod.ext
    · show castZ T (((a0 * b0) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) + ((a2 * b3) + (a3 * b2))) = (T.add (T.add (T.mul (castZ T a0) (castZ T b0)) (T.neg (T.add (T.add (T.mul (castZ T a1) (castZ T b3)) (T.mul (castZ T a2) (castZ T b2))) (T.mul (castZ T a3) (castZ T b1))))) (T.add (T.mul (castZ T a2) (castZ T b3)) (T.mul (castZ T a3) (castZ T b2))))
      repeat (first | rw [IntCast.castZ_add] | rw [HasseDavenport.castZ_neg] | rw [HasseDavenport.castZ_mul])
    apply Prod.ext
    · show castZ T ((((a0 * b1) + (a1 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) + (a3 * b3)) = (T.add (T.add (T.add (T.mul (castZ T a0) (castZ T b1)) (T.mul (castZ T a1) (castZ T b0))) (T.neg (T.add (T.add (T.mul (castZ T a1) (castZ T b3)) (T.mul (castZ T a2) (castZ T b2))) (T.mul (castZ T a3) (castZ T b1))))) (T.mul (castZ T a3) (castZ T b3)))
      repeat (first | rw [IntCast.castZ_add] | rw [HasseDavenport.castZ_neg] | rw [HasseDavenport.castZ_mul])
    apply Prod.ext
    · show castZ T ((((a0 * b2) + (a1 * b1)) + (a2 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) = (T.add (T.add (T.add (T.mul (castZ T a0) (castZ T b2)) (T.mul (castZ T a1) (castZ T b1))) (T.mul (castZ T a2) (castZ T b0))) (T.neg (T.add (T.add (T.mul (castZ T a1) (castZ T b3)) (T.mul (castZ T a2) (castZ T b2))) (T.mul (castZ T a3) (castZ T b1)))))
      repeat (first | rw [IntCast.castZ_add] | rw [HasseDavenport.castZ_neg] | rw [HasseDavenport.castZ_mul])
    · show castZ T (((((a0 * b3) + (a1 * b2)) + (a2 * b1)) + (a3 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) = (T.add (T.add (T.add (T.add (T.mul (castZ T a0) (castZ T b3)) (T.mul (castZ T a1) (castZ T b2))) (T.mul (castZ T a2) (castZ T b1))) (T.mul (castZ T a3) (castZ T b0))) (T.neg (T.add (T.add (T.mul (castZ T a1) (castZ T b3)) (T.mul (castZ T a2) (castZ T b2))) (T.mul (castZ T a3) (castZ T b1)))))
      repeat (first | rw [IntCast.castZ_add] | rw [HasseDavenport.castZ_neg] | rw [HasseDavenport.castZ_mul])

theorem ph5_neg : ∀ x : Int × Int × Int × Int, ph5 T ((Cyclo5.cyc5 LibInt.intR).neg x) = (Cyclo5.cyc5 T).neg (ph5 T x)
  | (a0, a1, a2, a3) => by
    apply Prod.ext
    · exact HasseDavenport.castZ_neg T a0
    apply Prod.ext
    · exact HasseDavenport.castZ_neg T a1
    apply Prod.ext
    · exact HasseDavenport.castZ_neg T a2
    · exact HasseDavenport.castZ_neg T a3

theorem ph5_one : ph5 T (Cyclo5.cyc5 LibInt.intR).one = (Cyclo5.cyc5 T).one := by
  apply Prod.ext
  · show castN T 1 = T.one
    exact add_zero' T _
  · rfl

theorem ph5_zero : ph5 T (Cyclo5.cyc5 LibInt.intR).zero = (Cyclo5.cyc5 T).zero := rfl

theorem ph5_zeta : ph5 T Quint4.zeta = Quint2.zt T := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · show castN T 1 = T.one
    exact add_zero' T _
  · rfl

theorem ph5_sum {A' : Type} (f : A' → Int × Int × Int × Int) : ∀ l : List A', ph5 T (sumK (Cyclo5.cyc5 LibInt.intR) f l) = sumK (Cyclo5.cyc5 T) (fun a => ph5 T (f a)) l
  | [] => rfl
  | a :: l => by
    show ph5 T ((Cyclo5.cyc5 LibInt.intR).add (f a) (sumK _ f l)) = (Cyclo5.cyc5 T).add (ph5 T (f a)) (sumK (Cyclo5.cyc5 T) (fun a => ph5 T (f a)) l)
    rw [ph5_add, ph5_sum f l]

theorem ph5_pow (z : Int × Int × Int × Int) : ∀ k, pw (Cyclo5.cyc5 T) (ph5 T z) k = ph5 T (pw (Cyclo5.cyc5 LibInt.intR) z k)
  | 0 => (ph5_one T).symm
  | k + 1 => by
    show (Cyclo5.cyc5 T).mul (pw _ (ph5 T z) k) (ph5 T z) = ph5 T ((Cyclo5.cyc5 LibInt.intR).mul (pw (Cyclo5.cyc5 LibInt.intR) z k) z)
    rw [ph5_pow z k, ph5_mul]
end Gen

variable (n : Nat)

theorem chi_pow_sum2 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : sumK (Cyclo5.cyc5 LibInt.intR) (fun a => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w a) 2) (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 LibInt.intR).zero := by
  match PowerSum.exists_nonroot (2 * (5 * n + 4) + 1) hpr (2 * n + 1) (by rw [show 2 * (5 * n + 4) + 1 = (2 * n + 1 + 1) + (8 * n + 7) by lib_nat]; exact Nat.le_add_right _ _) with
  | ⟨x0, hx0, hn⟩ =>
    have hre := CharSumGen.sum_scale (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) hpr (fun a => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w a) 2) x0 hx0
    have e : sumK (Cyclo5.cyc5 LibInt.intR) (fun x => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w ((ring (2 * (5 * n + 4) + 1 + 1)).mul x0 x)) 2) (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 LibInt.intR).mul (pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w x0) 2) (sumK (Cyclo5.cyc5 LibInt.intR) (fun a => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w a) 2) (CharSumGen.LL (2 * (5 * n + 4)))) := by
      rw [mul_sumK]; exact sumK_ext (Cyclo5.cyc5 LibInt.intR) _ _ (fun x => by rw [Quint4.chi5_mul n hpr w hw1 hw5, pw_mul]) _
    have hre' := e.symm.trans hre
    generalize sumK (Cyclo5.cyc5 LibInt.intR) (fun a => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w a) 2) (CharSumGen.LL (2 * (5 * n + 4))) = S at hre' ⊢
    match Quint4.exists_i n hpr w hw1 hw5 x0 hx0 with
    | ⟨i, hi, ei⟩ =>
      rw [Quint4.val_of n hpr w hw1 hw5 x0 hx0 i hi ei, TwoPower.pwpow] at hre'
      match i, hi with
      | 0, _ => exact absurd ei hn
      | 1, _ =>
        exact Quint5.kill S 2 (show 2 < 5 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_right (2 + 1) 2)) (fun e => Nat.noConfusion e) hre'
      | 2, _ =>
        exact Quint5.kill S 4 (show 4 < 5 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_right (4 + 1) 0)) (fun e => Nat.noConfusion e) hre'
      | 3, _ =>
        rw [show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (3 * 2) = pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta 1 from Quint3.zt_mod LibInt.intR 1 1] at hre'
        exact Quint5.kill S 1 (show 1 < 5 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_right (1 + 1) 3)) (fun e => Nat.noConfusion e) hre'
      | 4, _ =>
        rw [show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (4 * 2) = pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta 3 from Quint3.zt_mod LibInt.intR 1 3] at hre'
        exact Quint5.kill S 3 (show 3 < 5 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_right (3 + 1) 1)) (fun e => Nat.noConfusion e) hre'
      | k + 5, hk => exact absurd hk (fun h => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) h))

theorem chi_pow_sum3 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : sumK (Cyclo5.cyc5 LibInt.intR) (fun a => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w a) 3) (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 LibInt.intR).zero := by
  match PowerSum.exists_nonroot (2 * (5 * n + 4) + 1) hpr (2 * n + 1) (by rw [show 2 * (5 * n + 4) + 1 = (2 * n + 1 + 1) + (8 * n + 7) by lib_nat]; exact Nat.le_add_right _ _) with
  | ⟨x0, hx0, hn⟩ =>
    have hre := CharSumGen.sum_scale (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) hpr (fun a => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w a) 3) x0 hx0
    have e : sumK (Cyclo5.cyc5 LibInt.intR) (fun x => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w ((ring (2 * (5 * n + 4) + 1 + 1)).mul x0 x)) 3) (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 LibInt.intR).mul (pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w x0) 3) (sumK (Cyclo5.cyc5 LibInt.intR) (fun a => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w a) 3) (CharSumGen.LL (2 * (5 * n + 4)))) := by
      rw [mul_sumK]; exact sumK_ext (Cyclo5.cyc5 LibInt.intR) _ _ (fun x => by rw [Quint4.chi5_mul n hpr w hw1 hw5, pw_mul]) _
    have hre' := e.symm.trans hre
    generalize sumK (Cyclo5.cyc5 LibInt.intR) (fun a => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w a) 3) (CharSumGen.LL (2 * (5 * n + 4))) = S at hre' ⊢
    match Quint4.exists_i n hpr w hw1 hw5 x0 hx0 with
    | ⟨i, hi, ei⟩ =>
      rw [Quint4.val_of n hpr w hw1 hw5 x0 hx0 i hi ei, TwoPower.pwpow] at hre'
      match i, hi with
      | 0, _ => exact absurd ei hn
      | 1, _ =>
        exact Quint5.kill S 3 (show 3 < 5 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_right (3 + 1) 1)) (fun e => Nat.noConfusion e) hre'
      | 2, _ =>
        rw [show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (2 * 3) = pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta 1 from Quint3.zt_mod LibInt.intR 1 1] at hre'
        exact Quint5.kill S 1 (show 1 < 5 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_right (1 + 1) 3)) (fun e => Nat.noConfusion e) hre'
      | 3, _ =>
        rw [show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (3 * 3) = pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta 4 from Quint3.zt_mod LibInt.intR 1 4] at hre'
        exact Quint5.kill S 4 (show 4 < 5 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_right (4 + 1) 0)) (fun e => Nat.noConfusion e) hre'
      | 4, _ =>
        rw [show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (4 * 3) = pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta 2 from Quint3.zt_mod LibInt.intR 2 2] at hre'
        exact Quint5.kill S 2 (show 2 < 5 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_right (2 + 1) 2)) (fun e => Nat.noConfusion e) hre'
      | k + 5, hk => exact absurd hk (fun h => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) h))

theorem chi_pow_sum4 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : sumK (Cyclo5.cyc5 LibInt.intR) (fun a => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w a) 4) (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 LibInt.intR).zero := by
  match PowerSum.exists_nonroot (2 * (5 * n + 4) + 1) hpr (2 * n + 1) (by rw [show 2 * (5 * n + 4) + 1 = (2 * n + 1 + 1) + (8 * n + 7) by lib_nat]; exact Nat.le_add_right _ _) with
  | ⟨x0, hx0, hn⟩ =>
    have hre := CharSumGen.sum_scale (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) hpr (fun a => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w a) 4) x0 hx0
    have e : sumK (Cyclo5.cyc5 LibInt.intR) (fun x => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w ((ring (2 * (5 * n + 4) + 1 + 1)).mul x0 x)) 4) (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 LibInt.intR).mul (pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w x0) 4) (sumK (Cyclo5.cyc5 LibInt.intR) (fun a => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w a) 4) (CharSumGen.LL (2 * (5 * n + 4)))) := by
      rw [mul_sumK]; exact sumK_ext (Cyclo5.cyc5 LibInt.intR) _ _ (fun x => by rw [Quint4.chi5_mul n hpr w hw1 hw5, pw_mul]) _
    have hre' := e.symm.trans hre
    generalize sumK (Cyclo5.cyc5 LibInt.intR) (fun a => pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w a) 4) (CharSumGen.LL (2 * (5 * n + 4))) = S at hre' ⊢
    match Quint4.exists_i n hpr w hw1 hw5 x0 hx0 with
    | ⟨i, hi, ei⟩ =>
      rw [Quint4.val_of n hpr w hw1 hw5 x0 hx0 i hi ei, TwoPower.pwpow] at hre'
      match i, hi with
      | 0, _ => exact absurd ei hn
      | 1, _ =>
        exact Quint5.kill S 4 (show 4 < 5 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_right (4 + 1) 0)) (fun e => Nat.noConfusion e) hre'
      | 2, _ =>
        rw [show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (2 * 4) = pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta 3 from Quint3.zt_mod LibInt.intR 1 3] at hre'
        exact Quint5.kill S 3 (show 3 < 5 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_right (3 + 1) 1)) (fun e => Nat.noConfusion e) hre'
      | 3, _ =>
        rw [show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (3 * 4) = pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta 2 from Quint3.zt_mod LibInt.intR 2 2] at hre'
        exact Quint5.kill S 2 (show 2 < 5 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_right (2 + 1) 2)) (fun e => Nat.noConfusion e) hre'
      | 4, _ =>
        rw [show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (4 * 4) = pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta 1 from Quint3.zt_mod LibInt.intR 3 1] at hre'
        exact Quint5.kill S 1 (show 1 < 5 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_right (1 + 1) 3)) (fun e => Nat.noConfusion e) hre'
      | k + 5, hk => exact absurd hk (fun h => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) h))

/-- χ(x)⁴ = χ(x⁻¹). -/
theorem chi_pow4 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x : Zp (2 * (5 * n + 4) + 1 + 1)) : pw (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w x) 4 = Quint4.chi5 n w (CharSumGen.iv (2 * (5 * n + 4)) x) := by
  rw [Quint5.chi_iv n hpr w hw1 hw5]
  by_cases hx : x = (ring (2 * (5 * n + 4) + 1 + 1)).zero
  · rw [hx, Quint4.chi5_zero]; rfl
  match Quint4.exists_i n hpr w hw1 hw5 x hx with
  | ⟨i, hi, ei⟩ =>
    rw [Quint4.val_of n hpr w hw1 hw5 x hx i hi ei]
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | k + 5, hk => exact absurd hk (fun h => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) h))

section Psi
variable {R : Type} (T : CRing R)

def psi (w x : Zp (2 * (5 * n + 4) + 1 + 1)) : R × R × R × R := ph5 T (Quint4.chi5 n w x)

theorem psi_mul (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x y : Zp (2 * (5 * n + 4) + 1 + 1)) : psi n T w ((ring (2 * (5 * n + 4) + 1 + 1)).mul x y) = (Cyclo5.cyc5 T).mul (psi n T w x) (psi n T w y) := by
  unfold psi; rw [Quint4.chi5_mul n hpr w hw1 hw5, ph5_mul]
theorem psi_one (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : psi n T w (ring (2 * (5 * n + 4) + 1 + 1)).one = (Cyclo5.cyc5 T).one := by
  unfold psi; rw [Quint5.chi_one n hpr w hw1 hw5, ph5_one]
theorem psi_zero (w : Zp (2 * (5 * n + 4) + 1 + 1)) : psi n T w (ring (2 * (5 * n + 4) + 1 + 1)).zero = (Cyclo5.cyc5 T).zero := by
  unfold psi; rw [Quint4.chi5_zero]; rfl
theorem psi_sum (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : sumK (Cyclo5.cyc5 T) (psi n T w) (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 T).zero := by
  have hs : sumK (Cyclo5.cyc5 LibInt.intR) (Quint4.chi5 n w) (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 LibInt.intR).zero := Quint4.chi5_sum n hpr w hw1 hw5
  unfold psi; rw [← ph5_sum, hs]; rfl
theorem psi_nt (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : ∀ i, i < 3 → sumK (Cyclo5.cyc5 T) (fun a => pw (Cyclo5.cyc5 T) (psi n T w a) (i + 2)) (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 T).zero
  | 0, _ => by unfold psi; rw [sumK_ext (Cyclo5.cyc5 T) _ _ (fun a => ph5_pow T _ _), ← ph5_sum, chi_pow_sum2 n hpr w hw1 hw5]; rfl
  | 1, _ => by unfold psi; rw [sumK_ext (Cyclo5.cyc5 T) _ _ (fun a => ph5_pow T _ _), ← ph5_sum, chi_pow_sum3 n hpr w hw1 hw5]; rfl
  | 2, _ => by unfold psi; rw [sumK_ext (Cyclo5.cyc5 T) _ _ (fun a => ph5_pow T _ _), ← ph5_sum, chi_pow_sum4 n hpr w hw1 hw5]; rfl
  | k + 3, hk => absurd hk (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h))
theorem psi_inv (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x : Zp (2 * (5 * n + 4) + 1 + 1)) : pw (Cyclo5.cyc5 T) (psi n T w x) (3 + 1) = psi n T w (CharSumGen.iv (2 * (5 * n + 4)) x) := by
  unfold psi; rw [ph5_pow, chi_pow4 n hpr w hw1 hw5]
end Psi

end Quint6

#print axioms Quint6.ph5_add
#print axioms Quint6.ph5_mul
#print axioms Quint6.ph5_neg
#print axioms Quint6.ph5_one
#print axioms Quint6.ph5_zero
#print axioms Quint6.ph5_zeta
#print axioms Quint6.ph5_sum
#print axioms Quint6.ph5_pow
#print axioms Quint6.chi_pow_sum2
#print axioms Quint6.chi_pow_sum3
#print axioms Quint6.chi_pow_sum4
#print axioms Quint6.chi_pow4
#print axioms Quint6.psi_mul
#print axioms Quint6.psi_one
#print axioms Quint6.psi_zero
#print axioms Quint6.psi_sum
#print axioms Quint6.psi_nt
#print axioms Quint6.psi_inv
