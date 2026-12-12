/-
  lang/Quint5 — T49, cycle 752 (ℓ = 5 symbol project, step 5): the quintic Jacobi sum has norm p.

  p = 10n + 11, χ = Quint4.chi5 (values 0, ζ^i in ℤ[ζ₅]), ι(x) = x^(p−2), χ̄ = χ∘ι, ρ = χ², ρ̄ = ρ∘ι, conj ζ = ζ⁴ on ℤ[ζ₅].
  J = J(χ, χ) = Σ χ(t)χ(1 − t) (CharSumGen.Jp). In ℤ[ζ₅][C_p] (CharSumGen):
    g_χ ⋆ g_χ = J g_ρ,  g_χ̄ ⋆ g_χ̄ = J̄ g_ρ̄,  g_χ ⋆ g_χ̄ = X,  g_ρ ⋆ g_ρ̄ = X,  X ⋆ X = p X
  so J J̄ X = (g_χ g_χ̄)² = p X and, at ζ⁰, J · conj(J) = p:
    chi_iv          χ(x⁻¹) = conj χ(x)
    rho_sum, kill   Σ ρ = 0 (ζ^i S = S, 0 < i < 5 ⇒ S = 0)
    conv_X, E2gen   the two shapes of the convolutions
    conj5_mul       conj is multiplicative;  Jb_conj: J(χ̄, χ̄) = conj J(χ, χ)
    quint_norm      J · conj(J) = p in ℤ[ζ₅]
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Quint4
import lang.CharSumGen
import lang.JacobiNorm

namespace Quint5

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable (n : Nat)

def conj5 (z : Int × Int × Int × Int) : Int × Int × Int × Int := (z.1 + -z.2.1, -z.2.1, z.2.2.2 + -z.2.1, z.2.2.1 + -z.2.1)
def chib (w x : Zp (2 * (5 * n + 4) + 1 + 1)) : Int × Int × Int × Int := Quint4.chi5 n w (CharSumGen.iv (2 * (5 * n + 4)) x)
def rho (w x : Zp (2 * (5 * n + 4) + 1 + 1)) : Int × Int × Int × Int := (Cyclo5.cyc5 LibInt.intR).mul (Quint4.chi5 n w x) (Quint4.chi5 n w x)
def rhob (w x : Zp (2 * (5 * n + 4) + 1 + 1)) : Int × Int × Int × Int := rho n w (CharSumGen.iv (2 * (5 * n + 4)) x)

theorem chi_one (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : Quint4.chi5 n w (ring (2 * (5 * n + 4) + 1 + 1)).one = (Cyclo5.cyc5 LibInt.intR).one :=
  Quint4.val_of n hpr w hw1 hw5 (ring (2 * (5 * n + 4) + 1 + 1)).one (PowerSum.one_ne_zero' _) 0 (Nat.zero_lt_succ 4) (CubicChar.pw_one'' (ring (2 * (5 * n + 4) + 1 + 1)) _)

theorem neg1_ne : (ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero := fun e => PowerSum.one_ne_zero' (2 * (5 * n + 4) + 1) (by
  calc (ring (2 * (5 * n + 4) + 1 + 1)).one = (ring (2 * (5 * n + 4) + 1 + 1)).neg ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one) := (neg_neg' (ring (2 * (5 * n + 4) + 1 + 1)) _).symm
    _ = (ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).zero := by rw [e]
    _ = (ring (2 * (5 * n + 4) + 1 + 1)).zero := by lib_ring)

/-- χ(x⁻¹) = conj χ(x). -/
theorem chi_iv (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x : Zp (2 * (5 * n + 4) + 1 + 1)) : Quint4.chi5 n w (CharSumGen.iv (2 * (5 * n + 4)) x) = conj5 (Quint4.chi5 n w x) := by
  by_cases hx : x = (ring (2 * (5 * n + 4) + 1 + 1)).zero
  · rw [hx, CharSumGen.iv_zero, Quint4.chi5_zero]; rfl
  have h1 : (Cyclo5.cyc5 LibInt.intR).mul (Quint4.chi5 n w (CharSumGen.iv (2 * (5 * n + 4)) x)) (Quint4.chi5 n w x) = (Cyclo5.cyc5 LibInt.intR).one := by
    rw [← Quint4.chi5_mul n hpr w hw1 hw5, CharSumGen.iv_mul (2 * (5 * n + 4)) hpr x hx, chi_one n hpr w hw1 hw5]
  have h2 : (Cyclo5.cyc5 LibInt.intR).mul (conj5 (Quint4.chi5 n w x)) (Quint4.chi5 n w x) = (Cyclo5.cyc5 LibInt.intR).one := by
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
  calc Quint4.chi5 n w (CharSumGen.iv (2 * (5 * n + 4)) x) = (Cyclo5.cyc5 LibInt.intR).mul (Quint4.chi5 n w (CharSumGen.iv (2 * (5 * n + 4)) x)) ((Cyclo5.cyc5 LibInt.intR).mul (conj5 (Quint4.chi5 n w x)) (Quint4.chi5 n w x)) := by rw [h2]; lib_ring
    _ = (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (Quint4.chi5 n w (CharSumGen.iv (2 * (5 * n + 4)) x)) (Quint4.chi5 n w x)) (conj5 (Quint4.chi5 n w x)) := by lib_ring
    _ = conj5 (Quint4.chi5 n w x) := by rw [h1]; lib_ring

theorem rho_mul (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x y : Zp (2 * (5 * n + 4) + 1 + 1)) : rho n w ((ring (2 * (5 * n + 4) + 1 + 1)).mul x y) = (Cyclo5.cyc5 LibInt.intR).mul (rho n w x) (rho n w y) := by
  unfold rho; rw [Quint4.chi5_mul n hpr w hw1 hw5]; lib_ring
theorem chib_mul (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x y : Zp (2 * (5 * n + 4) + 1 + 1)) : chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).mul x y) = (Cyclo5.cyc5 LibInt.intR).mul (chib n w x) (chib n w y) := by
  unfold chib; rw [CharSumGen.iv_mulmul, Quint4.chi5_mul n hpr w hw1 hw5]
theorem rhob_mul (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x y : Zp (2 * (5 * n + 4) + 1 + 1)) : rhob n w ((ring (2 * (5 * n + 4) + 1 + 1)).mul x y) = (Cyclo5.cyc5 LibInt.intR).mul (rhob n w x) (rhob n w y) := by
  unfold rhob; rw [CharSumGen.iv_mulmul, rho_mul n hpr w hw1 hw5]

/-- ζ^i S = S with 0 < i < 5 forces S = 0. -/
theorem kill (S : Int × Int × Int × Int) : ∀ i, i < 5 → i ≠ 0 → (Cyclo5.cyc5 LibInt.intR).mul (pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta i) S = S → S = (Cyclo5.cyc5 LibInt.intR).zero
  | 0, _, h0, _ => absurd rfl h0
  | 1, _, _, hre => by
    have h := Quint4.iter _ S hre 1
    rw [TwoPower.pwpow, show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (1 * 1) = Quint4.zeta from (Cyclo5.cyc5 LibInt.intR).one_mul Quint4.zeta] at h
    exact Quint4.zeta_fix S h
  | 2, _, _, hre => by
    have h := Quint4.iter _ S hre 3
    rw [TwoPower.pwpow, show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (2 * 3) = Quint4.zeta from (Quint3.zt_mod LibInt.intR 1 1).trans ((Cyclo5.cyc5 LibInt.intR).one_mul Quint4.zeta)] at h
    exact Quint4.zeta_fix S h
  | 3, _, _, hre => by
    have h := Quint4.iter _ S hre 2
    rw [TwoPower.pwpow, show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (3 * 2) = Quint4.zeta from (Quint3.zt_mod LibInt.intR 1 1).trans ((Cyclo5.cyc5 LibInt.intR).one_mul Quint4.zeta)] at h
    exact Quint4.zeta_fix S h
  | 4, _, _, hre => by
    have h := Quint4.iter _ S hre 4
    rw [TwoPower.pwpow, show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (4 * 4) = Quint4.zeta from (Quint3.zt_mod LibInt.intR 3 1).trans ((Cyclo5.cyc5 LibInt.intR).one_mul Quint4.zeta)] at h
    exact Quint4.zeta_fix S h
  | k + 5, hk, _, _ => absurd hk (fun h => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) h))

theorem rho_sum (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : sumK (Cyclo5.cyc5 LibInt.intR) (rho n w) (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 LibInt.intR).zero := by
  match PowerSum.exists_nonroot (2 * (5 * n + 4) + 1) hpr (2 * n + 1) (by rw [show 2 * (5 * n + 4) + 1 = (2 * n + 1 + 1) + (8 * n + 7) by lib_nat]; exact Nat.le_add_right _ _) with
  | ⟨x0, hx0, hn⟩ =>
    have hre := CharSumGen.sum_scale (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) hpr (rho n w) x0 hx0
    have e : sumK (Cyclo5.cyc5 LibInt.intR) (fun x => rho n w ((ring (2 * (5 * n + 4) + 1 + 1)).mul x0 x)) (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 LibInt.intR).mul (rho n w x0) (sumK (Cyclo5.cyc5 LibInt.intR) (rho n w) (CharSumGen.LL (2 * (5 * n + 4)))) := by
      rw [mul_sumK]; exact sumK_ext (Cyclo5.cyc5 LibInt.intR) _ _ (fun x => rho_mul n hpr w hw1 hw5 x0 x) _
    have hre' : (Cyclo5.cyc5 LibInt.intR).mul (rho n w x0) (sumK (Cyclo5.cyc5 LibInt.intR) (rho n w) (CharSumGen.LL (2 * (5 * n + 4)))) = sumK (Cyclo5.cyc5 LibInt.intR) (rho n w) (CharSumGen.LL (2 * (5 * n + 4))) := e.symm.trans hre
    generalize sumK (Cyclo5.cyc5 LibInt.intR) (rho n w) (CharSumGen.LL (2 * (5 * n + 4))) = S at hre' ⊢
    match Quint4.exists_i n hpr w hw1 hw5 x0 hx0 with
    | ⟨i, hi, ei⟩ =>
      have hr : rho n w x0 = pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (i + i) := by
        unfold rho; rw [Quint4.val_of n hpr w hw1 hw5 x0 hx0 i hi ei, HasseCM.pw_add']
      rw [hr] at hre'
      match i, hi with
      | 0, _ => exact absurd ei hn
      | 1, _ => exact kill S 2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_right 3 2)) (fun e => Nat.noConfusion e) hre'
      | 2, _ => exact kill S 4 (Nat.lt_succ_self 4) (fun e => Nat.noConfusion e) hre'
      | 3, _ =>
        rw [show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (3 + 3) = pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta 1 from Quint3.zt_mod LibInt.intR 1 1] at hre'
        exact kill S 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 3)) (fun e => Nat.noConfusion e) hre'
      | 4, _ =>
        rw [show pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta (4 + 4) = pw (Cyclo5.cyc5 LibInt.intR) Quint4.zeta 3 from Quint3.zt_mod LibInt.intR 1 3] at hre'
        exact kill S 3 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))) (fun e => Nat.noConfusion e) hre'
      | k + 5, hk => exact absurd hk (fun h => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) h))

theorem chib_sum (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : sumK (Cyclo5.cyc5 LibInt.intR) (chib n w) (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 LibInt.intR).zero :=
  (reindex (Cyclo5.cyc5 LibInt.intR) _ (CMInert.complete_allZ (2 * (5 * n + 4) + 1 + 1) (Cyclo5.cyc5 LibInt.intR)) (CharSumGen.iv (2 * (5 * n + 4))) (CharSumGen.iv (2 * (5 * n + 4))) (CharSumGen.iv_iv (2 * (5 * n + 4)) hpr) (CharSumGen.iv_iv (2 * (5 * n + 4)) hpr) (Quint4.chi5 n w)).trans (Quint4.chi5_sum n hpr w hw1 hw5)
theorem rhob_sum (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : sumK (Cyclo5.cyc5 LibInt.intR) (rhob n w) (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 LibInt.intR).zero :=
  (reindex (Cyclo5.cyc5 LibInt.intR) _ (CMInert.complete_allZ (2 * (5 * n + 4) + 1 + 1) (Cyclo5.cyc5 LibInt.intR)) (CharSumGen.iv (2 * (5 * n + 4))) (CharSumGen.iv (2 * (5 * n + 4))) (CharSumGen.iv_iv (2 * (5 * n + 4)) hpr) (CharSumGen.iv_iv (2 * (5 * n + 4)) hpr) (rho n w)).trans (rho_sum n hpr w hw1 hw5)

theorem chib_one (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : chib n w (ring (2 * (5 * n + 4) + 1 + 1)).one = (Cyclo5.cyc5 LibInt.intR).one := by
  unfold chib; rw [show CharSumGen.iv (2 * (5 * n + 4)) (ring (2 * (5 * n + 4) + 1 + 1)).one = (ring (2 * (5 * n + 4) + 1 + 1)).one from CubicChar.pw_one'' (ring (2 * (5 * n + 4) + 1 + 1)) _, chi_one n hpr w hw1 hw5]
theorem chib_zero (w : Zp (2 * (5 * n + 4) + 1 + 1)) : chib n w (ring (2 * (5 * n + 4) + 1 + 1)).zero = (Cyclo5.cyc5 LibInt.intR).zero := by unfold chib; rw [CharSumGen.iv_zero, Quint4.chi5_zero]
theorem rho_one (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : rho n w (ring (2 * (5 * n + 4) + 1 + 1)).one = (Cyclo5.cyc5 LibInt.intR).one := by unfold rho; rw [chi_one n hpr w hw1 hw5]; lib_ring
theorem rho_zero (w : Zp (2 * (5 * n + 4) + 1 + 1)) : rho n w (ring (2 * (5 * n + 4) + 1 + 1)).zero = (Cyclo5.cyc5 LibInt.intR).zero := by unfold rho; rw [Quint4.chi5_zero]; lib_ring
theorem rhob_one (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : rhob n w (ring (2 * (5 * n + 4) + 1 + 1)).one = (Cyclo5.cyc5 LibInt.intR).one := by
  unfold rhob; rw [show CharSumGen.iv (2 * (5 * n + 4)) (ring (2 * (5 * n + 4) + 1 + 1)).one = (ring (2 * (5 * n + 4) + 1 + 1)).one from CubicChar.pw_one'' (ring (2 * (5 * n + 4) + 1 + 1)) _, rho_one n hpr w hw1 hw5]
theorem rhob_zero (w : Zp (2 * (5 * n + 4) + 1 + 1)) : rhob n w (ring (2 * (5 * n + 4) + 1 + 1)).zero = (Cyclo5.cyc5 LibInt.intR).zero := by unfold rhob; rw [CharSumGen.iv_zero, rho_zero]

theorem chib_neg1 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one) = (Cyclo5.cyc5 LibInt.intR).one := by
  calc chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one) = (Cyclo5.cyc5 LibInt.intR).mul (chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) (Quint4.chi5 n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) := by rw [Quint4.chi5_neg1 n hpr w hw1 hw5]; lib_ring
    _ = Quint4.chi5 n w ((ring (2 * (5 * n + 4) + 1 + 1)).mul (CharSumGen.iv (2 * (5 * n + 4)) ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) := by unfold chib; rw [Quint4.chi5_mul n hpr w hw1 hw5]
    _ = (Cyclo5.cyc5 LibInt.intR).one := by rw [CharSumGen.iv_mul (2 * (5 * n + 4)) hpr _ (neg1_ne n), chi_one n hpr w hw1 hw5]
theorem rhob_neg1 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : rhob n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one) = (Cyclo5.cyc5 LibInt.intR).one := by
  show (Cyclo5.cyc5 LibInt.intR).mul (chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) (chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) = (Cyclo5.cyc5 LibInt.intR).one
  rw [chib_neg1 n hpr w hw1 hw5]; lib_ring

theorem gt_sq (ψ : Zp (2 * (5 * n + 4) + 1 + 1) → Int × Int × Int × Int) (c : Zp (2 * (5 * n + 4) + 1 + 1)) :
    gt (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (gmul (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (CharSumGen.Gv (2 * (5 * n + 4)) (ψ)) (CharSumGen.Gv (2 * (5 * n + 4)) (ψ))) c = sumK (Cyclo5.cyc5 LibInt.intR) (fun a => (Cyclo5.cyc5 LibInt.intR).mul (ψ a) (ψ ((ring (2 * (5 * n + 4) + 1 + 1)).add c ((ring (2 * (5 * n + 4) + 1 + 1)).neg a)))) (CharSumGen.LL (2 * (5 * n + 4))) := by
  rw [gt_mul]; exact sumK_ext (Cyclo5.cyc5 LibInt.intR) _ _ (fun a => by unfold CharSumGen.Gv; rw [gt_tb, gt_tb]) _

/-- the X-shape of ψ ⋆ ψ' when ψ'(b) = ψ(b⁻¹). -/
theorem conv_X (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (ψ ψ' : Zp (2 * (5 * n + 4) + 1 + 1) → Int × Int × Int × Int) (hm : ∀ x y, ψ ((ring (2 * (5 * n + 4) + 1 + 1)).mul x y) = (Cyclo5.cyc5 LibInt.intR).mul (ψ x) (ψ y)) (hm' : ∀ x y, ψ' ((ring (2 * (5 * n + 4) + 1 + 1)).mul x y) = (Cyclo5.cyc5 LibInt.intR).mul (ψ' x) (ψ' y))
    (h1 : ψ (ring (2 * (5 * n + 4) + 1 + 1)).one = (Cyclo5.cyc5 LibInt.intR).one) (h0 : ψ (ring (2 * (5 * n + 4) + 1 + 1)).zero = (Cyclo5.cyc5 LibInt.intR).zero) (hs : sumK (Cyclo5.cyc5 LibInt.intR) ψ (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 LibInt.intR).zero) (hiv : ∀ b, ψ' b = ψ (CharSumGen.iv (2 * (5 * n + 4)) b)) :
    gmul (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (CharSumGen.Gv (2 * (5 * n + 4)) (ψ)) (CharSumGen.Gv (2 * (5 * n + 4)) (ψ')) = gmul (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero (ψ' ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one))) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) :=
  ext (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) _ _ (fun c => by
    rw [CharSumGen.conv_D (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ψ ψ' hm' c, JacobiNorm.mono0_mulg, CharSumGen.gt_X]
    rw [sumK_ext (Cyclo5.cyc5 LibInt.intR) _ _ (fun b => by rw [hiv b])]
    by_cases hc : c = (ring (2 * (5 * n + 4) + 1 + 1)).zero
    · rw [hc]
      rw [sumK_ext (Cyclo5.cyc5 LibInt.intR) _ _ (fun b => by rw [(ring (2 * (5 * n + 4) + 1 + 1)).zero_add]), CharSumGen.D_zero (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) hpr ψ hm h1 h0]
      unfold delta; rw [ite_pos' _ _ rfl]; lib_ring
    · rw [CharSumGen.D_ne (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) hpr ψ hm h1 h0 hs c hc]
      unfold delta; rw [ite_neg' _ _ hc]; lib_ring)

theorem E2gen (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (ψ : Zp (2 * (5 * n + 4) + 1 + 1) → Int × Int × Int × Int) (hm : ∀ x y, ψ ((ring (2 * (5 * n + 4) + 1 + 1)).mul x y) = (Cyclo5.cyc5 LibInt.intR).mul (ψ x) (ψ y)) (r : Zp (2 * (5 * n + 4) + 1 + 1) → Int × Int × Int × Int)
    (hr : ∀ c, (Cyclo5.cyc5 LibInt.intR).mul (ψ c) (ψ c) = r c) (hr0 : r (ring (2 * (5 * n + 4) + 1 + 1)).zero = (Cyclo5.cyc5 LibInt.intR).zero) (hsr : sumK (Cyclo5.cyc5 LibInt.intR) r (CharSumGen.LL (2 * (5 * n + 4))) = (Cyclo5.cyc5 LibInt.intR).zero) :
    gmul (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (CharSumGen.Gv (2 * (5 * n + 4)) (ψ)) (CharSumGen.Gv (2 * (5 * n + 4)) (ψ)) = gmul (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (ψ)))) (CharSumGen.Gv (2 * (5 * n + 4)) (r)) :=
  ext (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) _ _ (fun c => by
    rw [gt_sq, JacobiNorm.mono0_mulg]
    unfold CharSumGen.Gv; rw [gt_tb]
    by_cases hc : c = (ring (2 * (5 * n + 4) + 1 + 1)).zero
    · rw [hc, CharSumGen.S_zero (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ψ hm, hr0, sumK_ext (Cyclo5.cyc5 LibInt.intR) _ _ hr, hsr]; lib_ring
    · rw [CharSumGen.S_ne (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) hpr ψ hm c hc, hr]; lib_ring)

theorem E1 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : gmul (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (CharSumGen.Gv (2 * (5 * n + 4)) ((Quint4.chi5 n w))) (CharSumGen.Gv (2 * (5 * n + 4)) ((chib n w))) = gmul (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero (chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one))) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) :=
  conv_X n hpr _ _ (Quint4.chi5_mul n hpr w hw1 hw5) (chib_mul n hpr w hw1 hw5) (chi_one n hpr w hw1 hw5) (Quint4.chi5_zero n w) (Quint4.chi5_sum n hpr w hw1 hw5) (fun _ => rfl)

theorem E4 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : gmul (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (CharSumGen.Gv (2 * (5 * n + 4)) ((rho n w))) (CharSumGen.Gv (2 * (5 * n + 4)) ((rhob n w))) = gmul (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((Cyclo5.cyc5 LibInt.intR).one)) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) := by
  rw [conv_X n hpr _ _ (rho_mul n hpr w hw1 hw5) (rhob_mul n hpr w hw1 hw5) (rho_one n hpr w hw1 hw5) (rho_zero n w) (rho_sum n hpr w hw1 hw5) (fun _ => rfl), rhob_neg1 n hpr w hw1 hw5]

theorem conj5_mul : ∀ x y : Int × Int × Int × Int, conj5 ((Cyclo5.cyc5 LibInt.intR).mul x y) = (Cyclo5.cyc5 LibInt.intR).mul (conj5 x) (conj5 y)
  | (a0, a1, a2, a3), (b0, b1, b2, b3) => by
    apply Prod.ext
    · show ((((a0 * b0) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) + ((a2 * b3) + (a3 * b2))) + (-((((a0 * b1) + (a1 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) + (a3 * b3)))) = ((((a0 + (-a1)) * (b0 + (-b1))) + (-((((-a1) * (b2 + (-b1))) + ((a3 + (-a1)) * (b3 + (-b1)))) + ((a2 + (-a1)) * (-b1))))) + (((a3 + (-a1)) * (b2 + (-b1))) + ((a2 + (-a1)) * (b3 + (-b1)))))
      lib_int
    apply Prod.ext
    · show (-((((a0 * b1) + (a1 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) + (a3 * b3))) = (((((a0 + (-a1)) * (-b1)) + ((-a1) * (b0 + (-b1)))) + (-((((-a1) * (b2 + (-b1))) + ((a3 + (-a1)) * (b3 + (-b1)))) + ((a2 + (-a1)) * (-b1))))) + ((a2 + (-a1)) * (b2 + (-b1))))
      lib_int
    apply Prod.ext
    · show ((((((a0 * b3) + (a1 * b2)) + (a2 * b1)) + (a3 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) + (-((((a0 * b1) + (a1 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) + (a3 * b3)))) = (((((a0 + (-a1)) * (b3 + (-b1))) + ((-a1) * (-b1))) + ((a3 + (-a1)) * (b0 + (-b1)))) + (-((((-a1) * (b2 + (-b1))) + ((a3 + (-a1)) * (b3 + (-b1)))) + ((a2 + (-a1)) * (-b1)))))
      lib_int
    · show (((((a0 * b2) + (a1 * b1)) + (a2 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) + (-((((a0 * b1) + (a1 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) + (a3 * b3)))) = ((((((a0 + (-a1)) * (b2 + (-b1))) + ((-a1) * (b3 + (-b1)))) + ((a3 + (-a1)) * (-b1))) + ((a2 + (-a1)) * (b0 + (-b1)))) + (-((((-a1) * (b2 + (-b1))) + ((a3 + (-a1)) * (b3 + (-b1)))) + ((a2 + (-a1)) * (-b1)))))
      lib_int

theorem conj5_add : ∀ x y : Int × Int × Int × Int, conj5 ((Cyclo5.cyc5 LibInt.intR).add x y) = (Cyclo5.cyc5 LibInt.intR).add (conj5 x) (conj5 y)
  | (a0, a1, a2, a3), (b0, b1, b2, b3) => by
    apply Prod.ext
    · show ((a0 + b0) + (-(a1 + b1))) = ((a0 + (-a1)) + (b0 + (-b1)))
      lib_int
    apply Prod.ext
    · show (-(a1 + b1)) = ((-a1) + (-b1))
      lib_int
    apply Prod.ext
    · show ((a3 + b3) + (-(a1 + b1))) = ((a3 + (-a1)) + (b3 + (-b1)))
      lib_int
    · show ((a2 + b2) + (-(a1 + b1))) = ((a2 + (-a1)) + (b2 + (-b1)))
      lib_int

theorem conj5_sum {A' : Type} (f : A' → Int × Int × Int × Int) : ∀ l : List A', conj5 (sumK (Cyclo5.cyc5 LibInt.intR) f l) = sumK (Cyclo5.cyc5 LibInt.intR) (fun a => conj5 (f a)) l
  | [] => rfl
  | a :: l => by
    show conj5 ((Cyclo5.cyc5 LibInt.intR).add (f a) (sumK (Cyclo5.cyc5 LibInt.intR) f l)) = (Cyclo5.cyc5 LibInt.intR).add (conj5 (f a)) (sumK (Cyclo5.cyc5 LibInt.intR) (fun a => conj5 (f a)) l)
    rw [conj5_add, conj5_sum f l]

theorem Jb_conj (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : (CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((chib n w))) = conj5 (CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((Quint4.chi5 n w))) := by
  unfold CharSumGen.Jp; rw [conj5_sum]
  exact sumK_ext (Cyclo5.cyc5 LibInt.intR) _ _ (fun t => by unfold chib; rw [conj5_mul, chi_iv n hpr w hw1 hw5, chi_iv n hpr w hw1 hw5]) _

theorem sum_one5 : ∀ k, sumK (Cyclo5.cyc5 LibInt.intR) (fun _ : Zp (2 * (5 * n + 4) + 1 + 1) => (Cyclo5.cyc5 LibInt.intR).one) (CMInert.allZ (2 * (5 * n + 4) + 1 + 1) k) = (Int.ofNat k, 0, 0, 0)
  | 0 => rfl
  | k + 1 => by
    show sumK (Cyclo5.cyc5 LibInt.intR) (fun _ : Zp (2 * (5 * n + 4) + 1 + 1) => (Cyclo5.cyc5 LibInt.intR).one) (CMInert.allZ (2 * (5 * n + 4) + 1 + 1) k ++ [mk (2 * (5 * n + 4) + 1 + 1) k]) = _
    rw [sumK_append, sum_one5 k]
    rfl

theorem scal_cancel (k : Nat) : ∀ u v : Int × Int × Int × Int, (Cyclo5.cyc5 LibInt.intR).mul u (Int.ofNat (k + 1), 0, 0, 0) = (Cyclo5.cyc5 LibInt.intR).mul v (Int.ofNat (k + 1), 0, 0, 0) → u = v
  | (m0, m1, m2, m3), (r0, r1, r2, r3), h => by
    have h0 : ((Cyclo5.cyc5 LibInt.intR).mul (m0, m1, m2, m3) (Int.ofNat (k + 1), 0, 0, 0)).1 = ((Cyclo5.cyc5 LibInt.intR).mul (r0, r1, r2, r3) (Int.ofNat (k + 1), 0, 0, 0)).1 := congrArg (fun s => s.1) h
    change (((m0 * Int.ofNat (k + 1)) + (-(((m1 * 0) + (m2 * 0)) + (m3 * 0)))) + ((m2 * 0) + (m3 * 0))) = (((r0 * Int.ofNat (k + 1)) + (-(((r1 * 0) + (r2 * 0)) + (r3 * 0)))) + ((r2 * 0) + (r3 * 0))) at h0
    have e0 : m0 = r0 := JacobiNorm.int_cancel _ _ k (by rw [show m0 * Int.ofNat (k + 1) = (((m0 * Int.ofNat (k + 1)) + (-(((m1 * 0) + (m2 * 0)) + (m3 * 0)))) + ((m2 * 0) + (m3 * 0))) by lib_int, h0]; lib_int)
    have h1 : ((Cyclo5.cyc5 LibInt.intR).mul (m0, m1, m2, m3) (Int.ofNat (k + 1), 0, 0, 0)).2.1 = ((Cyclo5.cyc5 LibInt.intR).mul (r0, r1, r2, r3) (Int.ofNat (k + 1), 0, 0, 0)).2.1 := congrArg (fun s => s.2.1) h
    change ((((m0 * 0) + (m1 * Int.ofNat (k + 1))) + (-(((m1 * 0) + (m2 * 0)) + (m3 * 0)))) + (m3 * 0)) = ((((r0 * 0) + (r1 * Int.ofNat (k + 1))) + (-(((r1 * 0) + (r2 * 0)) + (r3 * 0)))) + (r3 * 0)) at h1
    have e1 : m1 = r1 := JacobiNorm.int_cancel _ _ k (by rw [show m1 * Int.ofNat (k + 1) = ((((m0 * 0) + (m1 * Int.ofNat (k + 1))) + (-(((m1 * 0) + (m2 * 0)) + (m3 * 0)))) + (m3 * 0)) by lib_int, h1]; lib_int)
    have h2 : ((Cyclo5.cyc5 LibInt.intR).mul (m0, m1, m2, m3) (Int.ofNat (k + 1), 0, 0, 0)).2.2.1 = ((Cyclo5.cyc5 LibInt.intR).mul (r0, r1, r2, r3) (Int.ofNat (k + 1), 0, 0, 0)).2.2.1 := congrArg (fun s => s.2.2.1) h
    change ((((m0 * 0) + (m1 * 0)) + (m2 * Int.ofNat (k + 1))) + (-(((m1 * 0) + (m2 * 0)) + (m3 * 0)))) = ((((r0 * 0) + (r1 * 0)) + (r2 * Int.ofNat (k + 1))) + (-(((r1 * 0) + (r2 * 0)) + (r3 * 0)))) at h2
    have e2 : m2 = r2 := JacobiNorm.int_cancel _ _ k (by rw [show m2 * Int.ofNat (k + 1) = ((((m0 * 0) + (m1 * 0)) + (m2 * Int.ofNat (k + 1))) + (-(((m1 * 0) + (m2 * 0)) + (m3 * 0)))) by lib_int, h2]; lib_int)
    have h3 : ((Cyclo5.cyc5 LibInt.intR).mul (m0, m1, m2, m3) (Int.ofNat (k + 1), 0, 0, 0)).2.2.2 = ((Cyclo5.cyc5 LibInt.intR).mul (r0, r1, r2, r3) (Int.ofNat (k + 1), 0, 0, 0)).2.2.2 := congrArg (fun s => s.2.2.2) h
    change (((((m0 * 0) + (m1 * 0)) + (m2 * 0)) + (m3 * Int.ofNat (k + 1))) + (-(((m1 * 0) + (m2 * 0)) + (m3 * 0)))) = (((((r0 * 0) + (r1 * 0)) + (r2 * 0)) + (r3 * Int.ofNat (k + 1))) + (-(((r1 * 0) + (r2 * 0)) + (r3 * 0)))) at h3
    have e3 : m3 = r3 := JacobiNorm.int_cancel _ _ k (by rw [show m3 * Int.ofNat (k + 1) = (((((m0 * 0) + (m1 * 0)) + (m2 * 0)) + (m3 * Int.ofNat (k + 1))) + (-(((m1 * 0) + (m2 * 0)) + (m3 * 0)))) by lib_int, h3]; lib_int)
    rw [e0, e1, e2, e3]

/-- **N(J) = p**: the quintic Jacobi sum J = J(χ, χ) ∈ ℤ[ζ₅] satisfies J · conj(J) = p. -/
theorem quint_norm (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : (Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((Quint4.chi5 n w))) (conj5 (CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((Quint4.chi5 n w)))) = (Int.ofNat (2 * (5 * n + 4) + 1 + 1 + 1), 0, 0, 0) := by
  have h2 := E2gen n hpr _ (Quint4.chi5_mul n hpr w hw1 hw5) (rho n w) (fun c => rfl) (rho_zero n w) (rho_sum n hpr w hw1 hw5)
  have h3 := E2gen n hpr _ (chib_mul n hpr w hw1 hw5) (rhob n w) (fun c => rfl) (rhob_zero n w) (rhob_sum n hpr w hw1 hw5)
  have h1 := E1 n hpr w hw1 hw5
  have h4 := E4 n hpr w hw1 hw5
  have hcm : (Cyclo5.cyc5 LibInt.intR).mul (chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) (chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) = (Cyclo5.cyc5 LibInt.intR).one := by rw [chib_neg1 n hpr w hw1 hw5]; lib_ring
  let G := (gring (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1))
  have key : gmul (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((Quint4.chi5 n w))) (CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((chib n w))))) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) = gmul (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((CharSumGen.Pp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))))) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) := by
    have L : G.mul (G.mul (CharSumGen.Gv (2 * (5 * n + 4)) ((Quint4.chi5 n w))) (CharSumGen.Gv (2 * (5 * n + 4)) ((Quint4.chi5 n w)))) (G.mul (CharSumGen.Gv (2 * (5 * n + 4)) ((chib n w))) (CharSumGen.Gv (2 * (5 * n + 4)) ((chib n w))))
        = G.mul (G.mul (CharSumGen.Gv (2 * (5 * n + 4)) ((Quint4.chi5 n w))) (CharSumGen.Gv (2 * (5 * n + 4)) ((chib n w)))) (G.mul (CharSumGen.Gv (2 * (5 * n + 4)) ((Quint4.chi5 n w))) (CharSumGen.Gv (2 * (5 * n + 4)) ((chib n w)))) := by lib_ring
    have h2' : G.mul (CharSumGen.Gv (2 * (5 * n + 4)) ((Quint4.chi5 n w))) (CharSumGen.Gv (2 * (5 * n + 4)) ((Quint4.chi5 n w))) = G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((Quint4.chi5 n w))))) (CharSumGen.Gv (2 * (5 * n + 4)) ((rho n w))) := h2
    have h3' : G.mul (CharSumGen.Gv (2 * (5 * n + 4)) ((chib n w))) (CharSumGen.Gv (2 * (5 * n + 4)) ((chib n w))) = G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((chib n w))))) (CharSumGen.Gv (2 * (5 * n + 4)) ((rhob n w))) := h3
    have h1' : G.mul (CharSumGen.Gv (2 * (5 * n + 4)) ((Quint4.chi5 n w))) (CharSumGen.Gv (2 * (5 * n + 4)) ((chib n w))) = G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero (chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one))) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) := h1
    have h4' : G.mul (CharSumGen.Gv (2 * (5 * n + 4)) ((rho n w))) (CharSumGen.Gv (2 * (5 * n + 4)) ((rhob n w))) = G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((Cyclo5.cyc5 LibInt.intR).one)) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) := h4
    have hX' : G.mul (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) = G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((CharSumGen.Pp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))))) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) := CharSumGen.XX (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))
    have m2 : ∀ s t, G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero s) (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero t) = mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((Cyclo5.cyc5 LibInt.intR).mul s t) := fun s t => by
      show gmul (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) _ _ = _; rw [mono_mul, show (ring (2 * (5 * n + 4) + 1 + 1)).add (ring (2 * (5 * n + 4) + 1 + 1)).zero (ring (2 * (5 * n + 4) + 1 + 1)).zero = (ring (2 * (5 * n + 4) + 1 + 1)).zero by lib_ring]
    rw [h2', h3', h1'] at L
    rw [show G.mul (G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((Quint4.chi5 n w))))) (CharSumGen.Gv (2 * (5 * n + 4)) ((rho n w)))) (G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((chib n w))))) (CharSumGen.Gv (2 * (5 * n + 4)) ((rhob n w))))
        = G.mul (G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((Quint4.chi5 n w))))) (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((chib n w)))))) (G.mul (CharSumGen.Gv (2 * (5 * n + 4)) ((rho n w))) (CharSumGen.Gv (2 * (5 * n + 4)) ((rhob n w)))) by lib_ring,
      h4', m2, show G.mul (G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero (chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one))) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)))) (G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero (chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one))) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))))
        = G.mul (G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero (chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one))) (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero (chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)))) (G.mul (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)))) by lib_ring,
      hX', m2, hcm, show G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((Quint4.chi5 n w))) (CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((chib n w))))) (G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((Cyclo5.cyc5 LibInt.intR).one)) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))))
        = G.mul (G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((Quint4.chi5 n w))) (CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((chib n w))))) (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((Cyclo5.cyc5 LibInt.intR).one))) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) by lib_ring,
      m2, show G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((Cyclo5.cyc5 LibInt.intR).one)) (G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((CharSumGen.Pp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))))) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)))) = G.mul (G.mul (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((Cyclo5.cyc5 LibInt.intR).one)) (mono (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).zero ((CharSumGen.Pp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)))))) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) by lib_ring,
      m2, (Cyclo5.cyc5 LibInt.intR).mul_comm _ (Cyclo5.cyc5 LibInt.intR).one, (Cyclo5.cyc5 LibInt.intR).one_mul, (Cyclo5.cyc5 LibInt.intR).one_mul] at L
    exact L
  have k0 := congrArg (fun u => gt (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) u (ring (2 * (5 * n + 4) + 1 + 1)).zero) key
  have k1 : (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((Quint4.chi5 n w))) (CharSumGen.Jp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) ((chib n w)))) (gt (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) (ring (2 * (5 * n + 4) + 1 + 1)).zero) = (Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.Pp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) (gt (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) (ring (2 * (5 * n + 4) + 1 + 1)).zero) := by
    have := k0
    rw [JacobiNorm.mono0_mulg, JacobiNorm.mono0_mulg] at this
    exact this
  have hP : (CharSumGen.Pp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) = (Int.ofNat (2 * (5 * n + 4) + 1 + 1 + 1), 0, 0, 0) := sum_one5 n _
  have hX0 : gt (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4) + 1 + 1) (CharSumGen.Xv (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) (ring (2 * (5 * n + 4) + 1 + 1)).zero = (Int.ofNat (2 * (5 * n + 4) + 1 + 1), 0, 0, 0) := by
    rw [CharSumGen.gt_X]; unfold delta; rw [ite_pos' _ _ rfl, (Cyclo5.cyc5 LibInt.intR).mul_comm, (Cyclo5.cyc5 LibInt.intR).one_mul, hP]
    apply Prod.ext
    · show Int.ofNat (2 * (5 * n + 4) + 1 + 1) + 1 + -1 = Int.ofNat (2 * (5 * n + 4) + 1 + 1); lib_int
    apply Prod.ext
    · show (0 : Int) + -0 = 0; rfl
    apply Prod.ext
    · show (0 : Int) + -0 = 0; rfl
    · show (0 : Int) + -0 = 0; rfl
  rw [hX0, hP, Jb_conj n hpr w hw1 hw5] at k1
  exact scal_cancel (2 * (5 * n + 4) + 1) _ _ k1

end Quint5

#print axioms Quint5.chi_one
#print axioms Quint5.neg1_ne
#print axioms Quint5.chi_iv
#print axioms Quint5.rho_mul
#print axioms Quint5.chib_mul
#print axioms Quint5.rhob_mul
#print axioms Quint5.kill
#print axioms Quint5.rho_sum
#print axioms Quint5.chib_sum
#print axioms Quint5.rhob_sum
#print axioms Quint5.chib_one
#print axioms Quint5.chib_zero
#print axioms Quint5.rho_one
#print axioms Quint5.rho_zero
#print axioms Quint5.rhob_one
#print axioms Quint5.rhob_zero
#print axioms Quint5.chib_neg1
#print axioms Quint5.rhob_neg1
#print axioms Quint5.gt_sq
#print axioms Quint5.conv_X
#print axioms Quint5.E2gen
#print axioms Quint5.E1
#print axioms Quint5.E4
#print axioms Quint5.conj5_mul
#print axioms Quint5.conj5_add
#print axioms Quint5.conj5_sum
#print axioms Quint5.Jb_conj
#print axioms Quint5.sum_one5
#print axioms Quint5.scal_cancel
#print axioms Quint5.quint_norm
