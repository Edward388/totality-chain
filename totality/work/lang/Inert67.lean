/-
  lang/Inert67 — T48/T50: **the ℚ(√−67) Hecke character at inert primes** (χ₆₇(p) = −1), via the Legendre symbol:
    cast_en, en_mod67   N(z) ≡ ρ(z)² (mod 67) (68N = ρ² + 67a²), so χ₆₇(N(z)) ≠ −1
    cw67_zero, inert_div, factor_inert, prim_inert, cw67_even, pow_odd, cw67_odd   (port of Inert19)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.HeckePrime67

namespace Inert67

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius Euc67 Prim67 Uniq67 Prime67 HeckeMult67

variable (P : Nat)

theorem cast_en (z : Int × Int) : LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (en z) = (ZMod.ring (2 * 32 + 1 + 1)).mul (Prim67.cr z) (Prim67.cr z) := by
  have e44 : 68 * en z = Prim67.rho z * Prim67.rho z + 67 * (z.1 * z.1) := by
    show 68 * (z.1 * z.1 + z.1 * z.2 + 17 * (z.2 * z.2)) = (z.1 + 34 * z.2) * (z.1 + 34 * z.2) + 67 * (z.1 * z.1); lib_int
  have h1 : LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (68 * en z) = LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (en z) := by
    rw [HasseDavenport.castZ_mul, show LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) 68 = (ZMod.ring (2 * 32 + 1 + 1)).one from rfl]; lib_ring
  rw [← h1, e44, IntCast.castZ_add, HasseDavenport.castZ_mul, Prim67.cz67]; unfold Prim67.cr; lib_ring

/-- N(z) is never a non-residue mod 67. -/
theorem en_mod67 (z : Int × Int) (n : Nat) (hn : QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat n)) = -1) (h : en z = Int.ofNat n) : False := by
  rw [← h, cast_en] at hn
  by_cases h0 : Prim67.cr z = (ZMod.ring (2 * 32 + 1 + 1)).zero
  · rw [h0, show (ZMod.ring (2 * 32 + 1 + 1)).mul (ZMod.ring (2 * 32 + 1 + 1)).zero (ZMod.ring (2 * 32 + 1 + 1)).zero = (ZMod.ring (2 * 32 + 1 + 1)).zero by lib_ring, QChar.chi_zero] at hn; exact Int.noConfusion hn
  · rw [QChar.chi_sq 32 Prim67.prime67 _ h0] at hn; exact Int.noConfusion hn

/-- **c_W(n) = 0 for n a non-residue mod 67.** -/
theorem cw67_zero (W : Int × Int → Int × Int) (n : Nat) (hn : QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat n)) = -1) : cw67 W n = (Ring67.ring67 LibInt.intR).zero := by
  unfold cw67
  rw [sumK_ext (Ring67.ring67 LibInt.intR) _ (fun _ => (Ring67.ring67 LibInt.intR).zero) (fun z => by
    rw [I67_neg _ _ (fun h => en_mod67 z n hn h.1)]; lib_ring)]
  exact zsum67 _

def Pi : Int × Int := (Int.ofNat (P + 1 + 1), 0)

theorem en_Pi : en (Pi P) = Int.ofNat ((P + 1 + 1) * (P + 1 + 1)) := by
  show Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) + Int.ofNat (P + 1 + 1) * 0 + 17 * (0 * 0) = Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)
  lib_int

theorem nrm_Pi : nrm (Pi P) = (P + 1 + 1) * (P + 1 + 1) := Int.ofNat.inj (by rw [nrm_cast, en_Pi])

theorem cj_Pi : cj (Pi P) = Pi P := Prod.ext (by show Int.ofNat (P + 1 + 1) + 0 = Int.ofNat (P + 1 + 1); lib_int) (by show -(0 : Int) = 0; rfl)

theorem not_p (hc : QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) (z : Int × Int) (h : nrm z = P + 1 + 1) : False :=
  en_mod67 z (P + 1 + 1) hc (by rw [← nrm_cast, h])

theorem dvd_conv (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) : ∀ d, d ∣ (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1 :=
  fun d ⟨c, hc⟩ => hpr d ⟨c, by rw [hc]; lib_nat⟩

/-- the two factor case: a b = p², p ∤ … ⇒ a = 1 or b = 1 (a = p is excluded separately). -/
theorem split_sq (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Nat) (h : a * b = (P + 1 + 1) * (P + 1 + 1)) :
    a = 1 ∨ b = 1 ∨ a = P + 1 + 1 := by
  cases euclid_prime (dvd_conv P hpr) (show (P + 1 + 1) ∣ a * b from ⟨P + 1 + 1, h⟩) with
  | inl ha =>
    obtain ⟨s, hs⟩ := ha
    have e : s * b = P + 1 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (P + 1)) (by rw [show (P + 1 + 1) * (s * b) = (P + 1 + 1) * s * b by lib_nat, ← hs, h])
    cases hpr s ⟨b, by rw [← e]; lib_nat⟩ with
    | inl s1 => exact Or.inr (Or.inr (by rw [hs, s1]; lib_nat))
    | inr sp =>
      refine Or.inr (Or.inl ?_)
      rw [sp] at e
      exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (P + 1)) (e.trans (Nat.mul_one _).symm)
  | inr hb =>
    obtain ⟨s, hs⟩ := hb
    have e : a * s = P + 1 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (P + 1)) (by
      rw [show (P + 1 + 1) * (a * s) = a * ((P + 1 + 1) * s) by lib_nat, ← hs, h])
    cases hpr a ⟨s, by rw [← e]; lib_nat⟩ with
    | inl a1 => exact Or.inl a1
    | inr ap => exact Or.inr (Or.inr ap)

/-- **p ≡ 2 (mod 3) stays prime in ℤ[ω].** -/
theorem inert_div (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) (x y : Int × Int)
    (h : Dvd' (Pi P) ((Ring67.ring67 LibInt.intR).mul x y)) : Dvd' (Pi P) x ∨ Dvd' (Pi P) y := by
  match egcd_exists (Pi P) x with
  | ⟨d, X, Y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
    have hdc : nrm d * nrm c1 = (P + 1 + 1) * (P + 1 + 1) := by rw [← nrm_mul, ← hc1, nrm_Pi]
    rcases split_sq P hpr _ _ hdc with h1 | h1 | h1
    · refine Or.inr (eeuclid (Pi P) x y ((Ring67.ring67 LibInt.intR).mul (cj d) X) ((Ring67.ring67 LibInt.intR).mul (cj d) Y) ?_ h)
      rw [show (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul (cj d) X) (Pi P)) ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul (cj d) Y) x)
          = (Ring67.ring67 LibInt.intR).mul (cj d) ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul X (Pi P)) ((Ring67.ring67 LibInt.intR).mul Y x)) by lib_ring,
        ← hd, (Ring67.ring67 LibInt.intR).mul_comm, unit_inv d h1]
    · refine Or.inl ⟨(Ring67.ring67 LibInt.intR).mul (cj c1) c2, ?_⟩
      have hd' : d = (Ring67.ring67 LibInt.intR).mul (Pi P) (cj c1) := by
        rw [hc1]
        calc d = (Ring67.ring67 LibInt.intR).mul d (Ring67.ring67 LibInt.intR).one := by lib_ring
          _ = _ := by rw [← unit_inv c1 h1]; lib_ring
      rw [hc2, hd']; lib_ring
    · exact (not_p P hc d h1).elim

theorem nat_pow2 (k : Nat) : (P + 1 + 1) ^ (2 * (k + 1)) = (P + 1 + 1) * (P + 1 + 1) * (P + 1 + 1) ^ (2 * k) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by lib_nat]
  show (P + 1 + 1) ^ (2 * k) * (P + 1 + 1) * (P + 1 + 1) = _
  lib_nat

/-- **Factorisation above an inert prime.** -/
theorem factor_inert (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) : ∀ k (α : Int × Int),
    nrm α = (P + 1 + 1) ^ (2 * k) → ∃ u, nrm u = 1 ∧ α = (Ring67.ring67 LibInt.intR).mul u (pw (Ring67.ring67 LibInt.intR) (Pi P) k)
  | 0, α, h => ⟨α, h, by show α = (Ring67.ring67 LibInt.intR).mul α (Ring67.ring67 LibInt.intR).one; lib_ring⟩
  | k + 1, α, h => by
    have hdiv : Dvd' (Pi P) ((Ring67.ring67 LibInt.intR).mul α (cj α)) := by
      refine ⟨(Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)), 0), ?_⟩
      rw [mul_cj, ← nrm_cast, h, nat_pow2]
      apply Prod.ext
      · show Int.ofNat ((P + 1 + 1) * (P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) = Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) + -(0 * 0)
        show Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ (2 * k)) = _
        show _ = Int.ofNat (P + 1 + 1) * (Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ (2 * k))) + -(0 * 0)
        lib_int
      · show (0 : Int) = Int.ofNat (P + 1 + 1) * 0 + 0 * Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) + -(0 * 0); lib_int
    have cancel : ∀ β : Int × Int, nrm ((Ring67.ring67 LibInt.intR).mul (Pi P) β) = (P + 1 + 1) ^ (2 * (k + 1)) → nrm β = (P + 1 + 1) ^ (2 * k) := fun β hb => by
      rw [nrm_mul, nrm_Pi, nat_pow2] at hb
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) hb
    have hβ : ∃ β, α = (Ring67.ring67 LibInt.intR).mul (Pi P) β := by
      cases inert_div P hpr hc α (cj α) hdiv with
      | inl hα => exact hα
      | inr hα =>
        obtain ⟨β, hβ⟩ := hα
        exact ⟨cj β, by rw [← cj_Pi P, ← cj_mul, ← hβ, cj_cj]⟩
    obtain ⟨β, hβ⟩ := hβ
    obtain ⟨u, hu, he⟩ := factor_inert hpr hc k β (cancel β (by rw [← hβ]; exact h))
    refine ⟨u, hu, ?_⟩
    rw [hβ, he]; show _ = (Ring67.ring67 LibInt.intR).mul u ((Ring67.ring67 LibInt.intR).mul (pw (Ring67.ring67 LibInt.intR) (Pi P) k) (Pi P)); lib_ring

def nPi : Int × Int := (-Int.ofNat (P + 1 + 1), 0)

theorem prim_nPi (hc : QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) : Prim67 (nPi P) := by
  show QChar.chi 32 (Prim67.cr (nPi P)) = 1
  have e : Prim67.cr (nPi P) = (ZMod.ring (2 * 32 + 1 + 1)).neg (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat (P + 1 + 1))) := by
    unfold Prim67.cr; rw [show Prim67.rho (nPi P) = -Int.ofNat (P + 1 + 1) by show -Int.ofNat (P + 1 + 1) + 34 * 0 = _; lib_int, HasseDavenport.castZ_neg]
  rw [e, Prim67.chi_neg, hc]; rfl

theorem pw_neg (k : Nat) : pw (Ring67.ring67 LibInt.intR) (Pi P) k =
    (Ring67.ring67 LibInt.intR).mul (pw (Ring67.ring67 LibInt.intR) ((Ring67.ring67 LibInt.intR).neg (Ring67.ring67 LibInt.intR).one) k) (pw (Ring67.ring67 LibInt.intR) (nPi P) k) := by
  rw [← Frobenius.pw_mul]
  congr 1
  apply Prod.ext
  · show Int.ofNat (P + 1 + 1) = -1 * -Int.ofNat (P + 1 + 1) + -(-0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0); lib_int
  · show (0 : Int) = -1 * 0 + -0 * -Int.ofNat (P + 1 + 1) + -0 * 0; lib_int

theorem nrm_neg_one_pw : ∀ k, nrm (pw (Ring67.ring67 LibInt.intR) ((Ring67.ring67 LibInt.intR).neg (Ring67.ring67 LibInt.intR).one) k) = 1
  | 0 => rfl
  | k + 1 => by
    show nrm ((Ring67.ring67 LibInt.intR).mul _ _) = 1
    rw [nrm_mul, nrm_neg_one_pw k]; rfl

/-- **The primary elements of norm p^(2k) are (−p)^k.** -/
theorem prim_inert (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) (k : Nat) (α : Int × Int)
    (hα : nrm α = (P + 1 + 1) ^ (2 * k)) (pα : Prim67 α) : α = pw (Ring67.ring67 LibInt.intR) (nPi P) k := by
  obtain ⟨u, hu, he⟩ := factor_inert P hpr hc k α hα
  rw [pw_neg] at he
  generalize hv : (Ring67.ring67 LibInt.intR).mul u (pw (Ring67.ring67 LibInt.intR) ((Ring67.ring67 LibInt.intR).neg (Ring67.ring67 LibInt.intR).one) k) = v
  have he' : α = (Ring67.ring67 LibInt.intR).mul v (pw (Ring67.ring67 LibInt.intR) (nPi P) k) := by
    rw [he, ← hv]; lib_ring
  have hv1 : nrm v = 1 := by rw [← hv, nrm_mul, hu, nrm_neg_one_pw]
  have v1 := unit_one v _ (nrm_one_eq v hv1) (prim67_pow _ (prim_nPi P hc) k) (by rw [← he']; exact pα)
  rw [he', v1]; lib_ring

theorem nrm_nPi : nrm (nPi P) = (P + 1 + 1) * (P + 1 + 1) := by
  apply Int.ofNat.inj; rw [nrm_cast]
  show -Int.ofNat (P + 1 + 1) * -Int.ofNat (P + 1 + 1) + -Int.ofNat (P + 1 + 1) * 0 + 17 * (0 * 0) = Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)
  lib_int

theorem nrm_nPi_pw (k : Nat) : nrm (pw (Ring67.ring67 LibInt.intR) (nPi P) k) = (P + 1 + 1) ^ (2 * k) := by
  rw [HeckePrime67.nrm_pw, nrm_nPi]
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((P + 1 + 1) * (P + 1 + 1)) ^ k * ((P + 1 + 1) * (P + 1 + 1)) = _
    rw [ih, nat_pow2]; lib_nat

/-- **c_W(p^(2k)) = W((−p)^k)** at an inert prime. -/
theorem cw67_even (W : Int × Int → Int × Int) (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) (k : Nat) :
    cw67 W ((P + 1 + 1) ^ (2 * k)) = W (pw (Ring67.ring67 LibInt.intR) (nPi P) k) := by
  have hPD : PD67 ((P + 1 + 1) ^ (2 * k)) (pw (Ring67.ring67 LibInt.intR) (nPi P) k) :=
    ⟨by rw [← nrm_cast, nrm_nPi_pw], prim67_pow _ (prim_nPi P hc) k⟩
  unfold cw67
  rw [sumK_ext (Ring67.ring67 LibInt.intR) _ (fun z => (Ring67.ring67 LibInt.intR).mul (delta (Ring67.ring67 LibInt.intR) z (pw (Ring67.ring67 LibInt.intR) (nPi P) k)) (W z)) (fun z => by
    by_cases hz : PD67 ((P + 1 + 1) ^ (2 * k)) z
    · have e := prim_inert P hpr hc k z (Int.ofNat.inj (by rw [nrm_cast, hz.1])) hz.2
      rw [I67_pos _ _ hz]; unfold delta; rw [ite_pos' _ _ e]
    · rw [I67_neg _ _ hz]; unfold delta
      rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact hPD))])]
  have hb := abs_le67 _ _ hPD.1
  exact HeckeMult.pick_box (Ring67.ring67 LibInt.intR) W _ _ hb.1 hb.2

theorem pow_odd (hc : QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) : ∀ k, QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)))) = -1
  | 0 => by rw [show (P + 1 + 1) ^ (2 * 0 + 1) = P + 1 + 1 from Nat.one_mul _]; exact hc
  | k + 1 => by
    rw [show (P + 1 + 1) ^ (2 * (k + 1) + 1) = (P + 1 + 1) ^ (2 * k + 1) * ((P + 1 + 1) * (P + 1 + 1)) by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by lib_nat]; show (P + 1 + 1) ^ (2 * k + 1) * (P + 1 + 1) * (P + 1 + 1) = _; lib_nat]
    show QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) * (Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)))) = -1
    rw [HasseDavenport.castZ_mul, HasseDavenport.castZ_mul, QChar.chi_mul 32 Prim67.prime67, QChar.chi_mul 32 Prim67.prime67, pow_odd hc k, hc]; rfl

/-- **c_W(p^(2k+1)) = 0** at an inert prime. -/
theorem cw67_odd (W : Int × Int → Int × Int) (hc : QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) (k : Nat) : cw67 W ((P + 1 + 1) ^ (2 * k + 1)) = (Ring67.ring67 LibInt.intR).zero := by
  exact cw67_zero W _ (pow_odd P hc k)

end Inert67

#print axioms Inert67.cast_en
#print axioms Inert67.en_mod67
#print axioms Inert67.cw67_zero
#print axioms Inert67.en_Pi
#print axioms Inert67.nrm_Pi
#print axioms Inert67.cj_Pi
#print axioms Inert67.not_p
#print axioms Inert67.dvd_conv
#print axioms Inert67.split_sq
#print axioms Inert67.inert_div
#print axioms Inert67.nat_pow2
#print axioms Inert67.factor_inert
#print axioms Inert67.prim_nPi
#print axioms Inert67.pw_neg
#print axioms Inert67.nrm_neg_one_pw
#print axioms Inert67.prim_inert
#print axioms Inert67.nrm_nPi
#print axioms Inert67.nrm_nPi_pw
#print axioms Inert67.cw67_even
#print axioms Inert67.pow_odd
#print axioms Inert67.cw67_odd
