/-
  lang/Inert163 — T48/T50: **the ℚ(√−163) Hecke character at inert primes** (χ₁₆₃(p) = −1), via the Legendre symbol:
    cast_en, en_mod163   N(z) ≡ ρ(z)² (mod 163) (164N = ρ² + 163a²), so χ₁₆₃(N(z)) ≠ −1
    cw163_zero, inert_div, factor_inert, prim_inert, cw163_even, pow_odd, cw163_odd   (port of Inert19)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.HeckePrime163

namespace Inert163

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius Euc163 Prim163 Uniq163 Prime163 HeckeMult163

variable (P : Nat)

/-- E (a² + ab + t b²) = (a + c b)² + D a² when 2c = E, c² = E t, D + 1 = E. -/
theorem sqgen2 (a b c D E t : Int) (h1 : 2 * c = E) (h2 : c * c = E * t) (h3 : D + 1 = E) :
    E * (a * a + a * b + t * (b * b)) = (a + c * b) * (a + c * b) + D * (a * a) := by
  calc E * (a * a + a * b + t * (b * b)) = E * (a * a) + E * (a * b) + (E * t) * (b * b) := by lib_int
    _ = (D + 1) * (a * a) + (2 * c) * (a * b) + (c * c) * (b * b) := by rw [h3, h1, h2]
    _ = _ := by lib_int

theorem cast_en (z : Int × Int) : LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (en z) = (ZMod.ring (2 * 80 + 1 + 1)).mul (Prim163.cr z) (Prim163.cr z) := by
  have e44 : 164 * en z = Prim163.rho z * Prim163.rho z + 163 * (z.1 * z.1) :=
    sqgen2 z.1 z.2 82 163 164 41 rfl rfl rfl
  have h1 : LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (164 * en z) = LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (en z) := by
    rw [show (164 : Int) * en z = 163 * en z + en z by lib_int, IntCast.castZ_add, Prim163.cz163]; lib_ring
  rw [← h1, e44, IntCast.castZ_add, HasseDavenport.castZ_mul, Prim163.cz163]; unfold Prim163.cr; lib_ring

/-- N(z) is never a non-residue mod 163. -/
theorem en_mod163 (z : Int × Int) (n : Nat) (hn : QChar.chi 80 (LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (Int.ofNat n)) = -1) (h : en z = Int.ofNat n) : False := by
  rw [← h, cast_en] at hn
  by_cases h0 : Prim163.cr z = (ZMod.ring (2 * 80 + 1 + 1)).zero
  · rw [h0, show (ZMod.ring (2 * 80 + 1 + 1)).mul (ZMod.ring (2 * 80 + 1 + 1)).zero (ZMod.ring (2 * 80 + 1 + 1)).zero = (ZMod.ring (2 * 80 + 1 + 1)).zero by lib_ring, QChar.chi_zero] at hn; exact Int.noConfusion hn
  · rw [QChar.chi_sq 80 Prim163.prime163 _ h0] at hn; exact Int.noConfusion hn

/-- **c_W(n) = 0 for n a non-residue mod 163.** -/
theorem cw163_zero (W : Int × Int → Int × Int) (n : Nat) (hn : QChar.chi 80 (LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (Int.ofNat n)) = -1) : cw163 W n = (Ring163.ring163 LibInt.intR).zero := by
  unfold cw163
  rw [sumK_ext (Ring163.ring163 LibInt.intR) _ (fun _ => (Ring163.ring163 LibInt.intR).zero) (fun z => by
    rw [I163_neg _ _ (fun h => en_mod163 z n hn h.1)]; lib_ring)]
  exact zsum163 _

def Pi : Int × Int := (Int.ofNat (P + 1 + 1), 0)

theorem en_Pi : en (Pi P) = Int.ofNat ((P + 1 + 1) * (P + 1 + 1)) := by
  show Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) + Int.ofNat (P + 1 + 1) * 0 + 41 * (0 * 0) = Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)
  lib_int

theorem nrm_Pi : nrm (Pi P) = (P + 1 + 1) * (P + 1 + 1) := Int.ofNat.inj (by rw [nrm_cast, en_Pi])

theorem cj_Pi : cj (Pi P) = Pi P := Prod.ext (by show Int.ofNat (P + 1 + 1) + 0 = Int.ofNat (P + 1 + 1); lib_int) (by show -(0 : Int) = 0; rfl)

theorem not_p (hc : QChar.chi 80 (LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) (z : Int × Int) (h : nrm z = P + 1 + 1) : False :=
  en_mod163 z (P + 1 + 1) hc (by rw [← nrm_cast, h])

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
theorem inert_div (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : QChar.chi 80 (LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) (x y : Int × Int)
    (h : Dvd' (Pi P) ((Ring163.ring163 LibInt.intR).mul x y)) : Dvd' (Pi P) x ∨ Dvd' (Pi P) y := by
  match egcd_exists (Pi P) x with
  | ⟨d, X, Y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
    have hdc : nrm d * nrm c1 = (P + 1 + 1) * (P + 1 + 1) := by rw [← nrm_mul, ← hc1, nrm_Pi]
    rcases split_sq P hpr _ _ hdc with h1 | h1 | h1
    · refine Or.inr (eeuclid (Pi P) x y ((Ring163.ring163 LibInt.intR).mul (cj d) X) ((Ring163.ring163 LibInt.intR).mul (cj d) Y) ?_ h)
      rw [show (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul (cj d) X) (Pi P)) ((Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul (cj d) Y) x)
          = (Ring163.ring163 LibInt.intR).mul (cj d) ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul X (Pi P)) ((Ring163.ring163 LibInt.intR).mul Y x)) by lib_ring,
        ← hd, (Ring163.ring163 LibInt.intR).mul_comm, unit_inv d h1]
    · refine Or.inl ⟨(Ring163.ring163 LibInt.intR).mul (cj c1) c2, ?_⟩
      have hd' : d = (Ring163.ring163 LibInt.intR).mul (Pi P) (cj c1) := by
        rw [hc1]
        calc d = (Ring163.ring163 LibInt.intR).mul d (Ring163.ring163 LibInt.intR).one := by lib_ring
          _ = _ := by rw [← unit_inv c1 h1]; lib_ring
      rw [hc2, hd']; lib_ring
    · exact (not_p P hc d h1).elim

theorem nat_pow2 (k : Nat) : (P + 1 + 1) ^ (2 * (k + 1)) = (P + 1 + 1) * (P + 1 + 1) * (P + 1 + 1) ^ (2 * k) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by lib_nat]
  show (P + 1 + 1) ^ (2 * k) * (P + 1 + 1) * (P + 1 + 1) = _
  lib_nat

/-- **Factorisation above an inert prime.** -/
theorem factor_inert (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : QChar.chi 80 (LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) : ∀ k (α : Int × Int),
    nrm α = (P + 1 + 1) ^ (2 * k) → ∃ u, nrm u = 1 ∧ α = (Ring163.ring163 LibInt.intR).mul u (pw (Ring163.ring163 LibInt.intR) (Pi P) k)
  | 0, α, h => ⟨α, h, by show α = (Ring163.ring163 LibInt.intR).mul α (Ring163.ring163 LibInt.intR).one; lib_ring⟩
  | k + 1, α, h => by
    have hdiv : Dvd' (Pi P) ((Ring163.ring163 LibInt.intR).mul α (cj α)) := by
      refine ⟨(Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)), 0), ?_⟩
      rw [mul_cj, ← nrm_cast, h, nat_pow2]
      apply Prod.ext
      · show Int.ofNat ((P + 1 + 1) * (P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) = Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) + -(0 * 0)
        show Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ (2 * k)) = _
        show _ = Int.ofNat (P + 1 + 1) * (Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ (2 * k))) + -(0 * 0)
        lib_int
      · show (0 : Int) = Int.ofNat (P + 1 + 1) * 0 + 0 * Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) + -(0 * 0); lib_int
    have cancel : ∀ β : Int × Int, nrm ((Ring163.ring163 LibInt.intR).mul (Pi P) β) = (P + 1 + 1) ^ (2 * (k + 1)) → nrm β = (P + 1 + 1) ^ (2 * k) := fun β hb => by
      rw [nrm_mul, nrm_Pi, nat_pow2] at hb
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) hb
    have hβ : ∃ β, α = (Ring163.ring163 LibInt.intR).mul (Pi P) β := by
      cases inert_div P hpr hc α (cj α) hdiv with
      | inl hα => exact hα
      | inr hα =>
        obtain ⟨β, hβ⟩ := hα
        exact ⟨cj β, by rw [← cj_Pi P, ← cj_mul, ← hβ, cj_cj]⟩
    obtain ⟨β, hβ⟩ := hβ
    obtain ⟨u, hu, he⟩ := factor_inert hpr hc k β (cancel β (by rw [← hβ]; exact h))
    refine ⟨u, hu, ?_⟩
    rw [hβ, he]; show _ = (Ring163.ring163 LibInt.intR).mul u ((Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) (Pi P) k) (Pi P)); lib_ring

def nPi : Int × Int := (-Int.ofNat (P + 1 + 1), 0)

theorem prim_nPi (hc : QChar.chi 80 (LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) : Prim163 (nPi P) := by
  show QChar.chi 80 (Prim163.cr (nPi P)) = 1
  have e : Prim163.cr (nPi P) = (ZMod.ring (2 * 80 + 1 + 1)).neg (LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (Int.ofNat (P + 1 + 1))) := by
    unfold Prim163.cr; rw [show Prim163.rho (nPi P) = -Int.ofNat (P + 1 + 1) by show -Int.ofNat (P + 1 + 1) + 82 * 0 = _; lib_int, HasseDavenport.castZ_neg]
  rw [e, Prim163.chi_neg, hc]; rfl

theorem pw_neg (k : Nat) : pw (Ring163.ring163 LibInt.intR) (Pi P) k =
    (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) ((Ring163.ring163 LibInt.intR).neg (Ring163.ring163 LibInt.intR).one) k) (pw (Ring163.ring163 LibInt.intR) (nPi P) k) := by
  rw [← Frobenius.pw_mul]
  congr 1
  apply Prod.ext
  · show Int.ofNat (P + 1 + 1) = -1 * -Int.ofNat (P + 1 + 1) + -(-0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0); lib_int
  · show (0 : Int) = -1 * 0 + -0 * -Int.ofNat (P + 1 + 1) + -0 * 0; lib_int

theorem nrm_neg_one_pw : ∀ k, nrm (pw (Ring163.ring163 LibInt.intR) ((Ring163.ring163 LibInt.intR).neg (Ring163.ring163 LibInt.intR).one) k) = 1
  | 0 => rfl
  | k + 1 => by
    show nrm ((Ring163.ring163 LibInt.intR).mul _ _) = 1
    rw [nrm_mul, nrm_neg_one_pw k]; rfl

/-- **The primary elements of norm p^(2k) are (−p)^k.** -/
theorem prim_inert (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : QChar.chi 80 (LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) (k : Nat) (α : Int × Int)
    (hα : nrm α = (P + 1 + 1) ^ (2 * k)) (pα : Prim163 α) : α = pw (Ring163.ring163 LibInt.intR) (nPi P) k := by
  obtain ⟨u, hu, he⟩ := factor_inert P hpr hc k α hα
  rw [pw_neg] at he
  generalize hv : (Ring163.ring163 LibInt.intR).mul u (pw (Ring163.ring163 LibInt.intR) ((Ring163.ring163 LibInt.intR).neg (Ring163.ring163 LibInt.intR).one) k) = v
  have he' : α = (Ring163.ring163 LibInt.intR).mul v (pw (Ring163.ring163 LibInt.intR) (nPi P) k) := by
    rw [he, ← hv]; lib_ring
  have hv1 : nrm v = 1 := by rw [← hv, nrm_mul, hu, nrm_neg_one_pw]
  have v1 := unit_one v _ (nrm_one_eq v hv1) (prim163_pow _ (prim_nPi P hc) k) (by rw [← he']; exact pα)
  rw [he', v1]; lib_ring

theorem nrm_nPi : nrm (nPi P) = (P + 1 + 1) * (P + 1 + 1) := by
  apply Int.ofNat.inj; rw [nrm_cast]
  show -Int.ofNat (P + 1 + 1) * -Int.ofNat (P + 1 + 1) + -Int.ofNat (P + 1 + 1) * 0 + 41 * (0 * 0) = Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)
  lib_int

theorem nrm_nPi_pw (k : Nat) : nrm (pw (Ring163.ring163 LibInt.intR) (nPi P) k) = (P + 1 + 1) ^ (2 * k) := by
  rw [HeckePrime163.nrm_pw, nrm_nPi]
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((P + 1 + 1) * (P + 1 + 1)) ^ k * ((P + 1 + 1) * (P + 1 + 1)) = _
    rw [ih, nat_pow2]; lib_nat

/-- **c_W(p^(2k)) = W((−p)^k)** at an inert prime. -/
theorem cw163_even (W : Int × Int → Int × Int) (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : QChar.chi 80 (LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) (k : Nat) :
    cw163 W ((P + 1 + 1) ^ (2 * k)) = W (pw (Ring163.ring163 LibInt.intR) (nPi P) k) := by
  have hPD : PD163 ((P + 1 + 1) ^ (2 * k)) (pw (Ring163.ring163 LibInt.intR) (nPi P) k) :=
    ⟨by rw [← nrm_cast, nrm_nPi_pw], prim163_pow _ (prim_nPi P hc) k⟩
  unfold cw163
  rw [sumK_ext (Ring163.ring163 LibInt.intR) _ (fun z => (Ring163.ring163 LibInt.intR).mul (delta (Ring163.ring163 LibInt.intR) z (pw (Ring163.ring163 LibInt.intR) (nPi P) k)) (W z)) (fun z => by
    by_cases hz : PD163 ((P + 1 + 1) ^ (2 * k)) z
    · have e := prim_inert P hpr hc k z (Int.ofNat.inj (by rw [nrm_cast, hz.1])) hz.2
      rw [I163_pos _ _ hz]; unfold delta; rw [ite_pos' _ _ e]
    · rw [I163_neg _ _ hz]; unfold delta
      rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact hPD))])]
  have hb := abs_le163 _ _ hPD.1
  exact HeckeMult.pick_box (Ring163.ring163 LibInt.intR) W _ _ hb.1 hb.2

theorem pow_odd (hc : QChar.chi 80 (LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) : ∀ k, QChar.chi 80 (LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)))) = -1
  | 0 => by rw [show (P + 1 + 1) ^ (2 * 0 + 1) = P + 1 + 1 from Nat.one_mul _]; exact hc
  | k + 1 => by
    rw [show (P + 1 + 1) ^ (2 * (k + 1) + 1) = (P + 1 + 1) ^ (2 * k + 1) * ((P + 1 + 1) * (P + 1 + 1)) by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by lib_nat]; show (P + 1 + 1) ^ (2 * k + 1) * (P + 1 + 1) * (P + 1 + 1) = _; lib_nat]
    show QChar.chi 80 (LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) * (Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)))) = -1
    rw [HasseDavenport.castZ_mul, HasseDavenport.castZ_mul, QChar.chi_mul 80 Prim163.prime163, QChar.chi_mul 80 Prim163.prime163, pow_odd hc k, hc]; rfl

/-- **c_W(p^(2k+1)) = 0** at an inert prime. -/
theorem cw163_odd (W : Int × Int → Int × Int) (hc : QChar.chi 80 (LibRing.castZ (ZMod.ring (2 * 80 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) (k : Nat) : cw163 W ((P + 1 + 1) ^ (2 * k + 1)) = (Ring163.ring163 LibInt.intR).zero := by
  exact cw163_zero W _ (pow_odd P hc k)

end Inert163

#print axioms Inert163.sqgen2
#print axioms Inert163.cast_en
#print axioms Inert163.en_mod163
#print axioms Inert163.cw163_zero
#print axioms Inert163.en_Pi
#print axioms Inert163.nrm_Pi
#print axioms Inert163.cj_Pi
#print axioms Inert163.not_p
#print axioms Inert163.dvd_conv
#print axioms Inert163.split_sq
#print axioms Inert163.inert_div
#print axioms Inert163.nat_pow2
#print axioms Inert163.factor_inert
#print axioms Inert163.prim_nPi
#print axioms Inert163.pw_neg
#print axioms Inert163.nrm_neg_one_pw
#print axioms Inert163.prim_inert
#print axioms Inert163.nrm_nPi
#print axioms Inert163.nrm_nPi_pw
#print axioms Inert163.cw163_even
#print axioms Inert163.pow_odd
#print axioms Inert163.cw163_odd
