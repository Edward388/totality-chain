/-
  lang/Sq2Inert8 — T48/T50, cycle 635: **256a's Hecke character at inert primes** p ≡ 5, 7 (mod 8):
    en_mod8        N(a + b√−2) = a² + 2b² is never ≡ 5, 7 (mod 8)
    cw8_zero       c_W(n) = 0 for n ≡ 5, 7 (mod 8)
    inert_div      p | xy ⇒ p | x ∨ p | y        (gcd has norm 1, p or p²; norm p is impossible)
    factor_inert, prim_inert     the H8-elements of norm p^(2k) are (−p)^k
    cw8_even       c_W(p^(2k)) = W((−p)^k);   cw8_odd   c_W(p^(2k+1)) = 0
  (Port of EisInert3.) With CM2/Chi2 (a_p(y² = x³ + 4x² + 2x) = 0 at p ≡ 5, 7 mod 8) the inert primes match.
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.HeckePrime8

namespace Sq2Inert8

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius Sq2Euclid Sq2Prim8 Sq2Unique8 Sq2Prime8 HeckeMult8

variable (P : Nat)

theorem en_mod8 (z : Int × Int) (k : Int) (h : en z = 8 * k + 5 ∨ en z = 8 * k + 7) : False := by
  obtain ⟨a, b⟩ := z
  have hn : en (a, b) = a * a + 2 * (b * b) := rfl
  obtain ⟨u, hu⟩ := Sq2Prim8.mod4 a
  rcases GaussInt.int_even_odd b with ⟨v, hv⟩ | ⟨v, hv⟩
  · rcases hu with hu | hu | hu | hu
    · rcases h with h | h
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 0 + v * v + v * 0) + -k + -(0)) 4 2 (by calc (8 : Int) * ((2 * u * u + u * 0 + v * v + v * 0) + -k + -(0)) = (a * a + 2 * (b * b)) + -(8 * k + 5) + 5 := by rw [hu, hv]; lib_int
          _ = 5 := by rw [← hn, h]; lib_int) rfl
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 0 + v * v + v * 0) + -k + -(0)) 6 0 (by calc (8 : Int) * ((2 * u * u + u * 0 + v * v + v * 0) + -k + -(0)) = (a * a + 2 * (b * b)) + -(8 * k + 7) + 7 := by rw [hu, hv]; lib_int
          _ = 7 := by rw [← hn, h]; lib_int) rfl
    · rcases h with h | h
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 1 + v * v + v * 0) + -k + -(0)) 3 3 (by calc (8 : Int) * ((2 * u * u + u * 1 + v * v + v * 0) + -k + -(0)) = (a * a + 2 * (b * b)) + -(8 * k + 5) + 4 := by rw [hu, hv]; lib_int
          _ = 4 := by rw [← hn, h]; lib_int) rfl
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 1 + v * v + v * 0) + -k + -(0)) 5 1 (by calc (8 : Int) * ((2 * u * u + u * 1 + v * v + v * 0) + -k + -(0)) = (a * a + 2 * (b * b)) + -(8 * k + 7) + 6 := by rw [hu, hv]; lib_int
          _ = 6 := by rw [← hn, h]; lib_int) rfl
    · rcases h with h | h
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 2 + v * v + v * 0) + -k + -(0)) 0 6 (by calc (8 : Int) * ((2 * u * u + u * 2 + v * v + v * 0) + -k + -(0)) = (a * a + 2 * (b * b)) + -(8 * k + 5) + 1 := by rw [hu, hv]; lib_int
          _ = 1 := by rw [← hn, h]; lib_int) rfl
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 2 + v * v + v * 0) + -k + -(0)) 2 4 (by calc (8 : Int) * ((2 * u * u + u * 2 + v * v + v * 0) + -k + -(0)) = (a * a + 2 * (b * b)) + -(8 * k + 7) + 3 := by rw [hu, hv]; lib_int
          _ = 3 := by rw [← hn, h]; lib_int) rfl
    · rcases h with h | h
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 3 + v * v + v * 0) + -k + -(-1)) 3 3 (by calc (8 : Int) * ((2 * u * u + u * 3 + v * v + v * 0) + -k + -(-1)) = (a * a + 2 * (b * b)) + -(8 * k + 5) + 4 := by rw [hu, hv]; lib_int
          _ = 4 := by rw [← hn, h]; lib_int) rfl
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 3 + v * v + v * 0) + -k + -(-1)) 5 1 (by calc (8 : Int) * ((2 * u * u + u * 3 + v * v + v * 0) + -k + -(-1)) = (a * a + 2 * (b * b)) + -(8 * k + 7) + 6 := by rw [hu, hv]; lib_int
          _ = 6 := by rw [← hn, h]; lib_int) rfl
  · rcases hu with hu | hu | hu | hu
    · rcases h with h | h
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 0 + v * v + v * 1) + -k + -(0)) 2 4 (by calc (8 : Int) * ((2 * u * u + u * 0 + v * v + v * 1) + -k + -(0)) = (a * a + 2 * (b * b)) + -(8 * k + 5) + 3 := by rw [hu, hv]; lib_int
          _ = 3 := by rw [← hn, h]; lib_int) rfl
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 0 + v * v + v * 1) + -k + -(0)) 4 2 (by calc (8 : Int) * ((2 * u * u + u * 0 + v * v + v * 1) + -k + -(0)) = (a * a + 2 * (b * b)) + -(8 * k + 7) + 5 := by rw [hu, hv]; lib_int
          _ = 5 := by rw [← hn, h]; lib_int) rfl
    · rcases h with h | h
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 1 + v * v + v * 1) + -k + -(0)) 1 5 (by calc (8 : Int) * ((2 * u * u + u * 1 + v * v + v * 1) + -k + -(0)) = (a * a + 2 * (b * b)) + -(8 * k + 5) + 2 := by rw [hu, hv]; lib_int
          _ = 2 := by rw [← hn, h]; lib_int) rfl
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 1 + v * v + v * 1) + -k + -(0)) 3 3 (by calc (8 : Int) * ((2 * u * u + u * 1 + v * v + v * 1) + -k + -(0)) = (a * a + 2 * (b * b)) + -(8 * k + 7) + 4 := by rw [hu, hv]; lib_int
          _ = 4 := by rw [← hn, h]; lib_int) rfl
    · rcases h with h | h
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 2 + v * v + v * 1) + -k + -(-1)) 6 0 (by calc (8 : Int) * ((2 * u * u + u * 2 + v * v + v * 1) + -k + -(-1)) = (a * a + 2 * (b * b)) + -(8 * k + 5) + 7 := by rw [hu, hv]; lib_int
          _ = 7 := by rw [← hn, h]; lib_int) rfl
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 2 + v * v + v * 1) + -k + -(0)) 0 6 (by calc (8 : Int) * ((2 * u * u + u * 2 + v * v + v * 1) + -k + -(0)) = (a * a + 2 * (b * b)) + -(8 * k + 7) + 1 := by rw [hu, hv]; lib_int
          _ = 1 := by rw [← hn, h]; lib_int) rfl
    · rcases h with h | h
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 3 + v * v + v * 1) + -k + -(-1)) 1 5 (by calc (8 : Int) * ((2 * u * u + u * 3 + v * v + v * 1) + -k + -(-1)) = (a * a + 2 * (b * b)) + -(8 * k + 5) + 2 := by rw [hu, hv]; lib_int
          _ = 2 := by rw [← hn, h]; lib_int) rfl
      · exact Sq2Prim8.noM 7 ((2 * u * u + u * 3 + v * v + v * 1) + -k + -(-1)) 3 3 (by calc (8 : Int) * ((2 * u * u + u * 3 + v * v + v * 1) + -k + -(-1)) = (a * a + 2 * (b * b)) + -(8 * k + 7) + 4 := by rw [hu, hv]; lib_int
          _ = 4 := by rw [← hn, h]; lib_int) rfl

/-- **c_W(n) = 0 for n ≡ 5, 7 (mod 8).** -/
theorem cw8_zero (W : Int × Int → Int × Int) (n : Nat) (k : Int) (hn : Int.ofNat n = 8 * k + 5 ∨ Int.ofNat n = 8 * k + 7) : cw8 W n = (Quad.quad LibInt.intR (-2)).zero := by
  unfold cw8
  rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ (fun _ => (Quad.quad LibInt.intR (-2)).zero) (fun z => by
    rw [I8_neg _ _ (fun h => en_mod8 z k (by rw [h.1]; exact hn))]; lib_ring)]
  exact zsum8 _

def Pi : Int × Int := (Int.ofNat (P + 1 + 1), 0)

theorem en_Pi : en (Pi P) = Int.ofNat ((P + 1 + 1) * (P + 1 + 1)) := by
  show Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) + -(Int.ofNat (P + 1 + 1) * 0) + 0 * 0 = Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)
  lib_int

theorem nrm_Pi : nrm (Pi P) = (P + 1 + 1) * (P + 1 + 1) := Int.ofNat.inj (by rw [nrm_cast, en_Pi])

theorem cj_Pi : cj (Pi P) = Pi P := Prod.ext (by show Int.ofNat (P + 1 + 1) + -0 = Int.ofNat (P + 1 + 1); lib_int) (by show -(0 : Int) = 0; rfl)

theorem not_p (hc : ∃ K, Int.ofNat (P + 1 + 1) = 8 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 8 * K + 7) (z : Int × Int) (h : nrm z = P + 1 + 1) : False := by
  obtain ⟨K, hK⟩ := hc
  exact en_mod8 z K (by rw [← nrm_cast, h]; exact hK)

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
theorem inert_div (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 8 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 8 * K + 7) (x y : Int × Int)
    (h : Dvd' (Pi P) ((Quad.quad LibInt.intR (-2)).mul x y)) : Dvd' (Pi P) x ∨ Dvd' (Pi P) y := by
  match egcd_exists _ (Pi P) x (Nat.le_refl _) with
  | ⟨d, X, Y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
    have hdc : nrm d * nrm c1 = (P + 1 + 1) * (P + 1 + 1) := by rw [← nrm_mul, ← hc1, nrm_Pi]
    rcases split_sq P hpr _ _ hdc with h1 | h1 | h1
    · refine Or.inr (eeuclid (Pi P) x y ((Quad.quad LibInt.intR (-2)).mul (cj d) X) ((Quad.quad LibInt.intR (-2)).mul (cj d) Y) ?_ h)
      rw [show (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (cj d) X) (Pi P)) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (cj d) Y) x)
          = (Quad.quad LibInt.intR (-2)).mul (cj d) ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul X (Pi P)) ((Quad.quad LibInt.intR (-2)).mul Y x)) by lib_ring,
        ← hd, (Quad.quad LibInt.intR (-2)).mul_comm, unit_inv d h1]
    · refine Or.inl ⟨(Quad.quad LibInt.intR (-2)).mul (cj c1) c2, ?_⟩
      have hd' : d = (Quad.quad LibInt.intR (-2)).mul (Pi P) (cj c1) := by
        rw [hc1]
        calc d = (Quad.quad LibInt.intR (-2)).mul d (Quad.quad LibInt.intR (-2)).one := by lib_ring
          _ = _ := by rw [← unit_inv c1 h1]; lib_ring
      rw [hc2, hd']; lib_ring
    · exact (not_p P hc d h1).elim

theorem nat_pow2 (k : Nat) : (P + 1 + 1) ^ (2 * (k + 1)) = (P + 1 + 1) * (P + 1 + 1) * (P + 1 + 1) ^ (2 * k) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by lib_nat]
  show (P + 1 + 1) ^ (2 * k) * (P + 1 + 1) * (P + 1 + 1) = _
  lib_nat

/-- **Factorisation above an inert prime.** -/
theorem factor_inert (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 8 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 8 * K + 7) : ∀ k (α : Int × Int),
    nrm α = (P + 1 + 1) ^ (2 * k) → ∃ u, nrm u = 1 ∧ α = (Quad.quad LibInt.intR (-2)).mul u (pw (Quad.quad LibInt.intR (-2)) (Pi P) k)
  | 0, α, h => ⟨α, h, by show α = (Quad.quad LibInt.intR (-2)).mul α (Quad.quad LibInt.intR (-2)).one; lib_ring⟩
  | k + 1, α, h => by
    have hdiv : Dvd' (Pi P) ((Quad.quad LibInt.intR (-2)).mul α (cj α)) := by
      refine ⟨(Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)), 0), ?_⟩
      rw [mul_cj, ← nrm_cast, h, nat_pow2]
      apply Prod.ext
      · show Int.ofNat ((P + 1 + 1) * (P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) = Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) + -(0 * 0)
        show Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ (2 * k)) = _
        show _ = Int.ofNat (P + 1 + 1) * (Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ (2 * k))) + -(0 * 0)
        lib_int
      · show (0 : Int) = Int.ofNat (P + 1 + 1) * 0 + 0 * Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) + -(0 * 0); lib_int
    have cancel : ∀ β : Int × Int, nrm ((Quad.quad LibInt.intR (-2)).mul (Pi P) β) = (P + 1 + 1) ^ (2 * (k + 1)) → nrm β = (P + 1 + 1) ^ (2 * k) := fun β hb => by
      rw [nrm_mul, nrm_Pi, nat_pow2] at hb
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) hb
    have hβ : ∃ β, α = (Quad.quad LibInt.intR (-2)).mul (Pi P) β := by
      cases inert_div P hpr hc α (cj α) hdiv with
      | inl hα => exact hα
      | inr hα =>
        obtain ⟨β, hβ⟩ := hα
        exact ⟨cj β, by rw [← cj_Pi P, ← cj_mul, ← hβ, cj_cj]⟩
    obtain ⟨β, hβ⟩ := hβ
    obtain ⟨u, hu, he⟩ := factor_inert hpr hc k β (cancel β (by rw [← hβ]; exact h))
    refine ⟨u, hu, ?_⟩
    rw [hβ, he]; show _ = (Quad.quad LibInt.intR (-2)).mul u ((Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) (Pi P) k) (Pi P)); lib_ring

def nPi : Int × Int := (-Int.ofNat (P + 1 + 1), 0)

theorem prim_nPi (hc : ∃ K, Int.ofNat (P + 1 + 1) = 8 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 8 * K + 7) : Prim8 (nPi P) := by
  obtain ⟨K, hK | hK⟩ := hc
  · exact Or.inr (Or.inl ⟨-K + -1, 0, by show -Int.ofNat (P + 1 + 1) = _; rw [hK]; lib_int, rfl⟩)
  · exact Or.inl ⟨-K + -1, 0, by show -Int.ofNat (P + 1 + 1) = _; rw [hK]; lib_int, rfl⟩

theorem pw_neg (k : Nat) : pw (Quad.quad LibInt.intR (-2)) (Pi P) k =
    (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) ((Quad.quad LibInt.intR (-2)).neg (Quad.quad LibInt.intR (-2)).one) k) (pw (Quad.quad LibInt.intR (-2)) (nPi P) k) := by
  rw [← Frobenius.pw_mul]
  congr 1
  apply Prod.ext
  · show Int.ofNat (P + 1 + 1) = -1 * -Int.ofNat (P + 1 + 1) + -2 * (-0 * 0); lib_int
  · show (0 : Int) = -1 * 0 + -0 * -Int.ofNat (P + 1 + 1); lib_int

theorem nrm_neg_one_pw : ∀ k, nrm (pw (Quad.quad LibInt.intR (-2)) ((Quad.quad LibInt.intR (-2)).neg (Quad.quad LibInt.intR (-2)).one) k) = 1
  | 0 => rfl
  | k + 1 => by
    show nrm ((Quad.quad LibInt.intR (-2)).mul _ _) = 1
    rw [nrm_mul, nrm_neg_one_pw k]; rfl

/-- **The primary elements of norm p^(2k) are (−p)^k.** -/
theorem prim_inert (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 8 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 8 * K + 7) (k : Nat) (α : Int × Int)
    (hα : nrm α = (P + 1 + 1) ^ (2 * k)) (pα : Prim8 α) : α = pw (Quad.quad LibInt.intR (-2)) (nPi P) k := by
  obtain ⟨u, hu, he⟩ := factor_inert P hpr hc k α hα
  rw [pw_neg] at he
  generalize hv : (Quad.quad LibInt.intR (-2)).mul u (pw (Quad.quad LibInt.intR (-2)) ((Quad.quad LibInt.intR (-2)).neg (Quad.quad LibInt.intR (-2)).one) k) = v
  have he' : α = (Quad.quad LibInt.intR (-2)).mul v (pw (Quad.quad LibInt.intR (-2)) (nPi P) k) := by
    rw [he, ← hv]; lib_ring
  have hv1 : nrm v = 1 := by rw [← hv, nrm_mul, hu, nrm_neg_one_pw]
  have v1 := unit_one8 v _ (nrm_one_eq v hv1) (prim8_pow _ (prim_nPi P hc) k) (by rw [← he']; exact pα)
  rw [he', v1]; lib_ring

theorem nrm_nPi : nrm (nPi P) = (P + 1 + 1) * (P + 1 + 1) := by
  apply Int.ofNat.inj; rw [nrm_cast]
  show -Int.ofNat (P + 1 + 1) * -Int.ofNat (P + 1 + 1) + -(-Int.ofNat (P + 1 + 1) * 0) + 0 * 0 = Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)
  lib_int

theorem nrm_nPi_pw (k : Nat) : nrm (pw (Quad.quad LibInt.intR (-2)) (nPi P) k) = (P + 1 + 1) ^ (2 * k) := by
  rw [HeckePrime8.nrm_pw, nrm_nPi]
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((P + 1 + 1) * (P + 1 + 1)) ^ k * ((P + 1 + 1) * (P + 1 + 1)) = _
    rw [ih, nat_pow2]; lib_nat

/-- **c_W(p^(2k)) = W((−p)^k)** at an inert prime. -/
theorem cw8_even (W : Int × Int → Int × Int) (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 8 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 8 * K + 7) (k : Nat) :
    cw8 W ((P + 1 + 1) ^ (2 * k)) = W (pw (Quad.quad LibInt.intR (-2)) (nPi P) k) := by
  have hPD : PD8 ((P + 1 + 1) ^ (2 * k)) (pw (Quad.quad LibInt.intR (-2)) (nPi P) k) :=
    ⟨by rw [← nrm_cast, nrm_nPi_pw], prim8_pow _ (prim_nPi P hc) k⟩
  unfold cw8
  rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ (fun z => (Quad.quad LibInt.intR (-2)).mul (delta (Quad.quad LibInt.intR (-2)) z (pw (Quad.quad LibInt.intR (-2)) (nPi P) k)) (W z)) (fun z => by
    by_cases hz : PD8 ((P + 1 + 1) ^ (2 * k)) z
    · have e := prim_inert P hpr hc k z (Int.ofNat.inj (by rw [nrm_cast, hz.1])) hz.2
      rw [I8_pos _ _ hz]; unfold delta; rw [ite_pos' _ _ e]
    · rw [I8_neg _ _ hz]; unfold delta
      rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact hPD))])]
  have hb := abs_le8 _ _ hPD.1
  exact HeckeMult.pick_box (Quad.quad LibInt.intR (-2)) W _ _ hb.1 hb.2

theorem sq8 (Y L : Int) (hL : Y = 8 * L + 5 ∨ Y = 8 * L + 7) : ∃ M : Int, Y * Y = 8 * M + 1 := by
  rcases hL with hL | hL
  · exact ⟨8 * L * L + 10 * L + 3, by rw [hL]; lib_int⟩
  · exact ⟨8 * L * L + 14 * L + 6, by rw [hL]; lib_int⟩

theorem step8 (X Y K L : Int) (hK : X = 8 * K + 5 ∨ X = 8 * K + 7) (hL : Y = 8 * L + 5 ∨ Y = 8 * L + 7) :
    ∃ W : Int, X * Y * Y = 8 * W + 5 ∨ X * Y * Y = 8 * W + 7 := by
  obtain ⟨M, hM⟩ := sq8 Y L hL
  have e : X * Y * Y = X * (Y * Y) := by lib_int
  rw [e, hM]
  rcases hK with hK | hK
  · exact ⟨8 * K * M + K + 5 * M, Or.inl (by rw [hK]; lib_int)⟩
  · exact ⟨8 * K * M + K + 7 * M, Or.inr (by rw [hK]; lib_int)⟩

theorem pow_odd (hc : ∃ K, Int.ofNat (P + 1 + 1) = 8 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 8 * K + 7) (k : Nat) : ∃ K : Int, Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 8 * K + 5 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 8 * K + 7 := by
  obtain ⟨L, hL⟩ := hc
  induction k with
  | zero => exact ⟨L, by rw [show (P + 1 + 1) ^ (2 * 0 + 1) = P + 1 + 1 from Nat.one_mul _]; exact hL⟩
  | succ k ih =>
    obtain ⟨K, hK⟩ := ih
    have e : Int.ofNat ((P + 1 + 1) ^ (2 * (k + 1) + 1)) = Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) * Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by lib_nat]; rfl
    rw [e]
    exact step8 _ _ K L hK hL

/-- **c_W(p^(2k+1)) = 0** at an inert prime. -/
theorem cw8_odd (W : Int × Int → Int × Int) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 8 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 8 * K + 7) (k : Nat) : cw8 W ((P + 1 + 1) ^ (2 * k + 1)) = (Quad.quad LibInt.intR (-2)).zero := by
  obtain ⟨K, hK⟩ := pow_odd P hc k
  exact cw8_zero W _ K hK

end Sq2Inert8

#print axioms Sq2Inert8.en_mod8
#print axioms Sq2Inert8.cw8_zero
#print axioms Sq2Inert8.en_Pi
#print axioms Sq2Inert8.nrm_Pi
#print axioms Sq2Inert8.cj_Pi
#print axioms Sq2Inert8.not_p
#print axioms Sq2Inert8.dvd_conv
#print axioms Sq2Inert8.split_sq
#print axioms Sq2Inert8.inert_div
#print axioms Sq2Inert8.nat_pow2
#print axioms Sq2Inert8.factor_inert
#print axioms Sq2Inert8.prim_nPi
#print axioms Sq2Inert8.pw_neg
#print axioms Sq2Inert8.nrm_neg_one_pw
#print axioms Sq2Inert8.prim_inert
#print axioms Sq2Inert8.nrm_nPi
#print axioms Sq2Inert8.nrm_nPi_pw
#print axioms Sq2Inert8.cw8_even
#print axioms Sq2Inert8.sq8
#print axioms Sq2Inert8.step8
#print axioms Sq2Inert8.pow_odd
#print axioms Sq2Inert8.cw8_odd
