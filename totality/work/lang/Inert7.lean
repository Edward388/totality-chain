/-
  lang/Inert7 — T48/T50, cycle 645: **49a's Hecke character at inert primes** p ≡ 3, 5, 6 (mod 7):
    en_mod7        N(a + bθ) ≡ (a + 4b)² (mod 7) (8N = (a + 4b)² + 7a²) is never ≡ 3, 5, 6
    cw7_zero       c_W(n) = 0 for n ≡ 3, 5, 6 (mod 7)
    inert_div, factor_inert, prim_inert   p stays prime; the H7-elements of norm p^(2k) are (−p)^k
    cw7_even, cw7_odd                     c_W(p^(2k)) = W((−p)^k), c_W(p^(2k+1)) = 0
  (Port of Sq2Inert8.)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.HeckePrime7

namespace Inert7

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius Euc7 Prim7 Uniq7 Prime7 HeckeMult7

variable (P : Nat)

theorem en_mod7 (z : Int × Int) (k : Int) (h : en z = 7 * k + 3 ∨ en z = 7 * k + 5 ∨ en z = 7 * k + 6) : False := by
  obtain ⟨a, b⟩ := z
  have hn : en (a, b) = a * a + a * b + 2 * (b * b) := rfl
  obtain ⟨q, r, hq, hr⟩ := GaussEuclid.rnd (a + 4 * b) 6
  have hq' : a + 4 * b = 7 * q + r := by rw [hq]; show q * 7 + r = 7 * q + r; lib_int
  have key : en (a, b) = r * r + 7 * (7 * q * q + 2 * q * r + a * a + -en (a, b)) := by
    have e8 : 8 * en (a, b) = (a + 4 * b) * (a + 4 * b) + 7 * (a * a) := by rw [hn]; lib_int
    rw [hq'] at e8
    calc en (a, b) = 8 * en (a, b) + -(7 * en (a, b)) := by lib_int
      _ = (7 * q + r) * (7 * q + r) + 7 * (a * a) + -(7 * en (a, b)) := by rw [e8]
      _ = _ := by lib_int
  generalize en (a, b) = N at key h
  generalize 7 * q * q + 2 * q * r + a * a + -N = X at key
  have cases_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = -1 ∨ r = -2 ∨ r = -3 := by
    cases r with
    | ofNat t =>
      match t, hr with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr (Or.inl rfl)
      | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
      | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | t + 4, hr' =>
        exfalso
        have : 2 * (t + 4) ≤ 7 := hr'
        rw [show 2 * (t + 4) = 2 * t + 1 + 7 by lib_nat] at this
        exact Nat.not_succ_le_self 7 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 8) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))
    | negSucc t =>
      match t, hr with
      | 0, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | 1, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | 2, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      | t + 3, hr' =>
        exfalso
        have : 2 * (t + 4) ≤ 7 := hr'
        rw [show 2 * (t + 4) = 2 * t + 1 + 7 by lib_nat] at this
        exact Nat.not_succ_le_self 7 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 8) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))
  rcases cases_r with e | e | e | e | e | e | e <;> rw [e] at key <;> rcases h with h | h | h
  · exact Sq2Prim8.noM 6 (k + -X + -(-1)) 3 2 (by calc (7 : Int) * (k + -X + -(-1)) = (7 * k + 3) + -(0 * 0 + 7 * X) + 4 + -(-3) + (0 * 0 + -3) := by lib_int
        _ = N + -N + 4 := by rw [← h, ← key]; lib_int
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(-1)) 1 4 (by calc (7 : Int) * (k + -X + -(-1)) = (7 * k + 5) + -(0 * 0 + 7 * X) + 2 + -(-5) + (0 * 0 + -5) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(-1)) 0 5 (by calc (7 : Int) * (k + -X + -(-1)) = (7 * k + 6) + -(0 * 0 + 7 * X) + 1 + -(-6) + (0 * 0 + -6) := by lib_int
        _ = N + -N + 1 := by rw [← h, ← key]; lib_int
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(-1)) 4 1 (by calc (7 : Int) * (k + -X + -(-1)) = (7 * k + 3) + -(1 * 1 + 7 * X) + 5 + -(-2) + (1 * 1 + -3) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(-1)) 2 3 (by calc (7 : Int) * (k + -X + -(-1)) = (7 * k + 5) + -(1 * 1 + 7 * X) + 3 + -(-4) + (1 * 1 + -5) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(-1)) 1 4 (by calc (7 : Int) * (k + -X + -(-1)) = (7 * k + 6) + -(1 * 1 + 7 * X) + 2 + -(-5) + (1 * 1 + -6) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(0)) 0 5 (by calc (7 : Int) * (k + -X + -(0)) = (7 * k + 3) + -(2 * 2 + 7 * X) + 1 + -(1) + (2 * 2 + -3) := by lib_int
        _ = N + -N + 1 := by rw [← h, ← key]; lib_int
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(-1)) 5 0 (by calc (7 : Int) * (k + -X + -(-1)) = (7 * k + 5) + -(2 * 2 + 7 * X) + 6 + -(-1) + (2 * 2 + -5) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(-1)) 4 1 (by calc (7 : Int) * (k + -X + -(-1)) = (7 * k + 6) + -(2 * 2 + 7 * X) + 5 + -(-2) + (2 * 2 + -6) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(0)) 5 0 (by calc (7 : Int) * (k + -X + -(0)) = (7 * k + 3) + -(3 * 3 + 7 * X) + 6 + -(6) + (3 * 3 + -3) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(0)) 3 2 (by calc (7 : Int) * (k + -X + -(0)) = (7 * k + 5) + -(3 * 3 + 7 * X) + 4 + -(4) + (3 * 3 + -5) := by lib_int
        _ = N + -N + 4 := by rw [← h, ← key]; lib_int
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(0)) 2 3 (by calc (7 : Int) * (k + -X + -(0)) = (7 * k + 6) + -(3 * 3 + 7 * X) + 3 + -(3) + (3 * 3 + -6) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(-1)) 4 1 (by calc (7 : Int) * (k + -X + -(-1)) = (7 * k + 3) + -(-1 * -1 + 7 * X) + 5 + -(-2) + (-1 * -1 + -3) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(-1)) 2 3 (by calc (7 : Int) * (k + -X + -(-1)) = (7 * k + 5) + -(-1 * -1 + 7 * X) + 3 + -(-4) + (-1 * -1 + -5) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(-1)) 1 4 (by calc (7 : Int) * (k + -X + -(-1)) = (7 * k + 6) + -(-1 * -1 + 7 * X) + 2 + -(-5) + (-1 * -1 + -6) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(0)) 0 5 (by calc (7 : Int) * (k + -X + -(0)) = (7 * k + 3) + -(-2 * -2 + 7 * X) + 1 + -(1) + (-2 * -2 + -3) := by lib_int
        _ = N + -N + 1 := by rw [← h, ← key]; lib_int
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(-1)) 5 0 (by calc (7 : Int) * (k + -X + -(-1)) = (7 * k + 5) + -(-2 * -2 + 7 * X) + 6 + -(-1) + (-2 * -2 + -5) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(-1)) 4 1 (by calc (7 : Int) * (k + -X + -(-1)) = (7 * k + 6) + -(-2 * -2 + 7 * X) + 5 + -(-2) + (-2 * -2 + -6) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(0)) 5 0 (by calc (7 : Int) * (k + -X + -(0)) = (7 * k + 3) + -(-3 * -3 + 7 * X) + 6 + -(6) + (-3 * -3 + -3) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(0)) 3 2 (by calc (7 : Int) * (k + -X + -(0)) = (7 * k + 5) + -(-3 * -3 + 7 * X) + 4 + -(4) + (-3 * -3 + -5) := by lib_int
        _ = N + -N + 4 := by rw [← h, ← key]; lib_int
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (k + -X + -(0)) 2 3 (by calc (7 : Int) * (k + -X + -(0)) = (7 * k + 6) + -(-3 * -3 + 7 * X) + 3 + -(3) + (-3 * -3 + -6) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl

/-- **c_W(n) = 0 for n ≡ 3, 5, 6 (mod 7).** -/
theorem cw7_zero (W : Int × Int → Int × Int) (n : Nat) (k : Int) (hn : Int.ofNat n = 7 * k + 3 ∨ Int.ofNat n = 7 * k + 5 ∨ Int.ofNat n = 7 * k + 6) : cw7 W n = (Ring7.ring7 LibInt.intR).zero := by
  unfold cw7
  rw [sumK_ext (Ring7.ring7 LibInt.intR) _ (fun _ => (Ring7.ring7 LibInt.intR).zero) (fun z => by
    rw [I7_neg _ _ (fun h => en_mod7 z k (by rw [h.1]; exact hn))]; lib_ring)]
  exact zsum7 _

def Pi : Int × Int := (Int.ofNat (P + 1 + 1), 0)

theorem en_Pi : en (Pi P) = Int.ofNat ((P + 1 + 1) * (P + 1 + 1)) := by
  show Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) + Int.ofNat (P + 1 + 1) * 0 + 2 * (0 * 0) = Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)
  lib_int

theorem nrm_Pi : nrm (Pi P) = (P + 1 + 1) * (P + 1 + 1) := Int.ofNat.inj (by rw [nrm_cast, en_Pi])

theorem cj_Pi : cj (Pi P) = Pi P := Prod.ext (by show Int.ofNat (P + 1 + 1) + 0 = Int.ofNat (P + 1 + 1); lib_int) (by show -(0 : Int) = 0; rfl)

theorem not_p (hc : ∃ K, Int.ofNat (P + 1 + 1) = 7 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 6) (z : Int × Int) (h : nrm z = P + 1 + 1) : False := by
  obtain ⟨K, hK⟩ := hc
  exact en_mod7 z K (by rw [← nrm_cast, h]; exact hK)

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
theorem inert_div (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 7 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 6) (x y : Int × Int)
    (h : Dvd' (Pi P) ((Ring7.ring7 LibInt.intR).mul x y)) : Dvd' (Pi P) x ∨ Dvd' (Pi P) y := by
  match egcd_exists _ (Pi P) x (Nat.le_refl _) with
  | ⟨d, X, Y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
    have hdc : nrm d * nrm c1 = (P + 1 + 1) * (P + 1 + 1) := by rw [← nrm_mul, ← hc1, nrm_Pi]
    rcases split_sq P hpr _ _ hdc with h1 | h1 | h1
    · refine Or.inr (eeuclid (Pi P) x y ((Ring7.ring7 LibInt.intR).mul (cj d) X) ((Ring7.ring7 LibInt.intR).mul (cj d) Y) ?_ h)
      rw [show (Ring7.ring7 LibInt.intR).add ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (cj d) X) (Pi P)) ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (cj d) Y) x)
          = (Ring7.ring7 LibInt.intR).mul (cj d) ((Ring7.ring7 LibInt.intR).add ((Ring7.ring7 LibInt.intR).mul X (Pi P)) ((Ring7.ring7 LibInt.intR).mul Y x)) by lib_ring,
        ← hd, (Ring7.ring7 LibInt.intR).mul_comm, unit_inv d h1]
    · refine Or.inl ⟨(Ring7.ring7 LibInt.intR).mul (cj c1) c2, ?_⟩
      have hd' : d = (Ring7.ring7 LibInt.intR).mul (Pi P) (cj c1) := by
        rw [hc1]
        calc d = (Ring7.ring7 LibInt.intR).mul d (Ring7.ring7 LibInt.intR).one := by lib_ring
          _ = _ := by rw [← unit_inv c1 h1]; lib_ring
      rw [hc2, hd']; lib_ring
    · exact (not_p P hc d h1).elim

theorem nat_pow2 (k : Nat) : (P + 1 + 1) ^ (2 * (k + 1)) = (P + 1 + 1) * (P + 1 + 1) * (P + 1 + 1) ^ (2 * k) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by lib_nat]
  show (P + 1 + 1) ^ (2 * k) * (P + 1 + 1) * (P + 1 + 1) = _
  lib_nat

/-- **Factorisation above an inert prime.** -/
theorem factor_inert (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 7 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 6) : ∀ k (α : Int × Int),
    nrm α = (P + 1 + 1) ^ (2 * k) → ∃ u, nrm u = 1 ∧ α = (Ring7.ring7 LibInt.intR).mul u (pw (Ring7.ring7 LibInt.intR) (Pi P) k)
  | 0, α, h => ⟨α, h, by show α = (Ring7.ring7 LibInt.intR).mul α (Ring7.ring7 LibInt.intR).one; lib_ring⟩
  | k + 1, α, h => by
    have hdiv : Dvd' (Pi P) ((Ring7.ring7 LibInt.intR).mul α (cj α)) := by
      refine ⟨(Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)), 0), ?_⟩
      rw [mul_cj, ← nrm_cast, h, nat_pow2]
      apply Prod.ext
      · show Int.ofNat ((P + 1 + 1) * (P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) = Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) + -(0 * 0)
        show Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ (2 * k)) = _
        show _ = Int.ofNat (P + 1 + 1) * (Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ (2 * k))) + -(0 * 0)
        lib_int
      · show (0 : Int) = Int.ofNat (P + 1 + 1) * 0 + 0 * Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) + -(0 * 0); lib_int
    have cancel : ∀ β : Int × Int, nrm ((Ring7.ring7 LibInt.intR).mul (Pi P) β) = (P + 1 + 1) ^ (2 * (k + 1)) → nrm β = (P + 1 + 1) ^ (2 * k) := fun β hb => by
      rw [nrm_mul, nrm_Pi, nat_pow2] at hb
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) hb
    have hβ : ∃ β, α = (Ring7.ring7 LibInt.intR).mul (Pi P) β := by
      cases inert_div P hpr hc α (cj α) hdiv with
      | inl hα => exact hα
      | inr hα =>
        obtain ⟨β, hβ⟩ := hα
        exact ⟨cj β, by rw [← cj_Pi P, ← cj_mul, ← hβ, cj_cj]⟩
    obtain ⟨β, hβ⟩ := hβ
    obtain ⟨u, hu, he⟩ := factor_inert hpr hc k β (cancel β (by rw [← hβ]; exact h))
    refine ⟨u, hu, ?_⟩
    rw [hβ, he]; show _ = (Ring7.ring7 LibInt.intR).mul u ((Ring7.ring7 LibInt.intR).mul (pw (Ring7.ring7 LibInt.intR) (Pi P) k) (Pi P)); lib_ring

def nPi : Int × Int := (-Int.ofNat (P + 1 + 1), 0)

theorem prim_nPi (hc : ∃ K, Int.ofNat (P + 1 + 1) = 7 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 6) : Prim7 (nPi P) := by
  obtain ⟨K, hK | hK | hK⟩ := hc
  · exact ⟨-K + -1, Or.inr (Or.inr (by show -Int.ofNat (P + 1 + 1) + 4 * 0 = _; rw [hK]; lib_int))⟩
  · exact ⟨-K + -1, Or.inr (Or.inl (by show -Int.ofNat (P + 1 + 1) + 4 * 0 = _; rw [hK]; lib_int))⟩
  · exact ⟨-K + -1, Or.inl (by show -Int.ofNat (P + 1 + 1) + 4 * 0 = _; rw [hK]; lib_int)⟩

theorem pw_neg (k : Nat) : pw (Ring7.ring7 LibInt.intR) (Pi P) k =
    (Ring7.ring7 LibInt.intR).mul (pw (Ring7.ring7 LibInt.intR) ((Ring7.ring7 LibInt.intR).neg (Ring7.ring7 LibInt.intR).one) k) (pw (Ring7.ring7 LibInt.intR) (nPi P) k) := by
  rw [← Frobenius.pw_mul]
  congr 1
  apply Prod.ext
  · show Int.ofNat (P + 1 + 1) = -1 * -Int.ofNat (P + 1 + 1) + -(-0 * 0 + -0 * 0); lib_int
  · show (0 : Int) = -1 * 0 + -0 * -Int.ofNat (P + 1 + 1) + -0 * 0; lib_int

theorem nrm_neg_one_pw : ∀ k, nrm (pw (Ring7.ring7 LibInt.intR) ((Ring7.ring7 LibInt.intR).neg (Ring7.ring7 LibInt.intR).one) k) = 1
  | 0 => rfl
  | k + 1 => by
    show nrm ((Ring7.ring7 LibInt.intR).mul _ _) = 1
    rw [nrm_mul, nrm_neg_one_pw k]; rfl

/-- **The primary elements of norm p^(2k) are (−p)^k.** -/
theorem prim_inert (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 7 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 6) (k : Nat) (α : Int × Int)
    (hα : nrm α = (P + 1 + 1) ^ (2 * k)) (pα : Prim7 α) : α = pw (Ring7.ring7 LibInt.intR) (nPi P) k := by
  obtain ⟨u, hu, he⟩ := factor_inert P hpr hc k α hα
  rw [pw_neg] at he
  generalize hv : (Ring7.ring7 LibInt.intR).mul u (pw (Ring7.ring7 LibInt.intR) ((Ring7.ring7 LibInt.intR).neg (Ring7.ring7 LibInt.intR).one) k) = v
  have he' : α = (Ring7.ring7 LibInt.intR).mul v (pw (Ring7.ring7 LibInt.intR) (nPi P) k) := by
    rw [he, ← hv]; lib_ring
  have hv1 : nrm v = 1 := by rw [← hv, nrm_mul, hu, nrm_neg_one_pw]
  have v1 := unit_one7 v _ (nrm_one_eq v hv1) (prim7_pow _ (prim_nPi P hc) k) (by rw [← he']; exact pα)
  rw [he', v1]; lib_ring

theorem nrm_nPi : nrm (nPi P) = (P + 1 + 1) * (P + 1 + 1) := by
  apply Int.ofNat.inj; rw [nrm_cast]
  show -Int.ofNat (P + 1 + 1) * -Int.ofNat (P + 1 + 1) + -Int.ofNat (P + 1 + 1) * 0 + 2 * (0 * 0) = Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)
  lib_int

theorem nrm_nPi_pw (k : Nat) : nrm (pw (Ring7.ring7 LibInt.intR) (nPi P) k) = (P + 1 + 1) ^ (2 * k) := by
  rw [HeckePrime7.nrm_pw, nrm_nPi]
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((P + 1 + 1) * (P + 1 + 1)) ^ k * ((P + 1 + 1) * (P + 1 + 1)) = _
    rw [ih, nat_pow2]; lib_nat

/-- **c_W(p^(2k)) = W((−p)^k)** at an inert prime. -/
theorem cw7_even (W : Int × Int → Int × Int) (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 7 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 6) (k : Nat) :
    cw7 W ((P + 1 + 1) ^ (2 * k)) = W (pw (Ring7.ring7 LibInt.intR) (nPi P) k) := by
  have hPD : PD7 ((P + 1 + 1) ^ (2 * k)) (pw (Ring7.ring7 LibInt.intR) (nPi P) k) :=
    ⟨by rw [← nrm_cast, nrm_nPi_pw], prim7_pow _ (prim_nPi P hc) k⟩
  unfold cw7
  rw [sumK_ext (Ring7.ring7 LibInt.intR) _ (fun z => (Ring7.ring7 LibInt.intR).mul (delta (Ring7.ring7 LibInt.intR) z (pw (Ring7.ring7 LibInt.intR) (nPi P) k)) (W z)) (fun z => by
    by_cases hz : PD7 ((P + 1 + 1) ^ (2 * k)) z
    · have e := prim_inert P hpr hc k z (Int.ofNat.inj (by rw [nrm_cast, hz.1])) hz.2
      rw [I7_pos _ _ hz]; unfold delta; rw [ite_pos' _ _ e]
    · rw [I7_neg _ _ hz]; unfold delta
      rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact hPD))])]
  have hb := abs_le7 _ _ hPD.1
  exact HeckeMult.pick_box (Ring7.ring7 LibInt.intR) W _ _ hb.1 hb.2

theorem sq7 (Y L : Int) (hL : Y = 7 * L + 3 ∨ Y = 7 * L + 5 ∨ Y = 7 * L + 6) : ∃ M : Int, Y * Y = 7 * M + 1 ∨ Y * Y = 7 * M + 2 ∨ Y * Y = 7 * M + 4 := by
  rcases hL with hL | hL | hL
  · exact ⟨(1) + (6) * L + (7) * L * L, Or.inr (Or.inl (by rw [hL]; lib_int))⟩
  · exact ⟨(3) + (10) * L + (7) * L * L, Or.inr (Or.inr (by rw [hL]; lib_int))⟩
  · exact ⟨(5) + (12) * L + (7) * L * L, Or.inl (by rw [hL]; lib_int)⟩

theorem step7 (X Y K L : Int) (hK : X = 7 * K + 3 ∨ X = 7 * K + 5 ∨ X = 7 * K + 6) (hL : Y = 7 * L + 3 ∨ Y = 7 * L + 5 ∨ Y = 7 * L + 6) :
    ∃ W : Int, X * Y * Y = 7 * W + 3 ∨ X * Y * Y = 7 * W + 5 ∨ X * Y * Y = 7 * W + 6 := by
  obtain ⟨M, hM⟩ := sq7 Y L hL
  have e : X * Y * Y = X * (Y * Y) := by lib_int
  rw [e]
  rcases hK with hK | hK | hK <;> rcases hM with hM | hM | hM <;> rw [hK, hM]
  · exact ⟨K + (7) * K * M + (3) * M, Or.inl (by lib_int)⟩
  · exact ⟨(2) * K + (7) * K * M + (3) * M, Or.inr (Or.inr (by lib_int))⟩
  · exact ⟨(1) + (4) * K + (7) * K * M + (3) * M, Or.inr (Or.inl (by lib_int))⟩
  · exact ⟨K + (7) * K * M + (5) * M, Or.inr (Or.inl (by lib_int))⟩
  · exact ⟨(1) + (2) * K + (7) * K * M + (5) * M, Or.inl (by lib_int)⟩
  · exact ⟨(2) + (4) * K + (7) * K * M + (5) * M, Or.inr (Or.inr (by lib_int))⟩
  · exact ⟨K + (7) * K * M + (6) * M, Or.inr (Or.inr (by lib_int))⟩
  · exact ⟨(1) + (2) * K + (7) * K * M + (6) * M, Or.inr (Or.inl (by lib_int))⟩
  · exact ⟨(3) + (4) * K + (7) * K * M + (6) * M, Or.inl (by lib_int)⟩

theorem pow_odd (hc : ∃ K, Int.ofNat (P + 1 + 1) = 7 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 6) (k : Nat) : ∃ K : Int, Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 7 * K + 3 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 7 * K + 5 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 7 * K + 6 := by
  obtain ⟨L, hL⟩ := hc
  induction k with
  | zero => exact ⟨L, by rw [show (P + 1 + 1) ^ (2 * 0 + 1) = P + 1 + 1 from Nat.one_mul _]; exact hL⟩
  | succ k ih =>
    obtain ⟨K, hK⟩ := ih
    have e : Int.ofNat ((P + 1 + 1) ^ (2 * (k + 1) + 1)) = Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) * Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by lib_nat]; rfl
    rw [e]
    exact step7 _ _ K L hK hL

/-- **c_W(p^(2k+1)) = 0** at an inert prime. -/
theorem cw7_odd (W : Int × Int → Int × Int) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 7 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 6) (k : Nat) : cw7 W ((P + 1 + 1) ^ (2 * k + 1)) = (Ring7.ring7 LibInt.intR).zero := by
  obtain ⟨K, hK⟩ := pow_odd P hc k
  exact cw7_zero W _ K hK

end Inert7

#print axioms Inert7.en_mod7
#print axioms Inert7.cw7_zero
#print axioms Inert7.en_Pi
#print axioms Inert7.nrm_Pi
#print axioms Inert7.cj_Pi
#print axioms Inert7.not_p
#print axioms Inert7.dvd_conv
#print axioms Inert7.split_sq
#print axioms Inert7.inert_div
#print axioms Inert7.nat_pow2
#print axioms Inert7.factor_inert
#print axioms Inert7.prim_nPi
#print axioms Inert7.pw_neg
#print axioms Inert7.nrm_neg_one_pw
#print axioms Inert7.prim_inert
#print axioms Inert7.nrm_nPi
#print axioms Inert7.nrm_nPi_pw
#print axioms Inert7.cw7_even
#print axioms Inert7.sq7
#print axioms Inert7.step7
#print axioms Inert7.pow_odd
#print axioms Inert7.cw7_odd
