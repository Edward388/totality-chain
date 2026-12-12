/-
  lang/DeuringTwist — T43, cycle 132: Deuring's criterion for every twist y² = x³ + Dx and y² = x³ + D (D ≠ 0).

    deuring_quartic   p | φ_p(D)  ⇔  p ≡ 3 (mod 4)          (split: φ_p(D) = ±2w, w² + w'² = p, w ≠ 0)
    deuring_sextic    p | ψ_p(D)  ⇔  p ≡ 2 (mod 3), p > 3   (split: ψ_p(D)² + 3B² = 4p, so ψ ≠ 0 and |ψ| < p)
  Every CM curve over ℚ with j = 1728 or j = 0 has supersingular reduction exactly at the primes inert in its CM field.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.FamilyBound
import lang.Deuring

namespace DeuringTwist

open FTAChain ZMod YMChain FiniteRecChain LibInt

theorem deuring_quartic (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1)
    (D : Zp (2 * k + 1 + 1)) (hD : D ≠ (ring (2 * k + 1 + 1)).zero) :
    (∃ q : Int, Jacobsthal.phi k D = Int.ofNat (2 * k + 1 + 1 + 1) * q) ↔ ∃ j, k = 2 * j := by
  constructor
  · intro ⟨q, hq⟩
    cases EveryPrime.nat_even_odd k with
    | inl h => exact h
    | inr h =>
      exfalso
      match h with
      | ⟨j, hj⟩ =>
        subst hj
        match QuarticFamily.family_trace j hpr D hD with
        | ⟨u, v, huv, hc⟩ =>
          have hP : Int.ofNat u * Int.ofNat u + 1 * (Int.ofNat v * Int.ofNat v) = Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) := by
            rw [show (1 : Int) * (Int.ofNat v * Int.ofNat v) = Int.ofNat v * Int.ofNat v by lib_int]; exact congrArg Int.ofNat huv
          have hP' : Int.ofNat v * Int.ofNat v + 1 * (Int.ofNat u * Int.ofNat u) = Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) := by
            rw [← hP]; lib_int
          have hu0 : ∀ w w' : Nat, w * w + w' * w' = 2 * (2 * j + 1) + 1 + 1 + 1 → Int.ofNat w ≠ 0 := fun w w' hw e => by
            have hw0 : w = 0 := Int.ofNat.inj e
            rw [hw0] at hw
            match w' with
            | 0 => exact Nat.noConfusion hw
            | w'' + 1 =>
              exact TwoSquares.not_square (2 * (2 * j + 1) + 1 + 1) w'' (Nat.le_add_left 1 _) (fun d hd => hpr d hd)
                ((show (w'' + 1) * (w'' + 1) = 0 * 0 + (w'' + 1) * (w'' + 1) by lib_nat).trans hw)
          have huv' : v * v + u * u = 2 * (2 * j + 1) + 1 + 1 + 1 := by rw [← huv]; lib_nat
          generalize Jacobsthal.phi (2 * j + 1) D = S at hq hc
          rcases hc with e | e | e | e
          · exact Deuring.not_div (2 * j + 1) 1 (-Int.ofNat u) (Int.ofNat v) q
              (fun h0 => hu0 u v huv (by rw [show Int.ofNat u = -(-Int.ofNat u) by lib_int, h0]; rfl))
              (by show (-Int.ofNat u) * (-Int.ofNat u) + 1 * (Int.ofNat v * Int.ofNat v) = _; rw [← hP]; lib_int) (by rw [← hq, e]; show -(2 * -Int.ofNat u) = 2 * Int.ofNat u; lib_int)
          · exact Deuring.not_div (2 * j + 1) 1 (Int.ofNat u) (Int.ofNat v) q (hu0 u v huv)
              hP (by rw [← hq, e]; show -(2 * Int.ofNat u) = -(2 * Int.ofNat u); rfl)
          · exact Deuring.not_div (2 * j + 1) 1 (-Int.ofNat v) (Int.ofNat u) q
              (fun h0 => hu0 v u huv' (by rw [show Int.ofNat v = -(-Int.ofNat v) by lib_int, h0]; rfl))
              (by show (-Int.ofNat v) * (-Int.ofNat v) + 1 * (Int.ofNat u * Int.ofNat u) = _; rw [← hP']; lib_int) (by rw [← hq, e]; show -(2 * -Int.ofNat v) = 2 * Int.ofNat v; lib_int)
          · exact Deuring.not_div (2 * j + 1) 1 (Int.ofNat v) (Int.ofNat u) q (hu0 v u huv')
              hP' (by rw [← hq, e]; show -(2 * Int.ofNat v) = -(2 * Int.ofNat v); rfl)
  · intro ⟨j, hj⟩
    subst hj
    exact ⟨0, by rw [QuarticFamily.phi_inert (2 * j) hpr (BaseChange.chi_negone j (TwoPower.negone_odd' (2 * (2 * j) + 1) j)) D]; lib_int⟩

theorem deuring_sextic (k : Nat) (hk : 1 ≤ k) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1)
    (D : Zp (2 * k + 1 + 1)) (hD : D ≠ (ring (2 * k + 1 + 1)).zero) :
    (∃ q : Int, FinCubic.psi (FinField.ffp k hpr) D = Int.ofNat (2 * k + 1 + 1 + 1) * q) ↔ ∃ t, k = 3 * t + 1 := by
  constructor
  · intro ⟨q, hq⟩
    cases EveryPrime3.nat_mod3 k with
    | inl h =>
      exfalso
      match h with
      | ⟨t, ht⟩ =>
        cases hpr 3 ⟨2 * t + 1, by rw [ht]; lib_nat⟩ with
        | inl e => exact Nat.noConfusion (Nat.succ.inj (show (2 : Nat) + 1 = 0 + 1 from e))
        | inr e =>
          have e' : 2 * k = 0 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e.symm))
          cases k with
          | zero => exact Nat.not_succ_le_zero 0 hk
          | succ k' => exact Nat.noConfusion (show 2 * k' + 1 + 1 = 0 from e')
    | inr h =>
      cases h with
      | inl h => exact h
      | inr h =>
        exfalso
        match h with
        | ⟨t, ht⟩ =>
          subst ht
          match FinCubicNorm.norm_twist (FinField.ffp (3 * t + 2) hpr) (2 * t + 2) (by show 2 * (3 * t + 2 + 1) = _; lib_nat) D hD with
          | ⟨B, hB⟩ =>
            have hB' : FinCubic.psi (FinField.ffp (3 * t + 2) hpr) D * FinCubic.psi (FinField.ffp (3 * t + 2) hpr) D + 3 * (B * B)
                = 4 * Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) := hB
            rw [hq] at hB'
            match FinCubicSign.sq_nn q, FinCubicSign.sq_nn B with
            | ⟨0, h0⟩, ⟨nb, hnb⟩ =>
              rw [HasseDavenport.sq_zero q h0] at hB'
              exact CubicSuper.three_ne_one (B * B - 8 * Int.ofNat t - 9) (by
                have hP : Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) = 6 * Int.ofNat t + 7 := by show 2 * (3 * Int.ofNat t + 2) + 1 + 1 + 1 = _; lib_int
                rw [hP] at hB'
                calc 3 * (B * B - 8 * Int.ofNat t - 9) = ((6 * Int.ofNat t + 7) * 0 * ((6 * Int.ofNat t + 7) * 0) + 3 * (B * B)) - 24 * Int.ofNat t - 27 := by lib_int
                  _ = 1 := by rw [hB']; lib_int)
            | ⟨n + 1, hn⟩, ⟨nb, hnb⟩ =>
              apply Deuring.succ_add_ne (4 * (6 * t + 7)) ((36 * t * t + 60 * t + 20) + (6 * t + 7) * (6 * t + 7) * n + 3 * nb)
              apply Int.ofNat.inj
              show 4 * (6 * Int.ofNat t + 7) + ((36 * Int.ofNat t * Int.ofNat t + 60 * Int.ofNat t + 20) + (6 * Int.ofNat t + 7) * (6 * Int.ofNat t + 7) * Int.ofNat n + 3 * Int.ofNat nb + 1)
                = 4 * (6 * Int.ofNat t + 7)
              have hP : Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) = 6 * Int.ofNat t + 7 := by show 2 * (3 * Int.ofNat t + 2) + 1 + 1 + 1 = _; lib_int
              rw [hP] at hB'
              have hqq : q * q = Int.ofNat n + 1 := hn
              calc 4 * (6 * Int.ofNat t + 7) + ((36 * Int.ofNat t * Int.ofNat t + 60 * Int.ofNat t + 20) + (6 * Int.ofNat t + 7) * (6 * Int.ofNat t + 7) * Int.ofNat n + 3 * Int.ofNat nb + 1)
                  = (6 * Int.ofNat t + 7) * (6 * Int.ofNat t + 7) * (q * q) + 3 * (B * B) := by rw [hqq, hnb]; lib_int
                _ = 4 * (6 * Int.ofNat t + 7) := by rw [← hB']; lib_int
  · intro ⟨t, ht⟩
    subst ht
    exact ⟨0, by
      rw [show FinCubic.psi (FinField.ffp (3 * t + 1) hpr) D = CubicJacob.psi (3 * t + 1) D from rfl,
        SexticFamily.psi_inert (3 * t + 1) hpr (4 * t + 3) (by lib_nat) D]; lib_int⟩

end DeuringTwist

#print axioms DeuringTwist.deuring_quartic
#print axioms DeuringTwist.deuring_sextic
