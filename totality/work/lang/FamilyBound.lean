/-
  lang/FamilyBound — T43, cycle 121: Hasse's bound for every quartic and every sextic twist over 𝔽_p.

    quartic_bound   φ_p(D)² + s = 4p   (y² = x³ + Dx, every odd p, D ≠ 0)          (QuarticFamily.family_trace; inert: 0)
    sextic_bound    ψ_p(D)² + s = 4p   (y² = x³ + D, every p > 3, D ≠ 0)           (FinCubicNorm over 𝔽_p; inert: 0)
  |a_p| ≤ 2√p for all CM curves with j = 1728 or j = 0 over ℚ at every good prime — Ramanujan–Petersson for the
  corresponding CM newforms, as integer statements.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.SexticHD
import lang.HasseBoundP

namespace FamilyBound

open FTAChain ZMod YMChain FiniteRecChain LibInt

theorem quartic_bound (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1)
    (D : Zp (2 * k + 1 + 1)) (hD : D ≠ (ring (2 * k + 1 + 1)).zero) :
    ∃ s : Nat, Jacobsthal.phi k D * Jacobsthal.phi k D + Int.ofNat s = 4 * Int.ofNat (2 * k + 1 + 1 + 1) := by
  cases EveryPrime.nat_even_odd k with
  | inl h =>
    match h with
    | ⟨j, hj⟩ =>
      subst hj
      refine ⟨4 * (2 * (2 * j) + 1 + 1 + 1), ?_⟩
      rw [QuarticFamily.phi_inert (2 * j) hpr (BaseChange.chi_negone j (TwoPower.negone_odd' (2 * (2 * j) + 1) j)) D,
        show Int.ofNat (4 * (2 * (2 * j) + 1 + 1 + 1)) = 4 * Int.ofNat (2 * (2 * j) + 1 + 1 + 1) from rfl]
      lib_int
  | inr h =>
    match h with
    | ⟨j, hj⟩ =>
      subst hj
      match QuarticFamily.family_trace j hpr D hD with
      | ⟨u, v, huv, hc⟩ =>
        have hP : Int.ofNat u * Int.ofNat u + Int.ofNat v * Int.ofNat v = Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) :=
          congrArg Int.ofNat huv
        generalize Jacobsthal.phi (2 * j + 1) D = S at hc ⊢
        have h4 : Int.ofNat (4 * (v * v)) = 4 * (Int.ofNat v * Int.ofNat v) := rfl
        have h4' : Int.ofNat (4 * (u * u)) = 4 * (Int.ofNat u * Int.ofNat u) := rfl
        cases hc with
        | inl e => exact ⟨4 * (v * v), by rw [e, h4, ← hP]; show (2 * Int.ofNat u) * (2 * Int.ofNat u) + _ = _; lib_int⟩
        | inr hc =>
          cases hc with
          | inl e => exact ⟨4 * (v * v), by rw [e, h4, ← hP]; show -(2 * Int.ofNat u) * -(2 * Int.ofNat u) + _ = _; lib_int⟩
          | inr hc =>
            cases hc with
            | inl e => exact ⟨4 * (u * u), by rw [e, h4', ← hP]; show (2 * Int.ofNat v) * (2 * Int.ofNat v) + _ = _; lib_int⟩
            | inr e => exact ⟨4 * (u * u), by rw [e, h4', ← hP]; show -(2 * Int.ofNat v) * -(2 * Int.ofNat v) + _ = _; lib_int⟩

theorem sextic_bound (k : Nat) (hk : 1 ≤ k) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1)
    (D : Zp (2 * k + 1 + 1)) (hD : D ≠ (ring (2 * k + 1 + 1)).zero) :
    ∃ s : Nat, FinCubic.psi (FinField.ffp k hpr) D * FinCubic.psi (FinField.ffp k hpr) D + Int.ofNat s
      = 4 * Int.ofNat (2 * k + 1 + 1 + 1) := by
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
    | inl h =>
      match h with
      | ⟨t, ht⟩ =>
        subst ht
        refine ⟨4 * (2 * (3 * t + 1) + 1 + 1 + 1), ?_⟩
        rw [show FinCubic.psi (FinField.ffp (3 * t + 1) hpr) D = CubicJacob.psi (3 * t + 1) D from rfl,
          SexticFamily.psi_inert (3 * t + 1) hpr (4 * t + 3) (by lib_nat) D,
          show Int.ofNat (4 * (2 * (3 * t + 1) + 1 + 1 + 1)) = 4 * Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) from rfl]
        lib_int
    | inr h =>
      match h with
      | ⟨t, ht⟩ =>
        subst ht
        match FinCubicNorm.norm_twist (FinField.ffp (3 * t + 2) hpr) (2 * t + 2) (by show 2 * (3 * t + 2 + 1) = _; lib_nat) D hD with
        | ⟨b, hb⟩ =>
          match FinCubicSign.sq_nn b with
          | ⟨nb, hnb⟩ =>
            refine ⟨3 * nb, ?_⟩
            rw [show Int.ofNat (3 * nb) = 3 * Int.ofNat nb from rfl, ← hnb]
            exact hb

end FamilyBound

#print axioms FamilyBound.quartic_bound
#print axioms FamilyBound.sextic_bound
