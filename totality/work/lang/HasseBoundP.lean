/-
  lang/HasseBoundP — T43, cycle 109: Hasse's bound a_p² ≤ 4p (Ramanujan for the CM forms) at every prime, both curves.

    hasse_i       ∃ s, S² + s = 4p,  S = Σ_{𝔽_p} χ(x³ − x),  every odd p        (inert: S = 0; split: S = −2a, s = 4b²)
    hasse_omega   ∃ s, ψ(1)² + s = 4p, ψ(1) = Σ_{𝔽_p} χ(x³ + 1), every p > 3    (inert: 0; split: ψ(1) = −2a, s = 12b²)
  |a_p| ≤ 2√p, i.e. the Satake parameters of the CM newforms have absolute value √p (Ramanujan–Petersson for these
  forms), at every good prime, as integer statements.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.Deuring

namespace HasseBoundP

open FTAChain ZMod YMChain FiniteRecChain LibInt

theorem hasse_i (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1) :
    ∃ s : Nat, sumK LibInt.intR (fun x => QChar.chi k (CMInert.cub (ring (2 * k + 1 + 1)) x)) (ConicSum.L k)
      * sumK LibInt.intR (fun x => QChar.chi k (CMInert.cub (ring (2 * k + 1 + 1)) x)) (ConicSum.L k)
      + Int.ofNat s = 4 * Int.ofNat (2 * k + 1 + 1 + 1) := by
  cases EveryPrime.nat_even_odd k with
  | inl h =>
    match h with
    | ⟨j, hj⟩ => subst hj; exact ⟨4 * (2 * (2 * j) + 1 + 1 + 1), by rw [InertFq.s1_inert j hpr, show Int.ofNat (4 * (2 * (2 * j) + 1 + 1 + 1)) = 4 * Int.ofNat (2 * (2 * j) + 1 + 1 + 1) from rfl]; lib_int⟩
  | inr h =>
    match h with
    | ⟨j, hj⟩ =>
      subst hj
      match SignCM3.ap_primary j hpr with
      | ⟨a, b, hab, _, hS⟩ =>
        have hS' : -sumK LibInt.intR (fun x => QChar.chi (2 * j + 1) (CMInert.cub (ring (2 * (2 * j + 1) + 1 + 1)) x)) (ConicSum.L (2 * j + 1)) = 2 * a := hS
        generalize sumK LibInt.intR (fun x => QChar.chi (2 * j + 1) (CMInert.cub (ring (2 * (2 * j + 1) + 1 + 1)) x)) (ConicSum.L (2 * j + 1)) = S at hS' ⊢
        match FinCubicSign.sq_nn b with
        | ⟨nb, hnb⟩ =>
          refine ⟨4 * nb, ?_⟩
          have e : S = -(2 * a) := by rw [← hS']; lib_int
          rw [e, ← hab, show Int.ofNat (4 * nb) = 4 * Int.ofNat nb from rfl, ← hnb]; lib_int

theorem hasse_omega (k : Nat) (hk : 1 ≤ k) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1) :
    ∃ s : Nat, CubicJacob.psi k (ring (2 * k + 1 + 1)).one * CubicJacob.psi k (ring (2 * k + 1 + 1)).one
      + Int.ofNat s = 4 * Int.ofNat (2 * k + 1 + 1 + 1) := by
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
        exact ⟨4 * (2 * (3 * t + 1) + 1 + 1 + 1), by
          rw [SexticFamily.psi_inert (3 * t + 1) hpr (4 * t + 3) (by lib_nat), show Int.ofNat (4 * (2 * (3 * t + 1) + 1 + 1 + 1)) = 4 * Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) from rfl]; lib_int⟩
    | inr h =>
      match h with
      | ⟨t, ht⟩ =>
        subst ht
        match CubicSign.cubic_exact (3 * t + 2) hpr (2 * t + 2) (by lib_nat) with
        | ⟨a, b, hab, _, hS⟩ =>
          have hS' : -CubicJacob.psi (3 * t + 2) (ring (2 * (3 * t + 2) + 1 + 1)).one = 2 * a := hS
          generalize CubicJacob.psi (3 * t + 2) (ring (2 * (3 * t + 2) + 1 + 1)).one = S at hS' ⊢
          match FinCubicSign.sq_nn b with
          | ⟨nb, hnb⟩ =>
            refine ⟨12 * nb, ?_⟩
            have e : S = -(2 * a) := by rw [← hS']; lib_int
            rw [e, ← hab, show Int.ofNat (12 * nb) = 12 * Int.ofNat nb from rfl, ← hnb]; lib_int

end HasseBoundP

#print axioms HasseBoundP.hasse_i
#print axioms HasseBoundP.hasse_omega
