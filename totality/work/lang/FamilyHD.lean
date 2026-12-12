/-
  lang/FamilyHD — T43, cycle 111: a(𝔽_{p²}) = a_p² − 2p for every quartic twist y² = x³ + Dx, D ∈ 𝔽_p^×, at every odd p.

  φ_q(D) = Σ_{x ∈ 𝔽_q} χ(x(x² + D)), a_q(E_D) = −φ_q(D).
    four_p          φ_p(1)² + φ_p(n)² = 4p at p ≡ 1 (mod 4)                   (JacobMoment, JacobClass; as in CMModular)
    phi_sq_class    φ_p(D)² = φ_p(1)² if χ(D) = 1,  φ_p(n)² if χ(D) = −1        (JacobClass.phi_class)
    family_hd_split p ≡ 1 (mod 4): −φ_{p²}(D) = φ_p(D)² − 2p  (χ(−D) = χ(D); FamilyFq.family_split + HasseDavenport)
    family_hd_inert p ≡ 3 (mod 4): −φ_{p²}(D) = φ_p(D)² − 2p = −2p
    family_hd       every odd p
  So every curve y² = x³ + Dx has the Frobenius-square identity of a CM form at every good prime: the quartic twists of the
  Hecke character of ℚ(i), base-changed to 𝔽_{p²}.

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.FamilyFq
import lang.CMModular

namespace FamilyHD

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Jacobsthal JacobMoment JacobClass LibInt

theorem four_p (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j + 1) + 1 + 1 + 1)) (n : Zp (2 * (2 * j + 1) + 1 + 1))
    (hn0 : n ≠ (ring (2 * (2 * j + 1) + 1 + 1)).zero) (hn : chi (2 * j + 1) n = -1) :
    phi (2 * j + 1) (ring (2 * (2 * j + 1) + 1 + 1)).one * phi (2 * j + 1) (ring (2 * (2 * j + 1) + 1 + 1)).one + phi (2 * j + 1) n * phi (2 * j + 1) n = 4 * P (2 * j + 1) := by
  match GaussSplit.split_one_mod_four j hpr with
  | ⟨i, hi⟩ =>
    have hi0 : i ≠ (ring (2 * (2 * j + 1) + 1 + 1)).zero := fun e => by
      rw [e, DetChain.zero_mul'] at hi
      apply PowerSum.one_ne_zero' (2 * (2 * j + 1) + 1)
      have := congrArg (fun z => (ring (2 * (2 * j + 1) + 1 + 1)).add z (ring (2 * (2 * j + 1) + 1 + 1)).one) hi
      exact (((ring (2 * (2 * j + 1) + 1 + 1)).zero_add (ring (2 * (2 * j + 1) + 1 + 1)).one).symm.trans (this.trans (DetChain.add_neg' (ring (2 * (2 * j + 1) + 1 + 1)) (ring (2 * (2 * j + 1) + 1 + 1)).one)))
    have hchi : chi (2 * j + 1) ((ring (2 * (2 * j + 1) + 1 + 1)).neg (ring (2 * (2 * j + 1) + 1 + 1)).one) = 1 := by rw [← hi]; exact chi_sq (2 * j + 1) hpr i hi0
    have hM := moment (2 * j + 1) hpr
    have hG := grouped (2 * j + 1) hpr n hn0 hn
    rw [hchi] at hM
    rw [hM] at hG
    have hz : (P (2 * j + 1) + -1) * (phi (2 * j + 1) (ring (2 * (2 * j + 1) + 1 + 1)).one * phi (2 * j + 1) (ring (2 * (2 * j + 1) + 1 + 1)).one + phi (2 * j + 1) n * phi (2 * j + 1) n + -1 * (4 * P (2 * j + 1))) = 0 := by
      have : (P (2 * j + 1) + -1) * (phi (2 * j + 1) (ring (2 * (2 * j + 1) + 1 + 1)).one * phi (2 * j + 1) (ring (2 * (2 * j + 1) + 1 + 1)).one + phi (2 * j + 1) n * phi (2 * j + 1) n + -1 * (4 * P (2 * j + 1)))
          = (P (2 * j + 1) + -1) * (phi (2 * j + 1) (ring (2 * (2 * j + 1) + 1 + 1)).one * phi (2 * j + 1) (ring (2 * (2 * j + 1) + 1 + 1)).one + phi (2 * j + 1) n * phi (2 * j + 1) n) + -1 * (2 * (P (2 * j + 1) * ((1 + 1) * (P (2 * j + 1) + -1)))) := by
        lib_int
      rw [this, ← hG]; lib_int
    have hP1 : P (2 * j + 1) + -1 ≠ 0 := fun e => by
      have e1 : P (2 * j + 1) = 1 := by
        have : P (2 * j + 1) = (P (2 * j + 1) + -1) + 1 := by lib_int
        rw [this, e]; rfl
      have e3 := Int.ofNat.inj (show Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) = Int.ofNat 1 from e1)
      exact Nat.noConfusion (Nat.succ.inj e3)
    cases LibInt.int_noZD _ _ hz with
    | inl h => exact absurd h hP1
    | inr h =>
      calc phi (2 * j + 1) (ring (2 * (2 * j + 1) + 1 + 1)).one * phi (2 * j + 1) (ring (2 * (2 * j + 1) + 1 + 1)).one + phi (2 * j + 1) n * phi (2 * j + 1) n
          = (phi (2 * j + 1) (ring (2 * (2 * j + 1) + 1 + 1)).one * phi (2 * j + 1) (ring (2 * (2 * j + 1) + 1 + 1)).one + phi (2 * j + 1) n * phi (2 * j + 1) n + -1 * (4 * P (2 * j + 1))) + 4 * P (2 * j + 1) := by lib_int
        _ = 4 * P (2 * j + 1) := by rw [h]; exact LibInt.intR.zero_add _

theorem phi_sq_one (mm : Nat) (hpr : ∀ d, Dv d (2 * mm + 1 + 1 + 1) → d = 1 ∨ d = 2 * mm + 1 + 1 + 1) (n : Zp (2 * mm + 1 + 1))
    (hn0 : n ≠ (ring (2 * mm + 1 + 1)).zero) (hn : chi mm n = -1) (D : Zp (2 * mm + 1 + 1)) (hD : chi mm D = 1) :
    phi mm D * phi mm D = phi mm (ring (2 * mm + 1 + 1)).one * phi mm (ring (2 * mm + 1 + 1)).one := by
  have hc := phi_class mm hpr n hn0 hn D
  rw [hD] at hc
  exact FinPrimary.two_cancel _ _ (hc.trans (by lib_int))

theorem phi_sq_neg (mm : Nat) (hpr : ∀ d, Dv d (2 * mm + 1 + 1 + 1) → d = 1 ∨ d = 2 * mm + 1 + 1 + 1) (n : Zp (2 * mm + 1 + 1))
    (hn0 : n ≠ (ring (2 * mm + 1 + 1)).zero) (hn : chi mm n = -1) (D : Zp (2 * mm + 1 + 1)) (hD : chi mm D = -1) :
    phi mm D * phi mm D = phi mm n * phi mm n := by
  have hc := phi_class mm hpr n hn0 hn D
  rw [hD] at hc
  exact FinPrimary.two_cancel _ _ (hc.trans (by lib_int))

theorem s2_phi {R : Type} [DecidableEq R] (F : FinField.FF R) :
    sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els = FinConic.phi F (F.K.neg F.K.one) := by
  apply sumK_ext
  intro x
  show FinField.chi F (CMInert.cub F.K x) = FinField.chi F (F.K.mul x (F.K.add (F.K.mul x x) (F.K.neg F.K.one)))
  rw [show CMInert.cub F.K x = F.K.mul x (F.K.add (F.K.mul x x) (F.K.neg F.K.one)) by
    show F.K.add (F.K.mul (F.K.mul x x) x) (F.K.neg x) = _; lib_ring]

theorem s1_phi (mm : Nat) :
    sumK LibInt.intR (fun x => chi mm (CMInert.cub (ring (2 * mm + 1 + 1)) x)) (L mm) = phi mm ((ring (2 * mm + 1 + 1)).neg (ring (2 * mm + 1 + 1)).one) := by
  apply sumK_ext
  intro x
  show chi mm (CMInert.cub (ring (2 * mm + 1 + 1)) x) = chi mm ((ring (2 * mm + 1 + 1)).mul x ((ring (2 * mm + 1 + 1)).add ((ring (2 * mm + 1 + 1)).mul x x) ((ring (2 * mm + 1 + 1)).neg (ring (2 * mm + 1 + 1)).one)))
  rw [show CMInert.cub (ring (2 * mm + 1 + 1)) x = (ring (2 * mm + 1 + 1)).mul x ((ring (2 * mm + 1 + 1)).add ((ring (2 * mm + 1 + 1)).mul x x) ((ring (2 * mm + 1 + 1)).neg (ring (2 * mm + 1 + 1)).one)) by
    show (ring (2 * mm + 1 + 1)).add ((ring (2 * mm + 1 + 1)).mul ((ring (2 * mm + 1 + 1)).mul x x) x) ((ring (2 * mm + 1 + 1)).neg x) = _; lib_ring]

/-- **p ≡ 1 (mod 4).** -/
theorem family_hd_split (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j + 1) + 1 + 1 + 1)) (n : Zp (2 * (2 * j + 1) + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (2 * j + 1) + 1 + 1)) n (2 * j + 1 + 1) = (ring (2 * (2 * j + 1) + 1 + 1)).neg (ring (2 * (2 * j + 1) + 1 + 1)).one) (D : Zp (2 * (2 * j + 1) + 1 + 1)) (hD : D ≠ (ring (2 * (2 * j + 1) + 1 + 1)).zero) :
    -FinConic.phi (Fq2Inst.ffq (2 * j + 1) hpr n hn) (D, (ring (2 * (2 * j + 1) + 1 + 1)).zero) = phi (2 * j + 1) D * phi (2 * j + 1) D + -2 * Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) := by
  have hn0 : n ≠ (ring (2 * (2 * j + 1) + 1 + 1)).zero := fun e => by
    rw [e, HasseCM.pw_zero_succ] at hn
    apply PowerSum.one_ne_zero' (2 * (2 * j + 1) + 1)
    have := congrArg (fun z => (ring (2 * (2 * j + 1) + 1 + 1)).add z (ring (2 * (2 * j + 1) + 1 + 1)).one) hn
    exact (((ring (2 * (2 * j + 1) + 1 + 1)).zero_add (ring (2 * (2 * j + 1) + 1 + 1)).one).symm.trans (this.trans (DetChain.add_neg' (ring (2 * (2 * j + 1) + 1 + 1)) (ring (2 * (2 * j + 1) + 1 + 1)).one)))
  have hnc : chi (2 * j + 1) n = -1 := chi_neg_of (2 * j + 1) n hn0 (fun e => ne_pm (2 * j + 1) (hn.symm.trans e))
  match GaussSplit.split_one_mod_four j hpr with
  | ⟨i, hi⟩ =>
    have hi0 : i ≠ (ring (2 * (2 * j + 1) + 1 + 1)).zero := fun e => by
      rw [e, DetChain.zero_mul'] at hi
      apply PowerSum.one_ne_zero' (2 * (2 * j + 1) + 1)
      have := congrArg (fun z => (ring (2 * (2 * j + 1) + 1 + 1)).add z (ring (2 * (2 * j + 1) + 1 + 1)).one) hi
      exact (((ring (2 * (2 * j + 1) + 1 + 1)).zero_add (ring (2 * (2 * j + 1) + 1 + 1)).one).symm.trans (this.trans (DetChain.add_neg' (ring (2 * (2 * j + 1) + 1 + 1)) (ring (2 * (2 * j + 1) + 1 + 1)).one)))
    have hm1 : chi (2 * j + 1) ((ring (2 * (2 * j + 1) + 1 + 1)).neg (ring (2 * (2 * j + 1) + 1 + 1)).one) = 1 := by rw [← hi]; exact chi_sq (2 * j + 1) hpr i hi0
    have hHD := HasseDavenport.hasse_davenport_split j hpr n hn
    rw [s2_phi, s1_phi] at hHD
    have h4 := four_p j hpr n hn0 hnc
    have hP : P (2 * j + 1) = Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) := rfl
    have hm1sq := phi_sq_one (2 * j + 1) hpr n hn0 hnc _ hm1
    rw [FamilyFq.family_split j hpr n hn D hD]
    have hcD : chi (2 * j + 1) ((ring (2 * (2 * j + 1) + 1 + 1)).neg D) = chi (2 * j + 1) D := by
      rw [show (ring (2 * (2 * j + 1) + 1 + 1)).neg D = (ring (2 * (2 * j + 1) + 1 + 1)).mul ((ring (2 * (2 * j + 1) + 1 + 1)).neg (ring (2 * (2 * j + 1) + 1 + 1)).one) D by lib_ring, chi_mul (2 * j + 1) hpr, hm1]; lib_int
    rw [hcD]
    have hneg : (Fq2.G2 (2 * (2 * j + 1) + 1) n).neg (Fq2.G2 (2 * (2 * j + 1) + 1) n).one = (Fq2Inst.ffq (2 * j + 1) hpr n hn).K.neg (Fq2Inst.ffq (2 * j + 1) hpr n hn).K.one := rfl
    rw [hneg]
    generalize FinConic.phi (Fq2Inst.ffq (2 * j + 1) hpr n hn) ((Fq2Inst.ffq (2 * j + 1) hpr n hn).K.neg (Fq2Inst.ffq (2 * j + 1) hpr n hn).K.one) = S2 at hHD ⊢
    cases JacobClass.chi_cases (2 * j + 1) D with
    | inl h0 => exact absurd h0 (chi_ne_zero (2 * j + 1) D hD)
    | inr h =>
      cases h with
      | inl h1 =>
        rw [h1, phi_sq_one (2 * j + 1) hpr n hn0 hnc D h1, ← hm1sq]
        rw [show -(1 * S2) = -S2 by lib_int, hHD]; lib_int
      | inr h1 =>
        rw [h1, phi_sq_neg (2 * j + 1) hpr n hn0 hnc D h1]
        have e : phi (2 * j + 1) n * phi (2 * j + 1) n = 4 * Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) - phi (2 * j + 1) ((ring (2 * (2 * j + 1) + 1 + 1)).neg (ring (2 * (2 * j + 1) + 1 + 1)).one) * phi (2 * j + 1) ((ring (2 * (2 * j + 1) + 1 + 1)).neg (ring (2 * (2 * j + 1) + 1 + 1)).one) := by
          rw [hm1sq, ← hP, ← h4]; lib_int
        rw [e]
        calc -(-1 * S2) = -(-S2) := by lib_int
          _ = -((-phi (2 * j + 1) ((ring (2 * (2 * j + 1) + 1 + 1)).neg (ring (2 * (2 * j + 1) + 1 + 1)).one)) * (-phi (2 * j + 1) ((ring (2 * (2 * j + 1) + 1 + 1)).neg (ring (2 * (2 * j + 1) + 1 + 1)).one)) + -2 * Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1)) := by rw [hHD]
          _ = _ := by lib_int

/-- **p ≡ 3 (mod 4).** -/
theorem family_hd_inert (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j) + 1 + 1 + 1)) (n : Zp (2 * (2 * j) + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (2 * j) + 1 + 1)) n (2 * j + 1) = (ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one) (D : Zp (2 * (2 * j) + 1 + 1)) (hD : D ≠ (ring (2 * (2 * j) + 1 + 1)).zero) :
    -FinConic.phi (Fq2Inst.ffq (2 * j) hpr n hn) (D, (ring (2 * (2 * j) + 1 + 1)).zero) = phi (2 * j) D * phi (2 * j) D + -2 * Int.ofNat (2 * (2 * j) + 1 + 1 + 1) := by
  rw [QuarticFamily.phi_inert (2 * j) hpr (BaseChange.chi_negone j (TwoPower.negone_odd' (2 * (2 * j) + 1) j)) D,
    FamilyFq.family_inert j hpr n hn D hD]
  have h := InertFq.inert_fq j hpr n hn
  rw [s2_phi, InertFq.s1_inert j hpr] at h
  exact h

/-- **a(𝔽_{p²}) = a_p² − 2p for y² = x³ + Dx, every D ∈ 𝔽_p^×, every odd prime p.** -/
theorem family_hd (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = (2 * k + 1 + 1 + 1)) (n : Zp (2 * k + 1 + 1))
    (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (D : Zp (2 * k + 1 + 1)) (hD : D ≠ (ring (2 * k + 1 + 1)).zero) :
    -FinConic.phi (Fq2Inst.ffq k hpr n hn) (D, (ring (2 * k + 1 + 1)).zero) = phi k D * phi k D + -2 * Int.ofNat (2 * k + 1 + 1 + 1) := by
  cases EveryPrime.nat_even_odd k with
  | inl h => match h with | ⟨j, hj⟩ => subst hj; exact family_hd_inert j hpr n hn D hD
  | inr h => match h with | ⟨j, hj⟩ => subst hj; exact family_hd_split j hpr n hn D hD

end FamilyHD

#print axioms FamilyHD.four_p
#print axioms FamilyHD.phi_sq_one
#print axioms FamilyHD.phi_sq_neg
#print axioms FamilyHD.s2_phi
#print axioms FamilyHD.s1_phi
#print axioms FamilyHD.family_hd_split
#print axioms FamilyHD.family_hd_inert
#print axioms FamilyHD.family_hd
