/-
  lang/SexticHD — T43, cycle 120: a(𝔽_{p²}) = a_p² − 2p for every sextic twist y² = x³ + D at every split p ≡ 1 (mod 3).

  X = −ψ_{𝔽_{p²}}(D), Y = ψ_{𝔽_p}(D), X' = Y² − 2p:
    X ≡ X' (mod p)        SplitHasseD
    X ≡ X' (mod 3)        ψ ≡ χ (mod 3) (FinCubicNorm), χ_{p²}(D) = 1, χ_p(D)² = 1, p ≡ 1 (mod 3)
    X ≡ X' (mod 2)        ψ ≡ 1 + #{x³ = −D} (mod 2) (CubeCount), equal counts over 𝔽_p and 𝔽_{p²} (CubeLift)
    X² + 3B² = 4p², X'² + 3(Yb)² = 4p²   (FinCubicNorm)
  so X − X' = 6ps and (X − X')² + (X + X')² + 6B² + 6(Yb)² = 16p² forces s = 0:
    sextic_hd_split   −ψ_{p²}(D) = ψ_p(D)² − 2p.
  With SexticInert every curve y² = x³ + D (D ∈ 𝔽_p^×) has the Frobenius-square identity at every prime p > 3.

  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.CubeLift
import lang.SexticInert

namespace SexticHD

open FTAChain ZMod YMChain FiniteRecChain LibRing LibInt HasseDavenport

/-- the integer finish. -/
theorem finish6 (P X Y B b q T2 T1 c R N2 N1 : Int) (hP0 : P ≠ 0) (hP : P = 3 * c + 1) (hPo : ∃ e, P = 2 * e + 1)
    (hq : -X + Y * Y = P * q)
    (hX3 : -X = 1 + 3 * T2) (hY3 : (Y = 1 + 3 * T1) ∨ (Y = -1 + 3 * T1))
    (hX2 : -X = P * P - R - 2 * N2) (hY2 : Y = P - R - 2 * N1)
    (hXn : X * X + 3 * (B * B) = 4 * (P * P)) (hYn : Y * Y + 3 * (b * b) = 4 * P) :
    X = Y * Y - 2 * P := by
  match hPo with
  | ⟨e, he⟩ =>
  have hd : X - (Y * Y - 2 * P) = P * (2 - q) := by
    calc X - (Y * Y - 2 * P) = 2 * P - (-X + Y * Y) := by lib_int
      _ = P * (2 - q) := by rw [hq]; lib_int
  -- 3 | 2 − q
  have h3 : ∃ s3, 2 - q = 3 * s3 := by
    have hY2' : ∃ T, Y * Y = 1 + 3 * T := by
      cases hY3 with
      | inl h => exact ⟨2 * T1 + 3 * T1 * T1, by rw [h]; lib_int⟩
      | inr h => exact ⟨-2 * T1 + 3 * T1 * T1, by rw [h]; lib_int⟩
    match hY2' with
    | ⟨T, hT⟩ =>
      have hXv : X = -1 - 3 * T2 := by
        calc X = -(-X) := by lib_int
          _ = -(1 + 3 * T2) := by rw [hX3]
          _ = -1 - 3 * T2 := by lib_int
      refine ⟨-T2 - T + 2 * c + (2 - q) * (-c), ?_⟩
      calc 2 - q = P * (2 - q) - 3 * c * (2 - q) := by rw [hP]; lib_int
        _ = (X - (Y * Y - 2 * P)) - 3 * c * (2 - q) := by rw [hd]
        _ = _ := by
          rw [hXv, hT, hP]; lib_int
  -- 2 | 2 − q
  have hev : ∃ W, X - (Y * Y - 2 * P) = 2 * W := by
    have base : X - (Y * Y - 2 * P) = -4 * (e * e) + R * (3 - R) + 2 * N2 - 4 * (e - N1) * (1 - R) - 4 * ((e - N1) * (e - N1)) := by
      have hXv : X = -(P * P - R - 2 * N2) := by
        calc X = -(-X) := by lib_int
          _ = _ := by rw [hX2]
      rw [hXv, hY2, he]; lib_int
    match GaussInt.int_even_odd R with
    | Or.inl ⟨r, hr⟩ =>
      exact ⟨-2 * (e * e) + (3 * r - 2 * r * r) + N2 - 2 * (e - N1) * (1 - R) - 2 * ((e - N1) * (e - N1)),
        by rw [base, hr]; lib_int⟩
    | Or.inr ⟨r, hr⟩ =>
      exact ⟨-2 * (e * e) + (2 * r + 1) * (1 - r) + N2 - 2 * (e - N1) * (1 - R) - 2 * ((e - N1) * (e - N1)),
        by rw [base, hr]; lib_int⟩
  have h2 : ∃ s2, 2 - q = 2 * s2 := by
    match hev, GaussInt.int_even_odd (2 - q) with
    | _, Or.inl h => exact h
    | ⟨W, hW⟩, Or.inr ⟨u, hu⟩ =>
      exfalso
      exact GaussInt.int_odd_ne_even (2 * e * u + e + u) W (by rw [← hW, hd, hu, he]; lib_int)
  match h3, h2 with
  | ⟨s3, hs3⟩, ⟨s2, hs2⟩ =>
    have hs : ∃ s, 2 - q = 6 * s := by
      match GaussInt.int_even_odd s3 with
      | Or.inl ⟨s, hs⟩ => exact ⟨s, by rw [hs3, hs]; lib_int⟩
      | Or.inr ⟨s, hs⟩ =>
        exfalso
        exact GaussInt.int_odd_ne_even (3 * s + 1) s2 (by rw [← hs2, hs3, hs]; lib_int)
    match hs with
    | ⟨s, hs⟩ =>
      match FinCubicSign.sq_nn s with
      | ⟨0, h0⟩ =>
        have : s = 0 := sq_zero s h0
        calc X = (X - (Y * Y - 2 * P)) + (Y * Y - 2 * P) := by lib_int
          _ = Y * Y - 2 * P := by rw [hd, hs, this]; lib_int
      | ⟨n' + 1, hn⟩ =>
        exfalso
        match FinCubicSign.sq_nn B, FinCubicSign.sq_nn (Y * b), FinCubicSign.sq_nn (X + (Y * Y - 2 * P)), FinCubicSign.sq_nn P with
        | ⟨nB, hnB⟩, ⟨n2, hn2⟩, ⟨m, hm⟩, ⟨pp, hpp⟩ =>
          have key : Int.ofNat (20 * pp + 36 * pp * n' + m + 6 * nB + 6 * n2) = 0 := by
            show 20 * Int.ofNat pp + 36 * Int.ofNat pp * Int.ofNat n' + Int.ofNat m + 6 * Int.ofNat nB + 6 * Int.ofNat n2 = 0
            have e1 : (X - (Y * Y - 2 * P)) * (X - (Y * Y - 2 * P)) = 36 * (P * P) * (s * s) := by rw [hd, hs]; lib_int
            have e2 : (Y * Y - 2 * P) * (Y * Y - 2 * P) + 3 * ((Y * b) * (Y * b)) = 4 * (P * P) := by
              calc (Y * Y - 2 * P) * (Y * Y - 2 * P) + 3 * ((Y * b) * (Y * b))
                  = (Y * Y - 2 * P) * (Y * Y - 2 * P) + Y * Y * (Y * Y + 3 * (b * b)) - Y * Y * (Y * Y) := by lib_int
                _ = 4 * (P * P) := by rw [hYn]; lib_int
            have hss : s * s = Int.ofNat n' + 1 := hn
            rw [← hpp, ← hm, ← hnB, ← hn2]
            calc 20 * (P * P) + 36 * (P * P) * Int.ofNat n' + (X + (Y * Y - 2 * P)) * (X + (Y * Y - 2 * P)) + 6 * (B * B) + 6 * (Y * b * (Y * b))
                = ((X - (Y * Y - 2 * P)) * (X - (Y * Y - 2 * P)) + (X + (Y * Y - 2 * P)) * (X + (Y * Y - 2 * P)))
                  + 6 * (B * B) + 6 * (Y * b * (Y * b)) - 36 * (P * P) * (s * s) + 36 * (P * P) * Int.ofNat n' + 20 * (P * P) := by rw [e1]; lib_int
              _ = 2 * (X * X + 3 * (B * B)) + 2 * ((Y * Y - 2 * P) * (Y * Y - 2 * P) + 3 * ((Y * b) * (Y * b)))
                  - 36 * (P * P) * (s * s) + 36 * (P * P) * Int.ofNat n' + 20 * (P * P) := by lib_int
              _ = 0 := by rw [hXn, e2, hss]; lib_int
          have hk := Int.ofNat.inj key
          match nat_sum_zero _ _ hk with
          | ⟨h1, _⟩ =>
            match nat_sum_zero _ _ h1 with
            | ⟨h2', _⟩ =>
              match nat_sum_zero _ _ h2' with
              | ⟨h3', _⟩ =>
                match nat_sum_zero _ _ h3' with
                | ⟨h4, _⟩ =>
                  have hpp0 : pp = 0 := by
                    cases pp with
                    | zero => rfl
                    | succ q => exact Nat.noConfusion h4
                  exact hP0 (sq_zero P (hpp.trans (by rw [hpp0]; rfl)))

theorem cube_unity {R : Type} [DecidableEq R] (F : FinField.FF R) (N : Nat) (hN : 2 * F.h = 3 * N) :
    ∃ w, w ≠ F.K.one ∧ FinCubic.cube F w = F.K.one :=
  match FinCyclic.split_pow_ff F 1 0 ⟨N, by rw [hN]; lib_nat⟩ with
  | ⟨w, hw3', hw1'⟩ => ⟨w, fun e => hw1' (by rw [e]; exact TwoPower.pwone F.K _),
      by rw [← hw3']; show _ = F.K.mul (F.K.mul (F.K.mul F.K.one w) w) w; unfold FinCubic.cube; lib_ring⟩

theorem neg_pair (t : Nat) (n : Zp (2 * (3 * t + 2) + 1 + 1)) (D : Zp (2 * (3 * t + 2) + 1 + 1)) :
    (Fq2.G2 (2 * (3 * t + 2) + 1) n).neg (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) = ((ring (2 * (3 * t + 2) + 1 + 1)).neg D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) :=
  Prod.ext rfl (DetChain.neg_unique (ring (2 * (3 * t + 2) + 1 + 1)) _ _ ((ring (2 * (3 * t + 2) + 1 + 1)).zero_add _)).symm

/-- **Sextic twists at split p = 6t + 7: −ψ_{p²}(D) = ψ_p(D)² − 2p.** -/
theorem sextic_hd_split (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 2) + 1 + 1 + 1)) (n : Zp (2 * (3 * t + 2) + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) n (3 * t + 2 + 1) = (ring (2 * (3 * t + 2) + 1 + 1)).neg (ring (2 * (3 * t + 2) + 1 + 1)).one) (D : Zp (2 * (3 * t + 2) + 1 + 1)) (hD : D ≠ (ring (2 * (3 * t + 2) + 1 + 1)).zero) :
    -FinCubic.psi (Fq2Inst.ffq (3 * t + 2) hpr n hn) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) = FinCubic.psi (FinField.ffp (3 * t + 2) hpr) D * FinCubic.psi (FinField.ffp (3 * t + 2) hpr) D + -2 * Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) := by
  have hnD : (ring (2 * (3 * t + 2) + 1 + 1)).neg D ≠ (ring (2 * (3 * t + 2) + 1 + 1)).zero := fun e => hD (by rw [← DetChain.neg_neg' (ring (2 * (3 * t + 2) + 1 + 1)) D, e]; exact (DetChain.neg_unique (ring (2 * (3 * t + 2) + 1 + 1)) _ _ ((ring (2 * (3 * t + 2) + 1 + 1)).zero_add _)).symm)
  have hD2 : (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) ≠ (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.zero := fun e => hD (congrArg Prod.fst e)
  have hFh : (Fq2Inst.ffq (3 * t + 2) hpr n hn).h = 3 * (6 * t * t + 14 * t + 7) + 3 := SplitHasse3.hF3 t
  have hN : 2 * (Fq2Inst.ffq (3 * t + 2) hpr n hn).h = 3 * (2 * (6 * t * t + 14 * t + 7) + 2) := by rw [hFh]; lib_nat
  have hNp : 2 * (FinField.ffp (3 * t + 2) hpr).h = 3 * (2 * t + 2) := by show 2 * (3 * t + 2 + 1) = _; lib_nat
  have hPPF : FinMoment.PP (Fq2Inst.ffq (3 * t + 2) hpr n hn) = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) := by
    show Int.ofNat (2 * (Fq2Inst.ffq (3 * t + 2) hpr n hn).h + 1) = _
    rw [CubicSuper2.h_eq (3 * t + 2) hpr n hn, CubicSuper.sq_id]; rfl
  have hPPp : FinMoment.PP (FinField.ffp (3 * t + 2) hpr) = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) := rfl
  -- mod p
  have h0 : castZ (ring (2 * (3 * t + 2) + 1 + 1)) (FinCubic.psi (Fq2Inst.ffq (3 * t + 2) hpr n hn) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) + FinCubic.psi (FinField.ffp (3 * t + 2) hpr) D * FinCubic.psi (FinField.ffp (3 * t + 2) hpr) D) = (ring (2 * (3 * t + 2) + 1 + 1)).zero := by
    rw [IntCast.castZ_add, castZ_mul, SplitHasseD.split_hasseD t hpr n hn D]; lib_ring
  match castZ_zero_dvd (2 * (3 * t + 2) + 1 + 1) _ h0 with
  | ⟨q, hq⟩ =>
  -- mod 3
  match FinCubicNorm.psi_mod3 (Fq2Inst.ffq (3 * t + 2) hpr n hn) _ hN (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero), FinCubicNorm.psi_mod3 (FinField.ffp (3 * t + 2) hpr) _ hNp D with
  | ⟨T2, hT2⟩, ⟨T1, hT1⟩ =>
  have hchi2 : FinField.chi (Fq2Inst.ffq (3 * t + 2) hpr n hn) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) = 1 := by
    apply FinField.chi_one_of _ _ hD2
    show Frobenius.pw (Fq2.G2 (2 * (3 * t + 2) + 1) n) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) (Fq2Inst.ffq (3 * t + 2) hpr n hn).h = (Fq2.G2 (2 * (3 * t + 2) + 1) n).one
    rw [CubicSuper2.h_eq (3 * t + 2) hpr n hn, QuadFrob.pw_embed (2 * (3 * t + 2) + 1) n,
      show (2 * (3 * t + 2) + 1 + 1 + 1 + 1) * (3 * t + 2 + 1) = (2 * (3 * t + 2) + 1 + 1) * (3 * t + 2 + 2) by lib_nat, ← TwoPower.pwpow,
      ZMod.unit_pow (2 * (3 * t + 2) + 1) hpr _ hD, TwoPower.pwone]
    rfl
  rw [hchi2] at hT2
  have hY3 : (FinCubic.psi (FinField.ffp (3 * t + 2) hpr) D = 1 + 3 * T1) ∨ (FinCubic.psi (FinField.ffp (3 * t + 2) hpr) D = -1 + 3 * T1) := by
    cases FinClass.chi_cases (FinField.ffp (3 * t + 2) hpr) D with
    | inl h => exact absurd h (FinClass.chi_ne_zero (FinField.ffp (3 * t + 2) hpr) D hD)
    | inr h =>
      cases h with
      | inl h1 => left; rw [hT1, h1]
      | inr h1 => right; rw [hT1, h1]
  -- parity: equal cube-root counts
  match cube_unity (Fq2Inst.ffq (3 * t + 2) hpr n hn) _ hN, cube_unity (FinField.ffp (3 * t + 2) hpr) _ hNp with
  | ⟨w2, hw21, hw23⟩, ⟨w1, hw11, hw13⟩ =>
  have hR : CubeCount.Rc (Fq2Inst.ffq (3 * t + 2) hpr n hn) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) = CubeCount.Rc (FinField.ffp (3 * t + 2) hpr) D := by
    by_cases hv : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) ((ring (2 * (3 * t + 2) + 1 + 1)).neg D) (2 * t + 2) = (ring (2 * (3 * t + 2) + 1 + 1)).one
    · match CubeLift.cubic_euler t hpr _ hnD hv with
      | ⟨s0, hs0, hs3⟩ =>
        rw [CubeCount.R_three (FinField.ffp (3 * t + 2) hpr) w1 hw11 hw13 D s0 hs0 hs3,
          CubeCount.R_three (Fq2Inst.ffq (3 * t + 2) hpr n hn) w2 hw21 hw23 (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) (s0, (ring (2 * (3 * t + 2) + 1 + 1)).zero) (fun e => hs0 (congrArg Prod.fst e)) (by
            show (Fq2.G2 (2 * (3 * t + 2) + 1) n).mul (s0, (ring (2 * (3 * t + 2) + 1 + 1)).zero) ((Fq2.G2 (2 * (3 * t + 2) + 1) n).mul (s0, (ring (2 * (3 * t + 2) + 1 + 1)).zero) (s0, (ring (2 * (3 * t + 2) + 1 + 1)).zero)) = (Fq2.G2 (2 * (3 * t + 2) + 1) n).neg (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero)
            rw [Fq2.embed_mul, Fq2.embed_mul, hs3, neg_pair])]
    · rw [CubeCount.R_zero (FinField.ffp (3 * t + 2) hpr) D (fun x hx => hv (by
          have hx' : (ring (2 * (3 * t + 2) + 1 + 1)).mul x ((ring (2 * (3 * t + 2) + 1 + 1)).mul x x) = (ring (2 * (3 * t + 2) + 1 + 1)).neg D := hx
          have hx0 : x ≠ (ring (2 * (3 * t + 2) + 1 + 1)).zero := fun e => hnD (by rw [← hx', e]; show (ring (2 * (3 * t + 2) + 1 + 1)).mul (ring (2 * (3 * t + 2) + 1 + 1)).zero _ = _; exact DetChain.zero_mul' (ring (2 * (3 * t + 2) + 1 + 1)) _)
          rw [show (ring (2 * (3 * t + 2) + 1 + 1)).neg D = Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) x 3 by rw [← hx']; show _ = (ring (2 * (3 * t + 2) + 1 + 1)).mul ((ring (2 * (3 * t + 2) + 1 + 1)).mul ((ring (2 * (3 * t + 2) + 1 + 1)).mul (ring (2 * (3 * t + 2) + 1 + 1)).one x) x) x; lib_ring,
            TwoPower.pwpow, show 3 * (2 * t + 2) = 2 * (3 * t + 2) + 1 + 1 by lib_nat]
          exact ZMod.unit_pow (2 * (3 * t + 2) + 1) hpr x hx0)),
        CubeCount.R_zero (Fq2Inst.ffq (3 * t + 2) hpr n hn) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) (fun z hz => hv (CubeLift.lift_cube t hpr n hn _ hnD z (by
          have : (Fq2.G2 (2 * (3 * t + 2) + 1) n).mul z ((Fq2.G2 (2 * (3 * t + 2) + 1) n).mul z z) = (Fq2.G2 (2 * (3 * t + 2) + 1) n).neg (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) := hz
          rw [this, neg_pair])))]
  have hpar2 := CubeCount.psi_parity (Fq2Inst.ffq (3 * t + 2) hpr n hn) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero)
  have hpar1 := CubeCount.psi_parity (FinField.ffp (3 * t + 2) hpr) D
  rw [hPPF, hR] at hpar2
  rw [hPPp] at hpar1
  match FinCubicNorm.norm_twist (Fq2Inst.ffq (3 * t + 2) hpr n hn) _ hN (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) hD2, FinCubicNorm.norm_twist (FinField.ffp (3 * t + 2) hpr) _ hNp D hD with
  | ⟨B, hB⟩, ⟨b, hb⟩ =>
  rw [hPPF] at hB
  rw [hPPp] at hb
  generalize FinCubic.psi (Fq2Inst.ffq (3 * t + 2) hpr n hn) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) = S2 at hq hT2 hpar2 hB ⊢
  generalize FinCubic.psi (FinField.ffp (3 * t + 2) hpr) D = S1 at hq hY3 hpar1 hb ⊢
  have hP : Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) = 3 * (2 * Int.ofNat t + 2) + 1 := by show 2 * (3 * Int.ofNat t + 2) + 1 + 1 + 1 = _; lib_int
  have hPo : ∃ e, Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) = 2 * e + 1 := ⟨3 * Int.ofNat t + 3, by rw [hP]; lib_int⟩
  have hP0 : Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
  have hfin := finish6 (Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1)) (-S2) S1 B b q T2 T1 (2 * Int.ofNat t + 2) (CubeCount.Rc (FinField.ffp (3 * t + 2) hpr) D) (sumK FinConic.Z (fun x => FinCubicTrace.nq (Fq2Inst.ffq (3 * t + 2) hpr n hn) ((Fq2Inst.ffq (3 * t + 2) hpr n hn).K.add (FinCubic.cube (Fq2Inst.ffq (3 * t + 2) hpr n hn) x) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero))) (Fq2Inst.ffq (3 * t + 2) hpr n hn).els) (sumK FinConic.Z (fun x => FinCubicTrace.nq (FinField.ffp (3 * t + 2) hpr) ((FinField.ffp (3 * t + 2) hpr).K.add (FinCubic.cube (FinField.ffp (3 * t + 2) hpr) x) D)) (FinField.ffp (3 * t + 2) hpr).els) hP0 hP hPo
    (by rw [← hq]; lib_int) (by rw [hT2]; lib_int) hY3 (by rw [hpar2]; lib_int) (by rw [hpar1]; lib_int)
    (by rw [← hB]; lib_int) hb
  rw [hfin]; lib_int

/-- **Every sextic twist y² = x³ + D, D ∈ 𝔽_p^×, at every prime p > 3: −ψ_{p²}(D) = ψ_p(D)² − 2p.** -/
theorem every_sextic (k : Nat) (hk : 1 ≤ k) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = (2 * k + 1 + 1 + 1)) (n : Zp (2 * k + 1 + 1))
    (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (D : Zp (2 * k + 1 + 1)) (hD : D ≠ (ring (2 * k + 1 + 1)).zero) :
    -FinCubic.psi (Fq2Inst.ffq k hpr n hn) (D, (ring (2 * k + 1 + 1)).zero) = FinCubic.psi (FinField.ffp k hpr) D * FinCubic.psi (FinField.ffp k hpr) D + -2 * Int.ofNat (2 * k + 1 + 1 + 1) := by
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
        exact SexticInert.sextic_hd_inert (3 * t + 1) (2 * t + 2) (by lib_nat) hpr n hn D hD
    | inr h =>
      match h with
      | ⟨t, ht⟩ => subst ht; exact sextic_hd_split t hpr n hn D hD

end SexticHD

#print axioms SexticHD.finish6
#print axioms SexticHD.cube_unity
#print axioms SexticHD.neg_pair
#print axioms SexticHD.sextic_hd_split
#print axioms SexticHD.every_sextic
