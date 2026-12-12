/-
  lang/InertPow3 — T43, cycle 180: y² = x³ + 1 over every field of order p^(2M) at inert p ≡ 2 (mod 3), p = 6t + 5:
  a = 2(−p)^M.

    not_three_dvd   3 ∤ p − 1
    inert_div3      p | U² + 3W² ⇒ p | U, W         (−3 is a non-square mod p: Eisen.inert_neg3)
    inert_desc3     U² + 3W² = p^(2M) ⇒ U = ±p^M, W = 0
    inert_pow3      ψ_F(1) = −2(−p)^M                (FinCubicExact; ψ ≡ 1 mod 3 and (−p)^M ≡ 1 mod 3 fix the sign)

  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import lang.InertPow
import lang.FinPow3

namespace InertPow3

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor EisenFactor
open LibRing (castZ castN)

theorem not_three_dvd (t : Nat) (h : Dv (1 + 2) (2 * (3 * t + 1) + 1 + 1)) : False := by
  match h with
  | ⟨q, hq⟩ =>
    apply EisenAp.three_ne_r (Int.ofNat q - 2 * Int.ofNat t - 1) 1 (fun e => Nat.noConfusion e) (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
    have e : Int.ofNat (6 * t + 4) = Int.ofNat (q * 3) := congrArg Int.ofNat ((show 6 * t + 4 = 2 * (3 * t + 1) + 1 + 1 by lib_nat).trans hq)
    show _ = 1
    have e1 : 6 * Int.ofNat t + 4 = Int.ofNat q * 3 := e
    rw [show 3 * (Int.ofNat q - 2 * Int.ofNat t - 1) = Int.ofNat q * 3 - (6 * Int.ofNat t + 4) + 1 by lib_int, ← e1]; lib_int

theorem castThree {R : Type} (K : DetChain.CRing R) : castZ K 3 = K.add K.one (K.add K.one K.one) := by
  show K.add K.one (K.add K.one (K.add K.one K.zero)) = _
  rw [DetChain.add_zero']

theorem inert_div3 (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 1) + 1 + 1 + 1)) (c d n : Int)
    (h : c * c + 3 * (d * d) = Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * n) : (∃ u, c = Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * u) ∧ (∃ v, d = Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * v) := by
  have h0 : (ring (2 * (3 * t + 1) + 1 + 1)).add ((ring (2 * (3 * t + 1) + 1 + 1)).mul (castZ (ring (2 * (3 * t + 1) + 1 + 1)) c) (castZ (ring (2 * (3 * t + 1) + 1 + 1)) c)) ((ring (2 * (3 * t + 1) + 1 + 1)).mul (Eisen.three (2 * (3 * t + 1) + 1)) ((ring (2 * (3 * t + 1) + 1 + 1)).mul (castZ (ring (2 * (3 * t + 1) + 1 + 1)) d) (castZ (ring (2 * (3 * t + 1) + 1 + 1)) d))) = (ring (2 * (3 * t + 1) + 1 + 1)).zero := by
    rw [show Eisen.three (2 * (3 * t + 1) + 1) = castZ (ring (2 * (3 * t + 1) + 1 + 1)) 3 from (castThree (ring (2 * (3 * t + 1) + 1 + 1))).symm,
      ← HasseDavenport.castZ_mul, ← HasseDavenport.castZ_mul, ← HasseDavenport.castZ_mul, ← IntCast.castZ_add, h,
      HasseDavenport.castZ_mul, CubeAp.castP, DetChain.zero_mul']
  generalize hCd : castZ (ring (2 * (3 * t + 1) + 1 + 1)) c = C at h0
  generalize hDd : castZ (ring (2 * (3 * t + 1) + 1 + 1)) d = D at h0
  have hD : D = (ring (2 * (3 * t + 1) + 1 + 1)).zero := by
    by_cases hD : D = (ring (2 * (3 * t + 1) + 1 + 1)).zero
    · exact hD
    · exfalso
      have hinv := ZMod.inv_exists (2 * (3 * t + 1) + 1) hpr D hD
      generalize Frobenius.pw (ring (2 * (3 * t + 1) + 1 + 1)) D (2 * (3 * t + 1) + 1) = Di at hinv
      apply not_three_dvd t
      apply Eisen.inert_neg3 (2 * (3 * t + 1) + 1) hpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) ((ring (2 * (3 * t + 1) + 1 + 1)).mul C Di)
      have hCC : (ring (2 * (3 * t + 1) + 1 + 1)).mul C C = (ring (2 * (3 * t + 1) + 1 + 1)).neg ((ring (2 * (3 * t + 1) + 1 + 1)).mul (Eisen.three (2 * (3 * t + 1) + 1)) ((ring (2 * (3 * t + 1) + 1 + 1)).mul D D)) := DetChain.neg_unique (ring (2 * (3 * t + 1) + 1 + 1)) _ _ h0
      rw [show (ring (2 * (3 * t + 1) + 1 + 1)).mul ((ring (2 * (3 * t + 1) + 1 + 1)).mul C Di) ((ring (2 * (3 * t + 1) + 1 + 1)).mul C Di) = (ring (2 * (3 * t + 1) + 1 + 1)).mul ((ring (2 * (3 * t + 1) + 1 + 1)).mul C C) ((ring (2 * (3 * t + 1) + 1 + 1)).mul Di Di) by lib_ring, hCC,
        show (ring (2 * (3 * t + 1) + 1 + 1)).mul ((ring (2 * (3 * t + 1) + 1 + 1)).neg ((ring (2 * (3 * t + 1) + 1 + 1)).mul (Eisen.three (2 * (3 * t + 1) + 1)) ((ring (2 * (3 * t + 1) + 1 + 1)).mul D D))) ((ring (2 * (3 * t + 1) + 1 + 1)).mul Di Di)
          = (ring (2 * (3 * t + 1) + 1 + 1)).neg ((ring (2 * (3 * t + 1) + 1 + 1)).mul (Eisen.three (2 * (3 * t + 1) + 1)) ((ring (2 * (3 * t + 1) + 1 + 1)).mul ((ring (2 * (3 * t + 1) + 1 + 1)).mul Di D) ((ring (2 * (3 * t + 1) + 1 + 1)).mul Di D))) by lib_ring, hinv]
      rw [show (ring (2 * (3 * t + 1) + 1 + 1)).mul (ring (2 * (3 * t + 1) + 1 + 1)).one (ring (2 * (3 * t + 1) + 1 + 1)).one = (ring (2 * (3 * t + 1) + 1 + 1)).one from (ring (2 * (3 * t + 1) + 1 + 1)).one_mul _, (ring (2 * (3 * t + 1) + 1 + 1)).mul_comm, (ring (2 * (3 * t + 1) + 1 + 1)).one_mul]
  have hC : C = (ring (2 * (3 * t + 1) + 1 + 1)).zero := by
    rw [hD, DetChain.mul_zero, DetChain.mul_zero, DetChain.add_zero'] at h0
    cases ZMod.nozd (2 * (3 * t + 1) + 1) hpr _ _ h0 with
    | inl h => exact h
    | inr h => exact h
  exact ⟨HasseDavenport.castZ_zero_dvd _ c (hCd.trans hC), HasseDavenport.castZ_zero_dvd _ d (hDd.trans hD)⟩

theorem inert_desc3 (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 1) + 1 + 1 + 1)) : ∀ (M : Nat) (c d : Int),
    c * c + 3 * (d * d) = ipow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) (2 * M) →
    ∃ c0 d0 : Int, c = ipow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) M * c0 ∧ d = ipow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) M * d0 ∧ c0 * c0 + 3 * (d0 * d0) = 1
  | 0, c, d, h => ⟨c, d, by show c = 1 * c; lib_int, by show d = 1 * d; lib_int, h⟩
  | M + 1, c, d, h => by
    have h1 : c * c + 3 * (d * d) = Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * (ipow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) (2 * M) * Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) := by
      rw [h]; show ipow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) (2 * M) * Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) = _; lib_int
    match inert_div3 t hpr c d _ h1 with
    | ⟨⟨c1, hc1⟩, ⟨d1, hd1⟩⟩ =>
      have h2 : c1 * c1 + 3 * (d1 * d1) = ipow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) (2 * M) := by
        apply FermatUnique.cancelP (2 * (3 * t + 1) + 1)
        apply FermatUnique.cancelP (2 * (3 * t + 1) + 1)
        rw [show Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * (c1 * c1 + 3 * (d1 * d1))) = Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * c1 * (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * c1) + 3 * (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * d1 * (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * d1)) by lib_int,
          ← hc1, ← hd1, h]
        show ipow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) (2 * M) * Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) = _; lib_int
      match inert_desc3 t hpr M c1 d1 h2 with
      | ⟨c0, d0, e1, e2, e3⟩ =>
        refine ⟨c0, d0, ?_, ?_, e3⟩
        · rw [hc1, e1]; show _ = ipow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) M * Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * c0; lib_int
        · rw [hd1, e2]; show _ = ipow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) M * Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * d0; lib_int

theorem one_mod3_pow (Q e : Int) (hQ : Q = 3 * e + 1) : ∀ M, ∃ f, ipow Q M = 3 * f + 1
  | 0 => ⟨0, rfl⟩
  | M + 1 => match one_mod3_pow Q e hQ M with
    | ⟨f, hf⟩ => ⟨3 * f * e + f + e, by show ipow Q M * Q = _; rw [hf, hQ]; lib_int⟩

theorem ipow_two (P : Int) : ∀ M, ipow P (2 * M) = ipow (P * P) M
  | 0 => rfl
  | M + 1 => by
    show ipow P (2 * M) * P * P = ipow (P * P) M * (P * P)
    rw [ipow_two P M]; lib_int

variable {R : Type} [DecidableEq R]

/-- **Inert p ≡ 2 (mod 3): a(F) = 2(−p)^M for y² = x³ + 1 over every F of order p^(2M).** -/
theorem inert_pow3 (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 1) + 1 + 1 + 1)) (F : FinField.FF R) (M : Nat)
    (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) (2 * M)) :
    (FinCubic.psi F F.K.one) = -2 * ipow (-Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) M := by
  have hN : ∃ N, 2 * F.h = 3 * N := by
    match one_mod3_pow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) (Int.ofNat (12 * t * t + 20 * t + 8)) (by
        show Int.ofNat ((2 * (3 * t + 1) + 1 + 1 + 1) * (2 * (3 * t + 1) + 1 + 1 + 1)) = Int.ofNat (3 * (12 * t * t + 20 * t + 8) + 1)
        exact congrArg Int.ofNat (by lib_nat)) M with
    | ⟨f, hf⟩ =>
      rw [← ipow_two, ← hq] at hf
      have e : Int.ofNat (2 * F.h) = 3 * f := by
        have h1 : Int.ofNat (2 * F.h) + 1 = 3 * f + 1 := hf
        rw [show Int.ofNat (2 * F.h) = (Int.ofNat (2 * F.h) + 1) + -1 by lib_int, h1]; lib_int
      match EisenUnique.nat_of_three (2 * F.h) f e with
      | ⟨q, hq'⟩ => exact ⟨q, by rw [hq']; lib_nat⟩
  match hN with
  | ⟨N, hN⟩ =>
  match FinCubicExact.fin_cubic_trace F N hN, FinCubicTrace.psi_one_mod3_ff F N hN with
  | ⟨U, W, hUW, hpsi⟩, ⟨T, hT⟩ =>
    generalize FinCubic.psi F F.K.one = sF at hpsi hT ⊢
    have hZ : ∃ Z : Int, sF = -2 * Z ∧ Z * Z = Int.ofNat U * Int.ofNat U := by
      cases hpsi with
      | inl h => exact ⟨-Int.ofNat U, by rw [h]; show 2 * Int.ofNat U = _; lib_int, by lib_int⟩
      | inr h => exact ⟨Int.ofNat U, by rw [h]; show -(2 * Int.ofNat U) = _; lib_int, rfl⟩
    match hZ with
    | ⟨Z, hZs, hZZ⟩ =>
    have hZ1 : ∃ s, Z = 3 * s + 1 := ⟨Z + T, by
      have : -2 * Z = 1 + 3 * T := hZs.symm.trans hT
      rw [show 3 * (Z + T) + 1 = 3 * Z + (1 + 3 * T) by lib_int, ← this]; lib_int⟩
    have hnorm : Z * Z + 3 * (Int.ofNat W * Int.ofNat W) = ipow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) (2 * M) := by
      rw [hZZ, ← hq]; exact congrArg Int.ofNat hUW
    match inert_desc3 t hpr M Z (Int.ofNat W) hnorm with
    | ⟨c0, d0, e1, e2, e3⟩ =>
      have hd0 : d0 = 0 := by
        cases enorm_one ⟨c0, d0⟩ e3 with
        | inl h => exact congrArg GI.im h
        | inr h => exact congrArg GI.im h
      have hW : Int.ofNat W = 0 := by rw [e2, hd0]; lib_int
      have hZ2 : Z * Z = ipow (-Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) M * ipow (-Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) M := by
        rw [InertPow.ipow_neg_sq, ← hnorm, hW]; lib_int
      have hQ1 : ∃ f, ipow (-Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) M = 3 * f + 1 :=
        one_mod3_pow (-Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) (-Int.ofNat (2 * t + 2)) (by
          have h4 : Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) + 1 = 3 * Int.ofNat (2 * t + 2) := congrArg Int.ofNat (show (2 * (3 * t + 1) + 1 + 1 + 1) + 1 = 3 * (2 * t + 2) by lib_nat)
          rw [show -Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) = -(Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) + 1) + 1 by lib_int, h4]; lib_int) M
      rw [hZs, EisenPow.sign_ok Z _ hZ1 hQ1 (QuarticFamily.sq_eq Z _ hZ2)]

end InertPow3

#print axioms InertPow3.not_three_dvd
#print axioms InertPow3.castThree
#print axioms InertPow3.inert_div3
#print axioms InertPow3.inert_desc3
#print axioms InertPow3.one_mod3_pow
#print axioms InertPow3.ipow_two
#print axioms InertPow3.inert_pow3
