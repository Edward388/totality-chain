/-
  lang/FinCubicNorm — T43, cycle 115: every sextic twist over any 𝔽_q with q ≡ 1 (mod 3): ψ(D) ≡ χ(D) (mod 3) and
  ψ(D)² + 3B² = 4q.

  ψ(D) = Σ_x χ(x³ + D), g a primitive root, A_i = ψ(g^i):
    psi_mod3        ψ(D) = χ(D) + 3T                                   (cube_sum_ff with G(y) = χ(y + D))
    rels            A₀ − A₁ + A₂ = 0,  A₀² + A₁² + A₂² = 6q              (as in FinCubicExact)
    class_sq        D ≠ 0 ⇒ ψ(D)² ∈ {A₀², A₁², A₂²}                       (D = g^i t³, psi_sq_const)
    norm_twist      D ≠ 0 ⇒ ∃ B, ψ(D)² + 3B² = 4q                         (3A_i² + (A_j ± 2A_k)² = 12q, A_i ≡ χ(g^i) mod 3)
  So the Frobenius trace of every curve y² = x³ + D over 𝔽_q is the trace of an Eisenstein integer of norm q, and
  ψ(D)² ≤ 4q (Hasse's bound for the whole sextic family over every such field).

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.FinCubicExact
import lang.EveryPrime3

namespace FinCubicNorm

open FTAChain YMChain FiniteRecChain FinField FinConic FinMoment FinCubic FinDLog OrdMul LibInt

variable {R : Type} [DecidableEq R] (F : FF R)

theorem psi_mod3 (N : Nat) (hN : 2 * F.h = 3 * N) (a : R) : ∃ T : Int, psi F a = chi F a + 3 * T := by
  match FinCyclic.primitive_root_ff F with
  | ⟨g, hg⟩ =>
    refine ⟨CubicSign.sumR (fun k => chi F (F.K.add (FinCubicTrace.cb F (Frobenius.pw F.K g k)) a)) N, ?_⟩
    have h := FinCubicTrace.cube_sum_ff F g hg N hN (fun y => chi F (F.K.add y a))
    show sumK Z (fun x => chi F (F.K.add (cube F x) a)) F.els = _
    rw [show (fun x => chi F (F.K.add (cube F x) a)) = (fun x => chi F (F.K.add (FinCubicTrace.cb F x) a)) from rfl, h,
      F.K.zero_add]

theorem rels (N : Nat) (hN : 2 * F.h = 3 * N) (g : R) (hg : Ord F.K g (2 * F.h)) :
    psi F F.K.one + -1 * psi F g + psi F (F.K.mul g g) = 0 ∧
    psi F F.K.one * psi F F.K.one + psi F g * psi F g + psi F (F.K.mul g g) * psi F (F.K.mul g g) = 6 * PP F := by
  have hN0 : N ≠ 0 := fun e => by
    rw [e] at hN
    have := FinCyclic.h_pos F
    have h2 : 2 * 1 ≤ 2 * F.h := Nat.mul_le_mul_left 2 this
    rw [hN] at h2; exact Nat.not_succ_le_zero 1 h2
  match FinCyclic.split_pow_ff F 1 0 ⟨N, by rw [hN]; lib_nat⟩ with
  | ⟨w, hw3', hw1'⟩ =>
    have hw1 : w ≠ F.K.one := fun e => hw1' (by rw [e]; exact TwoPower.pwone F.K _)
    have hw3 : cube F w = F.K.one := by
      rw [← hw3']; show _ = F.K.mul (F.K.mul (F.K.mul F.K.one w) w) w; unfold cube; lib_ring
    have hg0 : g ≠ F.K.zero := FinDLog.g_ne_zero F g hg
    have hP : PP F = 3 * Int.ofNat N + 1 := by
      show Int.ofNat (2 * F.h + 1) = _
      rw [hN]; rfl
    have hpw : pows F g (2 * F.h) = pows F g (3 * N) := congrArg (pows F g) hN
    have M := moment_c F w hw1 hw3
    rw [sum_split_ff F Z g hg _ F.comp, hpw,
      FinCubicTrace.group3_ff F g hg0 (fun a => psi F a * psi F a) (fun a t ht => psi_sq_const F a t ht) N,
      FinCubicExact.psi_zero F] at M
    have T := twisted F
    rw [sum_split_ff F Z g hg _ F.comp, hpw,
      FinCubicTrace.group3_ff F g hg0 (fun a => chi F a * psi F a) (fun a t ht => chi_psi_const F a t ht) N,
      chi_zero, FinConic.chi_one F, FinCubicExact.chi_g F g hg, FinCubicExact.chi_gg F g hg0] at T
    constructor
    · apply FinCubicExact.cancel_N N hN0
      rw [show Int.ofNat N * 0 = 0 by lib_int, ← T]
      show _ = 0 * psi F F.K.zero + _
      lib_int
    · apply FinCubicExact.cancel_N N hN0
      have : Int.ofNat N * (6 * PP F) = 2 * PP F * (PP F + -1) := by rw [hP]; lib_int
      rw [this, ← M]
      show Int.ofNat N * _ = (0 * 0 : Int) + Int.ofNat N * _
      lib_int

theorem class_sq (g : R) (hg : Ord F.K g (2 * F.h)) (D : R) (hD : D ≠ F.K.zero) :
    psi F D * psi F D = psi F F.K.one * psi F F.K.one ∨ psi F D * psi F D = psi F g * psi F g ∨
      psi F D * psi F D = psi F (F.K.mul g g) * psi F (F.K.mul g g) := by
  have hg0 := FinDLog.g_ne_zero F g hg
  match mem_pows F g D _ (every_unit_ff F g hg D hD) with
  | ⟨k, _, hk⟩ =>
    have step : ∀ i j, k = 3 * j + i → psi F D * psi F D = psi F (Frobenius.pw F.K g i) * psi F (Frobenius.pw F.K g i) := by
      intro i j e
      rw [hk, e, FinCubicTrace.pw_split_ff F g j i]
      exact psi_sq_const F _ _ (pw_ne_zero F g hg0 j)
    cases EveryPrime3.nat_mod3 k with
    | inl h => match h with
      | ⟨j, hj⟩ => exact Or.inl ((step 0 j hj).trans (by rfl))
    | inr h =>
      cases h with
      | inl h => match h with
        | ⟨j, hj⟩ => exact Or.inr (Or.inl ((step 1 j hj).trans (by rw [show Frobenius.pw F.K g 1 = g from F.K.one_mul g])))
      | inr h => match h with
        | ⟨j, hj⟩ =>
          exact Or.inr (Or.inr ((step 2 j hj).trans (by
            rw [show Frobenius.pw F.K g 2 = F.K.mul g g by show F.K.mul (F.K.mul F.K.one g) g = _; rw [F.K.one_mul]])))

theorem norm3 (X B A0 A2 P : Int)
    (key : A0 * A0 + A0 * A2 + A2 * A2 = 3 * P) (hX : 3 * (X * X + 3 * (B * B)) = 4 * (A0 * A0 + A0 * A2 + A2 * A2)) :
    X * X + 3 * (B * B) = 4 * P := by
  apply FinCubicExact.cancel_N 3 (fun e => Nat.noConfusion e)
  show (3 : Int) * _ = 3 * _
  rw [hX, key]; lib_int

theorem norm_twist (N : Nat) (hN : 2 * F.h = 3 * N) (D : R) (hD : D ≠ F.K.zero) :
    ∃ B : Int, psi F D * psi F D + 3 * (B * B) = 4 * PP F := by
  match FinCyclic.primitive_root_ff F with
  | ⟨g, hg⟩ =>
    have hg0 := FinDLog.g_ne_zero F g hg
    have hcl := class_sq F g hg D hD
    match rels F N hN g hg, psi_mod3 F N hN F.K.one, psi_mod3 F N hN (F.K.mul g g) with
    | ⟨S1, S2⟩, ⟨T0, h0⟩, ⟨T2, h2⟩ =>
      rw [FinConic.chi_one F] at h0
      rw [FinCubicExact.chi_gg F g hg0] at h2
      have h1 : psi F g = psi F F.K.one + psi F (F.K.mul g g) := by
        calc psi F g = psi F g + (psi F F.K.one + -1 * psi F g + psi F (F.K.mul g g)) := by rw [S1]; lib_int
          _ = _ := by lib_int
      rw [h1] at S2 hcl
      generalize psi F D = X at hcl ⊢
      generalize psi F F.K.one = A0 at h0 S2 hcl
      generalize psi F (F.K.mul g g) = A2 at h2 S2 hcl
      have key : A0 * A0 + A0 * A2 + A2 * A2 = 3 * PP F := by
        apply FinPrimary.two_cancel
        rw [show 2 * (3 * PP F) = 6 * PP F by lib_int, ← S2]; lib_int
      cases hcl with
      | inl e =>
        exact ⟨1 + T0 + 2 * T2, norm3 X _ A0 A2 (PP F) key (by rw [e, h0, h2]; lib_int)⟩
      | inr e =>
        cases e with
        | inl e => exact ⟨T0 - T2, norm3 X _ A0 A2 (PP F) key (by rw [e, h0, h2]; lib_int)⟩
        | inr e => exact ⟨1 + 2 * T0 + T2, norm3 X _ A0 A2 (PP F) key (by rw [e, h0, h2]; lib_int)⟩

end FinCubicNorm

#print axioms FinCubicNorm.psi_mod3
#print axioms FinCubicNorm.rels
#print axioms FinCubicNorm.class_sq
#print axioms FinCubicNorm.norm3
#print axioms FinCubicNorm.norm_twist
