/-
  lang/SW1Conic2 — T51 / G4 (b1) at all n, (sw1b (iii)) completed: **V(ν) = −1 for a non-square ν**, hence
  Σ_y χ(y² − e) = −1 for every e ≠ 0 (with SW1Conic.scale and JacobClass.square_of).
    pm         χ(e) = 1 or −1 for e ≠ 0;
    at_res     χ(e) = 1  ⇒ V(e) = −1 (e = t², V(t² · 1) = V(1) = −1);
    at_nonres  χ(e) = −1 ⇒ V(e) = V(ν) (e ν⁻¹ = t², e = t² ν);
    pointwise  2 V(e) = A δ₀(e) + (V(ν) − 1) − (1 + V(ν)) χ(e), A = 2(p − 1) + 1 − V(ν);
    nonres     summing with SW1Conic.total, SW1Conic.ones, Σ χ = 0: (p − 1)(1 + V(ν)) = 0.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.SW1Conic
import lang.JacobClass

namespace SW1Conic2

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum SW1Conic

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

theorem pm (x : Zp (2 * m + 1 + 1)) (hx : x ≠ (𝔽).zero) : chi m x = 1 ∨ chi m x = -1 := by
  by_cases h : Frobenius.pw (𝔽) x (m + 1) = (𝔽).one
  · exact Or.inl (chi_one_of m x hx h)
  · exact Or.inr (chi_neg_of m x hx h)

theorem at_res (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (e : Zp (2 * m + 1 + 1))
    (he : chi m e = 1) : V m e = -1 := by
  match JacobClass.square_of m hpr e he with
  | ⟨t, ht, htt⟩ =>
    rw [← htt, show (𝔽).mul t t = (𝔽).mul ((𝔽).mul t t) (𝔽).one by lib_ring, scale m hpr t ht,
      show (𝔽).one = (𝔽).mul (𝔽).one (𝔽).one by lib_ring]
    exact at_sq m hpr (𝔽).one (fun h => ne_pm m h.symm)

theorem chi_iv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ν : Zp (2 * m + 1 + 1))
    (hν0 : ν ≠ (𝔽).zero) (hν : chi m ν = -1) : chi m (iv m ν) = -1 := by
  have h1 : chi m (iv m ν) * chi m ν = 1 := by
    rw [← chi_mul m hpr, iv_mul_self m hpr ν hν0]
    exact chi_one m
  rw [hν] at h1
  calc chi m (iv m ν) = -(chi m (iv m ν) * -1) := by lib_int
    _ = -1 := by rw [h1]; all_goals rfl

theorem at_nonres (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ν : Zp (2 * m + 1 + 1))
    (hν0 : ν ≠ (𝔽).zero) (hν : chi m ν = -1) (e : Zp (2 * m + 1 + 1)) (he : chi m e = -1) : V m e = V m ν := by
  have hc : chi m ((𝔽).mul e (iv m ν)) = 1 := by
    rw [chi_mul m hpr, he, chi_iv m hpr ν hν0 hν]; all_goals rfl
  match JacobClass.square_of m hpr _ hc with
  | ⟨t, ht, htt⟩ =>
    have hiv := iv_mul_self m hpr ν hν0
    have e1 : e = (𝔽).mul ((𝔽).mul t t) ν := by
      rw [htt, (𝔽).mul_assoc, hiv]
      exact ((𝔽).mul_comm _ _).trans ((𝔽).one_mul e) |>.symm
    rw [e1]
    exact scale m hpr t ht ν

theorem pointwise (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ν : Zp (2 * m + 1 + 1))
    (hν0 : ν ≠ (𝔽).zero) (hν : chi m ν = -1) (e : Zp (2 * m + 1 + 1)) :
    LibInt.intR.mul 2 (V m e)
      = LibInt.intR.add (LibInt.intR.add
          (LibInt.intR.mul (2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) + 1 - V m ν) (delta LibInt.intR e (𝔽).zero))
          (LibInt.intR.mul (V m ν - 1) 1))
        (LibInt.intR.mul (-1 - V m ν) (chi m e)) := by
  by_cases h0 : e = (𝔽).zero
  · rw [h0, at_zero m hpr, chi_zero]
    show 2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1)
      = (2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) + 1 - V m ν) * (if (𝔽).zero = (𝔽).zero then 1 else 0) + (V m ν - 1) * 1 + (-1 - V m ν) * 0
    rw [ite_pos' _ _ rfl]
    lib_int
  · show 2 * V m e
      = (2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) + 1 - V m ν) * (if e = (𝔽).zero then 1 else 0) + (V m ν - 1) * 1 + (-1 - V m ν) * chi m e
    rw [ite_neg' _ _ h0]
    cases pm m e h0 with
    | inl h1 =>
      rw [h1, at_res m hpr e h1]
      lib_int
    | inr h1 =>
      rw [h1, at_nonres m hpr ν hν0 hν e h1]
      lib_int

/-- **V(ν) = −1 for a non-square ν.** -/
theorem nonres (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ν : Zp (2 * m + 1 + 1))
    (hν0 : ν ≠ (𝔽).zero) (hν : chi m ν = -1) : V m ν = -1 := by
  have key : sumK LibInt.intR (fun e => LibInt.intR.mul 2 (V m e)) (L m) = 0 := by
    rw [← mul_sumK, total m hpr]
    rfl
  have h := (sumK_ext LibInt.intR _ _ (pointwise m hpr ν hν0 hν) (L m)).symm.trans key
  rw [sumK_add, sumK_add, ← mul_sumK, ← mul_sumK, ← mul_sumK] at h
  have hd : sumK LibInt.intR (fun y => delta LibInt.intR y (𝔽).zero) (L m) = 1 :=
    CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (𝔽).zero
  have ho : sumK LibInt.intR (fun _ => (1 : Int)) (L m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) := ones m _
  have hz : sumK LibInt.intR (chi m) (L m) = 0 := chi_sum m hpr
  rw [hd, ho, hz] at h
  have h' : (2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) + 1 - V m ν) * 1 + (V m ν - 1) * ((2 * m + 1 + 1 + 1 : Nat) : Int)
      + (-1 - V m ν) * 0 = 0 := h
  have hP : ((2 * m + 1 + 1 + 1 : Nat) : Int) = ((2 * m + 1 + 1 : Nat) : Int) + 1 := rfl
  rw [hP] at h'
  have h2 : LibInt.intR.mul ((2 * m + 1 + 1 : Nat) : Int) (1 + V m ν) = LibInt.intR.zero := by
    show ((2 * m + 1 + 1 : Nat) : Int) * (1 + V m ν) = 0
    rw [← h']
    lib_int
  cases LibInt.int_noZD _ _ h2 with
  | inl hq =>
    have hq' : Int.ofNat (2 * m + 1 + 1) = Int.ofNat 0 := hq
    exact absurd (Int.ofNat.inj hq') (fun h => Nat.noConfusion h)
  | inr h3 =>
    have h3' : 1 + V m ν = 0 := h3
    calc V m ν = (1 + V m ν) + -1 := by lib_int
      _ = -1 := by rw [h3']; all_goals rfl

end SW1Conic2

#print axioms SW1Conic2.pm
#print axioms SW1Conic2.at_res
#print axioms SW1Conic2.chi_iv
#print axioms SW1Conic2.at_nonres
#print axioms SW1Conic2.pointwise
#print axioms SW1Conic2.nonres
