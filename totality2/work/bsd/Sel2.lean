/-
  bsd/Sel2.lean — T39 goal G906a4-3d2f-5c3 (first part): the 2-descent image of y² = x³ − 4x for u odd.
  A reduced point P = (u/d², v/d³) with v ≠ 0 has v² = u·(u − 2d²)·(u + 2d²) and s·u + t·d = 1.
    (A) u odd: u, u − 2d², u + 2d² are pairwise coprime (bsd/Sel2Cop), so each is ± a square (CoprimeSq), and by
        Sel1Cop.signs the signs are (+, +, +) or (−, −, +). The second pattern gives B² = A² + 2d², C² + A² = 2d²
        with A odd, which bsd/Sel2Mod8 excludes; so u, u − 2d², u + 2d² are squares (the trivial image).
    idv_pm, odd_of_pm, odd_sq_root, caseA2
  Lean 4 core plus bsd/Sel2Cop, bsd/Sel2Mod8.
-/
import bsd.Sel2Cop
import bsd.Sel2Mod8

namespace Sel2
open LibGcd LibInt LibBurnside SqRes Sel1Cop Sel2Cop

/-- p ∣ A, A = ±a ⇒ p ∣ a -/
theorem idv_pm {A p : Int} {a : Nat} (ha : PM A a) (h : IDv p A) : IDv p (Int.ofNat a) := by
  obtain ⟨c, hc⟩ := h
  cases ha with
  | inl e => exact ⟨c, e.symm.trans hc⟩
  | inr e =>
    refine ⟨-c, ?_⟩
    calc Int.ofNat a = -A := by rw [e]; lib_int
      _ = -(p * c) := by rw [hc]
      _ = p * -c := by lib_int

/-- u = ±a with a odd and Y = u − 2D², Y = ±y ⇒ y is odd -/
theorem odd_of_pm {u D Y : Int} {a k y : Nat} (ha : PM u a) (hk : a = 2 * k + 1) (hY : Y = u - 2 * (D * D))
    (hy : PM Y y) : ∃ j, y = 2 * j + 1 := by
  obtain ⟨j, hj⟩ := TorsionImage.parity y
  cases hj with
  | inr e => exact ⟨j, e⟩
  | inl e =>
    have h2 : IDv (Int.ofNat 2) Y := pm_dvd hy ⟨j, e⟩
    have h2u : IDv (Int.ofNat 2) u :=
      idv_eq (idv_lin h2 (⟨D * D, rfl⟩ : IDv (Int.ofNat 2) (2 * (D * D))) 1 1) (by rw [hY]; lib_int)
    obtain ⟨c, hc⟩ := idv_nat (m := 2) (r := a) (idv_pm ha h2u)
    exact absurd (hk.symm.trans hc) (TorsionImage.odd_ne_even k c)

/-- A² odd ⇒ A ≡ 1 (mod 2) -/
theorem odd_sq_root {A k : Nat} (h : A * A = 2 * k + 1) : LibMod.md 2 A = 1 := by
  obtain ⟨j, hj⟩ := TorsionImage.parity A
  cases hj with
  | inr e => exact (LibMod.md_unique (Nat.lt_succ_self 1) e).1
  | inl e =>
    subst e
    exact absurd (h.symm.trans (show 2 * j * (2 * j) = 2 * (2 * (j * j)) by lib_nat))
      (TorsionImage.odd_ne_even k _)

/-- **(A) u odd: u, u − 2d², u + 2d² are squares.** -/
theorem caseA2 (u D v s t : Int) (dn : Nat) (hD : D = Int.ofNat dn) (hst : s * u + t * D = 1)
    (hv : v * v = u * ((u - 2 * (D * D)) * (u + 2 * (D * D)))) (hv0 : v ≠ 0) (a k : Nat) (ha : PM u a)
    (hk : a = 2 * k + 1) :
    ∃ A B C : Nat, u = Int.ofNat (A * A) ∧ u - 2 * (D * D) = Int.ofNat (B * B) ∧
      u + 2 * (D * D) = Int.ofNat (C * C) := by
  obtain ⟨y, hy⟩ := pm_exists (u - 2 * (D * D))
  obtain ⟨z, hz⟩ := pm_exists (u + 2 * (D * D))
  obtain ⟨n, hn⟩ := pm_exists v
  obtain ⟨ky, hky⟩ := odd_of_pm ha hk rfl hy
  have hyz := pm_mul hy hz
  have hn3 : a * (y * z) = n * n := pm_nat_sq ha hyz hn hv.symm
  have ha1 : ∀ e, e ∣ a → e ∣ 2 * k + 1 := fun e h1 => by rw [hk] at h1; exact h1
  have c_ayz : ∀ e, e ∣ a → e ∣ y * z → e = 1 := fun e h1 h2 =>
    one_of_dvd4 e k (idv_nat (m := e) (r := 4) (cop2uYZ hst (pm_dvd ha h1) (pm_dvd hyz h2))) (ha1 e h1)
  have c_ay : ∀ e, e ∣ a → e ∣ y → e = 1 := fun e h1 h2 =>
    Sel1.one_of_dvd2 e k (idv_nat (m := e) (r := 2) (cop2a hst (pm_dvd ha h1) (pm_dvd hy h2))) (ha1 e h1)
  have c_az : ∀ e, e ∣ a → e ∣ z → e = 1 := fun e h1 h2 =>
    Sel1.one_of_dvd2 e k (idv_nat (m := e) (r := 2) (cop2b hst (pm_dvd ha h1) (pm_dvd hz h2))) (ha1 e h1)
  have c_yz : ∀ e, e ∣ y → e ∣ z → e = 1 := fun e h1 h2 =>
    one_of_dvd4 e ky (idv_nat (m := e) (r := 4) (cop2YZ hst (pm_dvd hy h1) (pm_dvd hz h2)))
      (by rw [hky] at h1; exact h1)
  obtain ⟨A, hA⟩ := CoprimeSq.coprime_sq a (y * z) n c_ayz hn3
  obtain ⟨B, hB⟩ := CoprimeSq.coprime_sq y (a * z) n (Sel1.cop_mul (Sel1.cop_symm c_ay) c_yz)
    (by rw [← hn3]; lib_nat)
  obtain ⟨C, hC⟩ := CoprimeSq.coprime_sq z (a * y) n (Sel1.cop_mul (Sel1.cop_symm c_az) (Sel1.cop_symm c_yz))
    (by rw [← hn3]; lib_nat)
  have hAo : LibMod.md 2 A = 1 := odd_sq_root (hA.symm.trans hk)
  rw [hA] at ha
  rw [hB] at hy
  rw [hC] at hz
  cases signs (D := 2 * (D * D)) (k := 1) (m := 2 * (dn * dn)) ha hy hz (by subst hD; rfl)
      (by show (1 : Int) * (u - 2 * (D * D)) = u - 2 * (D * D); lib_int)
      (by show (1 : Int) * (u + 2 * (D * D)) = u + 2 * (D * D); lib_int) hv.symm hv0 with
  | inl h => exact ⟨A, B, C, h⟩
  | inr h =>
    obtain ⟨h1, h2, h3⟩ := h
    have e1 : B * B = A * A + 2 * (dn * dn) := Int.ofNat.inj (by
      calc Int.ofNat (B * B) = -(u - 2 * (D * D)) := by rw [h2]; lib_int
        _ = -u + 2 * (D * D) := by lib_int
        _ = Int.ofNat (A * A) + 2 * (D * D) := by rw [h1]; lib_int
        _ = Int.ofNat (A * A + 2 * (dn * dn)) := by subst hD; rfl)
    have e2 : C * C + A * A = 2 * (dn * dn) := Int.ofNat.inj (by
      calc Int.ofNat (C * C + A * A) = Int.ofNat (C * C) + Int.ofNat (A * A) := rfl
        _ = (u + 2 * (D * D)) + -(-Int.ofNat (A * A)) := by rw [h3]; lib_int
        _ = (u + 2 * (D * D)) + -u := by rw [h1]
        _ = 2 * (D * D) := by lib_int
        _ = Int.ofNat (2 * (dn * dn)) := by subst hD; rfl)
    exact (Sel2Mod8.no_sol8 B A dn C e1 e2 hAo).elim

end Sel2

#print axioms Sel2.idv_pm
#print axioms Sel2.odd_of_pm
#print axioms Sel2.odd_sq_root
#print axioms Sel2.caseA2
