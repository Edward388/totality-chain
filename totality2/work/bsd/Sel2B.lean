/-
  bsd/Sel2B.lean — T39 goal G906a4-3d2f-5c3 (case B2): the 2-descent image of y² = x³ − 4x for u = 4c.
  With su + td = 1 and u = 4c, d is odd; Y = 2c − d², Z = 2c + d² give u ∓ 2d² = 2Y, 2Z and v² = 16·c·Y·Z, so
  c·Y·Z is a square with c, Y, Z pairwise coprime, hence ± squares. The sign patterns of 2c·Y·Z > 0 are (+,+,+),
  excluded by bsd/Sel2Mod8 (Z = 2A² + d², Y + d² = 2A², d odd), and (−,−,+), which is the class of (0, 0):
  −u = 4A², −(u − 2d²) = 2B², u + 2d² = 2C².
    d_odd, cop_cY, cop_cZ, cop_YZ, cop_cYZ, two_pm, caseB2
  Lean 4 core plus bsd/Sel2, bsd/Sel2Cop, bsd/Sel2Mod8.
-/
import bsd.Sel2

namespace Sel2B
open LibGcd LibInt LibBurnside SqRes Sel1Cop Sel2Cop

/-- su + td = 1 with u = 4c forces d odd -/
theorem d_odd {s t u c : Int} {dn : Nat} (hst : s * u + t * Int.ofNat dn = 1) (hu : u = 4 * c) :
    ∃ j, dn = 2 * j + 1 := by
  obtain ⟨j, hj⟩ := TorsionImage.parity dn
  cases hj with
  | inr e => exact ⟨j, e⟩
  | inl e =>
    have h2 : IDv (Int.ofNat 2) (Int.ofNat 1) := ⟨2 * s * c + t * Int.ofNat j, by
      calc Int.ofNat 1 = s * u + t * Int.ofNat dn := hst.symm
        _ = s * (4 * c) + t * (2 * Int.ofNat j) := by rw [hu, e] <;> rfl
        _ = Int.ofNat 2 * (2 * s * c + t * Int.ofNat j) := by lib_int⟩
    have h21 : (2 : Nat) = 1 := dvd_one' (idv_nat (m := 2) (r := 1) h2)
    exact Nat.noConfusion (Nat.succ.inj h21)

theorem idv_u {g c u : Int} (hu : u = 4 * c) (h : IDv g c) : IDv g u := by
  obtain ⟨k, hk⟩ := h
  exact ⟨4 * k, by rw [hu, hk]; lib_int⟩

theorem cop_cY {s t u c D Y g : Int} (hst : s * u + t * D = 1) (hu : u = 4 * c) (hY : Y = 2 * c - D * D)
    (h1 : IDv g c) (h2 : IDv g Y) : IDv g 1 :=
  cop1 hst (idv_u hu h1) (idv_eq (idv_lin h1 h2 2 (-1)) (by rw [hY]; lib_int))

theorem cop_cZ {s t u c D Z g : Int} (hst : s * u + t * D = 1) (hu : u = 4 * c) (hZ : Z = 2 * c + D * D)
    (h1 : IDv g c) (h2 : IDv g Z) : IDv g 1 :=
  cop1 hst (idv_u hu h1) (idv_eq (idv_lin h1 h2 (-2) 1) (by rw [hZ]; lib_int))

theorem cop_YZ {s t u c D Y Z q g : Int} (hst : s * u + t * D = 1) (hu : u = 4 * c) (hY : Y = 2 * c - D * D)
    (hZ : Z = 2 * c + D * D) (hodd : 2 * q - Y = 1) (h1 : IDv g Y) (h2 : IDv g Z) : IDv g 1 := by
  have hgu : IDv g u := idv_eq (idv_lin h1 h2 1 1) (by rw [hY, hZ, hu]; lib_int)
  have hg2 : IDv g 2 := idv_eq (idv_lin hgu (idv_lin h2 h1 1 (-1)) (2 * (s * s * u) + 4 * s * t * D) (t * t)) (by
    calc (2 * (s * s * u) + 4 * s * t * D) * u + t * t * (1 * Z + -1 * Y)
        = 2 * ((s * u + t * D) * (s * u + t * D)) := by rw [hY, hZ]; lib_int
      _ = 2 * (1 * 1) := by rw [hst]
      _ = 2 := rfl)
  exact idv_eq (idv_lin hg2 h1 q (-1)) (by
    calc q * 2 + -1 * Y = 2 * q - Y := by lib_int
      _ = 1 := hodd)

theorem cop_cYZ {s t u c D Y Z g : Int} (hst : s * u + t * D = 1) (hu : u = 4 * c) (hY : Y = 2 * c - D * D)
    (hZ : Z = 2 * c + D * D) (h1 : IDv g c) (h2 : IDv g (Y * Z)) : IDv g 1 :=
  cop2 hst (idv_u hu h1) (idv_eq (idv_lin h1 h2 (4 * c) (-1)) (by rw [hY, hZ]; lib_int))

theorem two_pm {c : Int} {a : Nat} (h : PM c a) : PM (2 * c) (2 * a) := by
  cases h with
  | inl e => exact Or.inl (by rw [e] <;> rfl)
  | inr e => exact Or.inr (by
      rw [e]
      show 2 * -Int.ofNat a = -(Int.ofNat 2 * Int.ofNat a)
      lib_int)

/-- **(B2) u = 4c: the descent image is the class of (0, 0).** -/
theorem caseB2 (u D v s t c : Int) (dn : Nat) (hD : D = Int.ofNat dn) (hst : s * u + t * D = 1) (hu : u = 4 * c)
    (hv : v * v = u * ((u - 2 * (D * D)) * (u + 2 * (D * D)))) (hv0 : v ≠ 0) :
    ∃ A B C : Nat, u = -(4 * Int.ofNat (A * A)) ∧ u - 2 * (D * D) = -(2 * Int.ofNat (B * B)) ∧
      u + 2 * (D * D) = 2 * Int.ofNat (C * C) := by
  obtain ⟨j, hj⟩ := d_odd (dn := dn) (by rw [← hD]; exact hst) hu
  have hdo : LibMod.md 2 dn = 1 := (LibMod.md_unique (Nat.lt_succ_self 1) hj).1
  obtain ⟨Y, hYd⟩ : ∃ Y : Int, Y = 2 * c - D * D := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z : Int, Z = 2 * c + D * D := ⟨_, rfl⟩
  have hodd : 2 * (c - 2 * (Int.ofNat j * Int.ofNat j) - 2 * Int.ofNat j) - Y = 1 := by
    rw [hYd, hD, hj]
    show 2 * (c - 2 * (Int.ofNat j * Int.ofNat j) - 2 * Int.ofNat j)
      - (2 * c - (2 * Int.ofNat j + 1) * (2 * Int.ofNat j + 1)) = 1
    lib_int
  have h16 : v * v = 2 * (2 * (2 * (2 * (c * (Y * Z))))) := by rw [hv, hu, hYd, hZd]; lib_int
  obtain ⟨a, ha⟩ := pm_exists c
  obtain ⟨y, hy⟩ := pm_exists Y
  obtain ⟨z, hz⟩ := pm_exists Z
  obtain ⟨n, hn⟩ := pm_exists v
  have hyz := pm_mul hy hz
  have hn16 : 16 * (a * (y * z)) = n * n :=
    pm_nat_sq (A := 16) (Or.inl rfl) (pm_mul ha hyz) hn (by rw [h16]; lib_int)
  obtain ⟨j1, hn1, hm1⟩ := Sel1.sq_four (m := 4 * (a * (y * z))) (n := n) (by rw [← hn16]; lib_nat)
  obtain ⟨i, hj1, hm⟩ := Sel1.sq_four (m := a * (y * z)) (n := j1) hm1
  have hi0 : i ≠ 0 := fun e => hv0 (by
    have n0 : n = 0 := by rw [hn1, hj1, e] <;> rfl
    rw [n0] at hn
    cases hn with
    | inl h => exact h
    | inr h => exact h.trans rfl)
  have hcYZ : c * (Y * Z) = Int.ofNat i * Int.ofNat i := by
    apply cancel2; apply cancel2; apply cancel2; apply cancel2
    calc 2 * (2 * (2 * (2 * (c * (Y * Z))))) = v * v := h16.symm
      _ = Int.ofNat (n * n) := pm_sq hn
      _ = Int.ofNat (2 * (2 * i) * (2 * (2 * i))) := by rw [hn1, hj1]
      _ = 2 * (2 * (2 * (2 * (Int.ofNat i * Int.ofNat i)))) := by
        show Int.ofNat 2 * (Int.ofNat 2 * Int.ofNat i) * (Int.ofNat 2 * (Int.ofNat 2 * Int.ofNat i)) = _
        lib_int
  have c_ayz := nat_cop ha hyz (fun _ h1 h2 => cop_cYZ hst hu hYd hZd h1 h2)
  have c_ay := nat_cop ha hy (fun _ h1 h2 => cop_cY hst hu hYd h1 h2)
  have c_az := nat_cop ha hz (fun _ h1 h2 => cop_cZ hst hu hZd h1 h2)
  have c_yz := nat_cop hy hz (fun _ h1 h2 => cop_YZ hst hu hYd hZd hodd h1 h2)
  obtain ⟨A, hA⟩ := CoprimeSq.coprime_sq a (y * z) i c_ayz hm
  obtain ⟨B, hB⟩ := CoprimeSq.coprime_sq y (a * z) i (Sel1.cop_mul (Sel1.cop_symm c_ay) c_yz)
    (by rw [← hm]; lib_nat)
  obtain ⟨C, hC⟩ := CoprimeSq.coprime_sq z (a * y) i (Sel1.cop_mul (Sel1.cop_symm c_az) (Sel1.cop_symm c_yz))
    (by rw [← hm]; lib_nat)
  rw [hA] at ha
  rw [hB] at hy
  rw [hC] at hz
  have hP : 2 * (i * i) ≠ 0 := fun e => hi0 (Sel1Cop.sq_zero i (TorsionImage.half_cancel (i * i) 0 e))
  have hX : (2 * c) * (Y * Z) = Int.ofNat (2 * (i * i)) := by
    rw [show (2 * c) * (Y * Z) = 2 * (c * (Y * Z)) by lib_int, hcYZ] <;> rfl
  have hD2 : D * D = Int.ofNat (dn * dn) := by subst hD; rfl
  cases signsG (D := D * D) (k := 1) (m := dn * dn) (two_pm ha) hy hz hD2
      (by show (1 : Int) * Y = 2 * c - D * D; rw [hYd]; lib_int)
      (by show (1 : Int) * Z = 2 * c + D * D; rw [hZd]; lib_int) hX hP with
  | inl h =>
    obtain ⟨eX, eY, eZ⟩ := h
    have e1 : C * C = dn * dn + 2 * (A * A) := Int.ofNat.inj (by
      calc Int.ofNat (C * C) = Z := eZ.symm
        _ = D * D + 2 * c := by rw [hZd]; lib_int
        _ = Int.ofNat (dn * dn) + Int.ofNat (2 * (A * A)) := by rw [hD2, eX]
        _ = Int.ofNat (dn * dn + 2 * (A * A)) := rfl)
    have e2 : B * B + dn * dn = 2 * (A * A) := Int.ofNat.inj (by
      calc Int.ofNat (B * B + dn * dn) = Int.ofNat (B * B) + Int.ofNat (dn * dn) := rfl
        _ = Y + D * D := by rw [eY, hD2]
        _ = 2 * c := by rw [hYd]; lib_int
        _ = Int.ofNat (2 * (A * A)) := eX)
    exact (Sel2Mod8.no_sol8 C dn A B e1 e2 hdo).elim
  | inr h =>
    obtain ⟨eX, eY, eZ⟩ := h
    refine ⟨A, B, C, ?_, ?_, ?_⟩
    · calc u = 2 * (2 * c) := by rw [hu]; lib_int
        _ = 2 * -Int.ofNat (2 * (A * A)) := by rw [eX]
        _ = -(4 * Int.ofNat (A * A)) := by
          show 2 * -(Int.ofNat 2 * Int.ofNat (A * A)) = _
          lib_int
    · calc u - 2 * (D * D) = 2 * Y := by rw [hYd, hu]; lib_int
        _ = 2 * -Int.ofNat (B * B) := by rw [eY]
        _ = -(2 * Int.ofNat (B * B)) := by lib_int
    · calc u + 2 * (D * D) = 2 * Z := by rw [hZd, hu]; lib_int
        _ = 2 * Int.ofNat (C * C) := by rw [eZ]

end Sel2B

#print axioms Sel2B.d_odd
#print axioms Sel2B.idv_u
#print axioms Sel2B.cop_cY
#print axioms Sel2B.cop_cZ
#print axioms Sel2B.cop_YZ
#print axioms Sel2B.cop_cYZ
#print axioms Sel2B.two_pm
#print axioms Sel2B.caseB2
