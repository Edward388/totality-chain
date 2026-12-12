/-
  bsd/Sel2C.lean — T39 goal G906a4-3d2f-5c3 (case B1): the 2-descent image of y² = x³ − 4x for u = 2a, a odd.
  Then d is odd, a ∓ d² = 2e, 2f with f − e = d² odd, and v² = 32·a·e·f. If e = 2e′ then v² = 64·a·e′·f, and if
  f = 2f′ then v² = 64·a·e·f′; in both cases the three factors are pairwise coprime, hence ± squares, and the sign
  patterns of a·e·f > 0 are (+,+,+) and (−,−,+). Two of the four cases are excluded by bsd/Sel2Mod8; the others are
  u = 2A², u − 2d² = 8B², u + 2d² = 4C²  and  u = −2A², u − 2d² = −4B², u + 2d² = 8C².
    d_odd2, half_e, sq64, sq3, odd_of_sq_add, caseB1
  Lean 4 core plus bsd/Sel2B.
-/
import bsd.Sel2B

namespace Sel2C
open LibGcd LibInt LibBurnside SqRes Sel1Cop Sel2Cop

/-- su + td = 1 with u = 2a forces d odd -/
theorem d_odd2 {s t u a : Int} {dn : Nat} (hst : s * u + t * Int.ofNat dn = 1) (hu : u = 2 * a) :
    ∃ j, dn = 2 * j + 1 := by
  obtain ⟨j, hj⟩ := TorsionImage.parity dn
  cases hj with
  | inr e => exact ⟨j, e⟩
  | inl e =>
    have h2 : IDv (Int.ofNat 2) (Int.ofNat 1) := ⟨s * a + t * Int.ofNat j, by
      calc Int.ofNat 1 = s * u + t * Int.ofNat dn := hst.symm
        _ = s * (2 * a) + t * (2 * Int.ofNat j) := by rw [hu, e] <;> rfl
        _ = Int.ofNat 2 * (s * a + t * Int.ofNat j) := by lib_int⟩
    have h21 : (2 : Nat) = 1 := dvd_one' (idv_nat (m := 2) (r := 1) h2)
    exact Nat.noConfusion (Nat.succ.inj h21)

/-- a odd, d odd ⇒ a − d² = 2e -/
theorem half_e {a D : Int} {k j : Nat} (ha : PM a (2 * k + 1)) (hD : D = 2 * Int.ofNat j + 1) :
    ∃ e : Int, a - D * D = 2 * e := by
  cases ha with
  | inl h =>
    refine ⟨Int.ofNat k - 2 * (Int.ofNat j * Int.ofNat j) - 2 * Int.ofNat j, ?_⟩
    rw [h, hD]
    show 2 * Int.ofNat k + 1 - (2 * Int.ofNat j + 1) * (2 * Int.ofNat j + 1) = _
    lib_int
  | inr h =>
    refine ⟨-Int.ofNat k - 2 * (Int.ofNat j * Int.ofNat j) - 2 * Int.ofNat j - 1, ?_⟩
    rw [h, hD]
    show -(2 * Int.ofNat k + 1) - (2 * Int.ofNat j + 1) * (2 * Int.ofNat j + 1) = _
    lib_int

/-- v² = 64·X·Y·Z, v ≠ 0 ⇒ |X||Y||Z| = i², i ≠ 0, X·Y·Z = i² -/
theorem sq64 {v X Y Z : Int} {x y z : Nat} (hx : PM X x) (hy : PM Y y) (hz : PM Z z)
    (h : v * v = 2 * (2 * (2 * (2 * (2 * (2 * (X * (Y * Z))))))) ) (hv0 : v ≠ 0) :
    ∃ i : Nat, x * (y * z) = i * i ∧ i ≠ 0 ∧ X * (Y * Z) = Int.ofNat i * Int.ofNat i := by
  obtain ⟨n, hn⟩ := pm_exists v
  have h64 : 64 * (x * (y * z)) = n * n :=
    pm_nat_sq (A := 64) (Or.inl rfl) (pm_mul hx (pm_mul hy hz)) hn (by rw [h]; lib_int)
  obtain ⟨j1, hn1, hm1⟩ := Sel1.sq_four (m := 4 * (4 * (x * (y * z)))) (n := n) (by rw [← h64]; lib_nat)
  obtain ⟨j2, hj1, hm2⟩ := Sel1.sq_four (m := 4 * (x * (y * z))) (n := j1) hm1
  obtain ⟨i, hj2, hm⟩ := Sel1.sq_four (m := x * (y * z)) (n := j2) hm2
  refine ⟨i, hm, fun e => hv0 ?_, ?_⟩
  · have n0 : n = 0 := by rw [hn1, hj1, hj2, e] <;> rfl
    rw [n0] at hn
    cases hn with
    | inl h => exact h
    | inr h => exact h.trans rfl
  · apply cancel2; apply cancel2; apply cancel2; apply cancel2; apply cancel2; apply cancel2
    calc 2 * (2 * (2 * (2 * (2 * (2 * (X * (Y * Z))))))) = v * v := h.symm
      _ = Int.ofNat (n * n) := pm_sq hn
      _ = Int.ofNat (2 * (2 * (2 * i)) * (2 * (2 * (2 * i)))) := by rw [hn1, hj1, hj2]
      _ = 2 * (2 * (2 * (2 * (2 * (2 * (Int.ofNat i * Int.ofNat i)))))) := by
        show Int.ofNat 2 * (Int.ofNat 2 * (Int.ofNat 2 * Int.ofNat i))
          * (Int.ofNat 2 * (Int.ofNat 2 * (Int.ofNat 2 * Int.ofNat i))) = _
        lib_int

/-- pairwise coprime X, Y, Z with |X||Y||Z| a square are ± squares -/
theorem sq3 {X Y Z : Int} {x y z i : Nat} (hx : PM X x) (hy : PM Y y) (hz : PM Z z)
    (cXY : ∀ g, IDv g X → IDv g Y → IDv g 1) (cXZ : ∀ g, IDv g X → IDv g Z → IDv g 1)
    (cYZ : ∀ g, IDv g Y → IDv g Z → IDv g 1) (cXYZ : ∀ g, IDv g X → IDv g (Y * Z) → IDv g 1)
    (h : x * (y * z) = i * i) : ∃ A B C : Nat, PM X (A * A) ∧ PM Y (B * B) ∧ PM Z (C * C) := by
  have c_ayz := nat_cop hx (pm_mul hy hz) cXYZ
  have c_ay := nat_cop hx hy cXY
  have c_az := nat_cop hx hz cXZ
  have c_yz := nat_cop hy hz cYZ
  obtain ⟨A, hA⟩ := CoprimeSq.coprime_sq x (y * z) i c_ayz h
  obtain ⟨B, hB⟩ := CoprimeSq.coprime_sq y (x * z) i (Sel1.cop_mul (Sel1.cop_symm c_ay) c_yz)
    (by rw [← h]; lib_nat)
  obtain ⟨C, hC⟩ := CoprimeSq.coprime_sq z (x * y) i (Sel1.cop_mul (Sel1.cop_symm c_az) (Sel1.cop_symm c_yz))
    (by rw [← h]; lib_nat)
  rw [hA] at hx
  rw [hB] at hy
  rw [hC] at hz
  exact ⟨A, B, C, hx, hy, hz⟩

/-- C² + odd = 2·B² ⇒ C odd -/
theorem odd_of_sq_add {C B k : Nat} (h : C * C + (2 * k + 1) = 2 * (B * B)) : LibMod.md 2 C = 1 := by
  obtain ⟨c, hc⟩ := TorsionImage.parity C
  cases hc with
  | inr e => exact (LibMod.md_unique (Nat.lt_succ_self 1) e).1
  | inl e =>
    subst e
    exact absurd (h.symm.trans (show 2 * c * (2 * c) + (2 * k + 1) = 2 * (2 * (c * c) + k) + 1 by lib_nat)).symm
      (TorsionImage.odd_ne_even _ _)

theorem idv_u2 {g a u : Int} (hu : u = 2 * a) (h : IDv g a) : IDv g u := by
  obtain ⟨k, hk⟩ := h
  exact ⟨2 * k, by rw [hu, hk]; lib_int⟩

/-- **(B1) u = 2a, a odd: the image is that of (2, 0)·… (ClsT 2) or (−2)-class (ClsT (−2)).** -/
theorem caseB1 (u D v s t a : Int) (dn k : Nat) (hD : D = Int.ofNat dn) (hst : s * u + t * D = 1) (hu : u = 2 * a)
    (ha : PM a (2 * k + 1)) (hv : v * v = u * ((u - 2 * (D * D)) * (u + 2 * (D * D)))) (hv0 : v ≠ 0) :
    (∃ A B C : Nat, u = 2 * Int.ofNat (A * A) ∧ u - 2 * (D * D) = 8 * Int.ofNat (B * B) ∧
      u + 2 * (D * D) = 4 * Int.ofNat (C * C)) ∨
    (∃ A B C : Nat, u = -(2 * Int.ofNat (A * A)) ∧ u - 2 * (D * D) = -(4 * Int.ofNat (B * B)) ∧
      u + 2 * (D * D) = 8 * Int.ofNat (C * C)) := by
  obtain ⟨j, hj⟩ := d_odd2 (dn := dn) (by rw [← hD]; exact hst) hu
  have hDj : D = 2 * Int.ofNat j + 1 := by rw [hD, hj] <;> rfl
  have hD2 : D * D = Int.ofNat (dn * dn) := by subst hD; rfl
  obtain ⟨e, he⟩ := half_e ha hDj
  obtain ⟨f, hfd⟩ : ∃ f : Int, f = e + D * D := ⟨_, rfl⟩
  have hf : a + D * D = 2 * f := by
    calc a + D * D = (a - D * D) + 2 * (D * D) := by lib_int
      _ = 2 * e + 2 * (D * D) := by rw [he]
      _ = 2 * f := by rw [hfd]; lib_int
  have hae : a = 2 * e + D * D := by rw [← he]; lib_int
  have haef : a = e + f := by rw [hfd, hae]; lib_int
  have hv32 : v * v = 2 * (2 * (2 * (2 * (2 * (a * (e * f)))))) := by
    rw [hv, hu]
    calc 2 * a * ((2 * a - 2 * (D * D)) * (2 * a + 2 * (D * D)))
        = 2 * a * ((2 * (a - D * D)) * (2 * (a + D * D))) := by lib_int
      _ = 2 * a * ((2 * (2 * e)) * (2 * (2 * f))) := by rw [he, hf]
      _ = 2 * (2 * (2 * (2 * (2 * (a * (e * f)))))) := by lib_int
  -- coprimality pieces: g ∣ u, g ∣ d²
  have gu : ∀ g, IDv g a → IDv g u := fun _ h => idv_u2 hu h
  obtain ⟨y, hy⟩ := pm_exists e
  obtain ⟨m, hm⟩ := TorsionImage.parity y
  cases hm with
  | inl ye =>
    -- e = 2e′
    rw [ye] at hy
    obtain ⟨e', he', hy'⟩ := Sel1.half hy
    obtain ⟨l, hl⟩ := pm_exists f
    obtain ⟨i, hmi, hi0, hprod⟩ := sq64 ha hy' hl (v := v) (by rw [hv32, he']; lib_int) hv0
    obtain ⟨A, B, C, hA, hB, hC⟩ := sq3 ha hy' hl
      (fun _ h1 h2 => cop1 hst (gu _ h1) (idv_eq (idv_lin h1 h2 1 (-4)) (by rw [hae, he']; lib_int)))
      (fun _ h1 h2 => cop1 hst (gu _ h1) (idv_eq (idv_lin h1 h2 (-1) 2) (by rw [hfd, hae]; lib_int)))
      (fun _ h1 h2 => cop1 hst (gu _ (idv_eq (idv_lin h1 h2 2 1) (by rw [hfd, hae, he']; lib_int)))
        (idv_eq (idv_lin h1 h2 (-2) 1) (by rw [hfd, he']; lib_int)))
      (fun _ h1 h2 => cop2 hst (gu _ h1) (idv_eq (idv_lin h1 h2 a (-8)) (by
          calc a * a + -8 * (e' * f) = a * a - 2 * (2 * e') * (2 * f) := by lib_int
            _ = a * a - 2 * e * (2 * f) := by rw [he']
            _ = a * a - (a - D * D) * (a + D * D) := by rw [he, hf]
            _ = D * D * (D * D) := by lib_int)))
      hmi
    have hP : 2 * (i * i) ≠ 0 := fun z => hi0 (Sel1Cop.sq_zero i (TorsionImage.half_cancel (i * i) 0 z))
    have hX : a * (e * f) = Int.ofNat (2 * (i * i)) := by
      rw [he', show a * (2 * e' * f) = 2 * (a * (e' * f)) by lib_int, hprod] <;> rfl
    have hYe : PM e (2 * (B * B)) := by rw [he']; exact Sel2B.two_pm hB
    cases signsG (D := D * D) (k := 2) (m := dn * dn) hA hYe hC hD2 he.symm hf.symm hX hP with
    | inl h =>
      obtain ⟨eX, eY, eZ⟩ := h
      refine Or.inl ⟨A, B, C, by rw [hu, eX], ?_, ?_⟩
      · calc u - 2 * (D * D) = 2 * (a - D * D) := by rw [hu]; lib_int
          _ = 2 * (2 * e) := by rw [he]
          _ = 2 * (2 * Int.ofNat (2 * (B * B))) := by rw [eY]
          _ = 8 * Int.ofNat (B * B) := by
            show 2 * (2 * (Int.ofNat 2 * Int.ofNat (B * B))) = _
            lib_int
      · calc u + 2 * (D * D) = 2 * (a + D * D) := by rw [hu]; lib_int
          _ = 2 * (2 * f) := by rw [hf]
          _ = 4 * Int.ofNat (C * C) := by rw [eZ]; lib_int
    | inr h =>
      obtain ⟨eX, eY, eZ⟩ := h
      -- a = −A², e = −2B², f = C²: d² = C² + 2B², A² + C² = 2B²
      have hA2 : A * A = 2 * k + 1 := (pm_unique ha hA).symm
      have e1 : dn * dn = C * C + 2 * (B * B) := Int.ofNat.inj (by
        calc Int.ofNat (dn * dn) = D * D := hD2.symm
          _ = f - e := by rw [hfd]; lib_int
          _ = Int.ofNat (C * C) - -Int.ofNat (2 * (B * B)) := by rw [eZ, eY]
          _ = Int.ofNat (C * C + 2 * (B * B)) := by
            show Int.ofNat (C * C) - -(Int.ofNat 2 * Int.ofNat (B * B))
              = Int.ofNat (C * C) + Int.ofNat 2 * Int.ofNat (B * B)
            lib_int)
      have e2 : A * A + C * C = 2 * (B * B) := Int.ofNat.inj (by
        calc Int.ofNat (A * A + C * C) = Int.ofNat (A * A) + Int.ofNat (C * C) := rfl
          _ = -a + f := by rw [eX, eZ]; lib_int
          _ = -e := by rw [haef]; lib_int
          _ = Int.ofNat (2 * (B * B)) := by rw [eY]; lib_int)
      have hCo : LibMod.md 2 C = 1 :=
        odd_of_sq_add (B := B) (k := k) (by rw [← hA2]; exact (Nat.add_comm _ _).trans e2)
      exact (Sel2Mod8.no_sol8 dn C B A e1 e2 hCo).elim
  | inr yo =>
    -- e odd ⇒ f = 2f′
    have hf2 : ∃ f' : Int, f = 2 * f' := by
      rw [yo] at hy
      cases hy with
      | inl h' =>
        refine ⟨Int.ofNat m + 2 * (Int.ofNat j * Int.ofNat j) + 2 * Int.ofNat j + 1, ?_⟩
        rw [hfd, h', hDj]
        show 2 * Int.ofNat m + 1 + (2 * Int.ofNat j + 1) * (2 * Int.ofNat j + 1) = _
        lib_int
      | inr h' =>
        refine ⟨-Int.ofNat m + 2 * (Int.ofNat j * Int.ofNat j) + 2 * Int.ofNat j, ?_⟩
        rw [hfd, h', hDj]
        show -(2 * Int.ofNat m + 1) + (2 * Int.ofNat j + 1) * (2 * Int.ofNat j + 1) = _
        lib_int
    obtain ⟨f', hf'⟩ := hf2
    obtain ⟨y2, hy2⟩ := pm_exists e
    obtain ⟨l, hl⟩ := pm_exists f'
    obtain ⟨i, hmi, hi0, hprod⟩ := sq64 ha hy2 hl (v := v) (by rw [hv32, hf']; lib_int) hv0
    obtain ⟨A, B, C, hA, hB, hC⟩ := sq3 ha hy2 hl
      (fun _ h1 h2 => cop1 hst (gu _ h1) (idv_eq (idv_lin h1 h2 1 (-2)) (by rw [hae]; lib_int)))
      (fun _ h1 h2 => cop1 hst (gu _ h1) (idv_eq (idv_lin h1 h2 (-1) 4) (by
          calc -1 * a + 4 * f' = 2 * (2 * f') - a := by lib_int
            _ = 2 * f - a := by rw [hf']
            _ = D * D := by rw [hfd, hae]; lib_int)))
      (fun _ h1 h2 => cop1 hst (gu _ (idv_eq (idv_lin h1 h2 1 2) (by rw [← hf', hfd, hae]; lib_int)))
        (idv_eq (idv_lin h1 h2 (-1) 2) (by rw [← hf', hfd]; lib_int)))
      (fun _ h1 h2 => cop2 hst (gu _ h1) (idv_eq (idv_lin h1 h2 a (-8)) (by
          calc a * a + -8 * (e * f') = a * a - 2 * e * (2 * (2 * f')) := by lib_int
            _ = a * a - 2 * e * (2 * f) := by rw [hf']
            _ = a * a - (a - D * D) * (a + D * D) := by rw [he, hf]
            _ = D * D * (D * D) := by lib_int)))
      hmi
    have hP : 2 * (i * i) ≠ 0 := fun z => hi0 (Sel1Cop.sq_zero i (TorsionImage.half_cancel (i * i) 0 z))
    have hX : a * (e * f) = Int.ofNat (2 * (i * i)) := by
      rw [hf', show a * (e * (2 * f')) = 2 * (a * (e * f')) by lib_int, hprod] <;> rfl
    have hZf : PM f (2 * (C * C)) := by rw [hf']; exact Sel2B.two_pm hC
    cases signsG (D := D * D) (k := 2) (m := dn * dn) hA hB hZf hD2 he.symm hf.symm hX hP with
    | inl h =>
      obtain ⟨eX, eY, eZ⟩ := h
      -- a = A², e = B², f = 2C²: A² = B² + 2C², d² + B² = 2C²
      have hA2 : A * A = 2 * k + 1 := (pm_unique ha hA).symm
      have e1 : A * A = B * B + 2 * (C * C) := Int.ofNat.inj (by
        calc Int.ofNat (A * A) = a := eX.symm
          _ = e + f := haef
          _ = Int.ofNat (B * B) + Int.ofNat (2 * (C * C)) := by rw [eY, eZ]
          _ = Int.ofNat (B * B + 2 * (C * C)) := rfl)
      have e2 : dn * dn + B * B = 2 * (C * C) := Int.ofNat.inj (by
        calc Int.ofNat (dn * dn + B * B) = D * D + Int.ofNat (B * B) := by rw [hD2] <;> rfl
          _ = f - e + e := by rw [hfd, eY]; lib_int
          _ = Int.ofNat (2 * (C * C)) := by rw [eZ]; lib_int)
      have hBo : LibMod.md 2 B = 1 := by
        obtain ⟨b, hb⟩ := TorsionImage.parity B
        cases hb with
        | inr e => exact (LibMod.md_unique (Nat.lt_succ_self 1) e).1
        | inl e =>
          subst e
          exact absurd (hA2.symm.trans (e1.trans (show 2 * b * (2 * b) + 2 * (C * C) = 2 * (2 * (b * b) + C * C) by lib_nat)))
            (TorsionImage.odd_ne_even _ _)
      exact (Sel2Mod8.no_sol8 A B C dn e1 e2 hBo).elim
    | inr h =>
      obtain ⟨eX, eY, eZ⟩ := h
      refine Or.inr ⟨A, B, C, ?_, ?_, ?_⟩
      · calc u = 2 * a := hu
          _ = 2 * -Int.ofNat (A * A) := by rw [eX]
          _ = -(2 * Int.ofNat (A * A)) := by lib_int
      · calc u - 2 * (D * D) = 2 * (a - D * D) := by rw [hu]; lib_int
          _ = 2 * (2 * e) := by rw [he]
          _ = 2 * (2 * -Int.ofNat (B * B)) := by rw [eY]
          _ = -(4 * Int.ofNat (B * B)) := by lib_int
      · calc u + 2 * (D * D) = 2 * (a + D * D) := by rw [hu]; lib_int
          _ = 2 * (2 * f) := by rw [hf]
          _ = 2 * (2 * Int.ofNat (2 * (C * C))) := by rw [eZ]
          _ = 8 * Int.ofNat (C * C) := by
            show 2 * (2 * (Int.ofNat 2 * Int.ofNat (C * C))) = _
            lib_int

end Sel2C

#print axioms Sel2C.d_odd2
#print axioms Sel2C.half_e
#print axioms Sel2C.sq64
#print axioms Sel2C.sq3
#print axioms Sel2C.odd_of_sq_add
#print axioms Sel2C.idv_u2
#print axioms Sel2C.caseB1
