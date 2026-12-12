/-
  bsd/Sel1.lean — T39 goal G906a4-3d2f-5b4: the 2-descent image of y² = x³ − x and the end of the descent for n = 1.
  A reduced point P = (u/d², v/d³) with v ≠ 0 has v² = u·(u − d²)·(u + d²) and s·u + t·d = 1.
    (A) u − d² odd: u, u − d², u + d² are pairwise coprime, each is ± a square (CoprimeSq), and by Sel1Cop.signs
        the signs are (+, +, +) (the trivial image) or (−, −, +) (the image of (0, 0)).
    (B) u − d² = 2e: u + d² = 2f with f = e + d², v = 2w, w² = u·e·f with u, e, f pairwise coprime, so they are
        ± squares with signs (+, +, +) (the image of (1, 0)) or (−, −, +) (the image of (−1, 0)).
  With NoPoint3.no_point3 and BoxN.box1 this proves that E₁ : y² = x³ − x has no reduced point with v ≠ 0.
    cop_symm, dvd_mul_left'', cop_mul, cop_of_mul, cop_of_mul', one_of_dvd2, half, sq_four, caseA, caseB,
    sel1, no_point_e1
  Lean 4 core plus bsd/Sel1Cop, bsd/NoPoint3, bsd/BoxN, bsd/TorsionImage.
-/
import bsd.Sel1Cop
import bsd.NoPoint3
import bsd.BoxN
import bsd.TorsionImage

namespace Sel1
open LibGcd LibInt LibBurnside SqRes Sel1Cop HalfDesc TorImage4

/-! ## Natural-number coprimality -/

theorem cop_symm {a b : Nat} (h : ∀ e, e ∣ a → e ∣ b → e = 1) : ∀ e, e ∣ b → e ∣ a → e = 1 :=
  fun e h1 h2 => h e h2 h1

theorem dvd_mul_left'' {e l : Nat} (k : Nat) (h : e ∣ l) : e ∣ k * l := by
  obtain ⟨c, hc⟩ := h
  exact ⟨k * c, by rw [hc]; lib_nat⟩

theorem cop_mul {m a z : Nat} (ha : ∀ e, e ∣ m → e ∣ a → e = 1) (hz : ∀ e, e ∣ m → e ∣ z → e = 1) :
    ∀ e, e ∣ m → e ∣ a * z → e = 1 :=
  fun e hm haz => hz e hm (gauss (m := e) (n := a) (r := z)
    (fun d hd1 hd2 => ha d (dvd_trans' hd1 hm) hd2) (by obtain ⟨c, hc⟩ := haz; exact ⟨c, by rw [← hc]; lib_nat⟩))

theorem cop_of_mul {a k l : Nat} (h : ∀ e, e ∣ a → e ∣ k * l → e = 1) : ∀ e, e ∣ a → e ∣ k → e = 1 :=
  fun e h1 h2 => h e h1 (dvd_mul_right' h2 l)

theorem cop_of_mul' {a k l : Nat} (h : ∀ e, e ∣ a → e ∣ k * l → e = 1) : ∀ e, e ∣ a → e ∣ l → e = 1 :=
  fun e h1 h2 => h e h1 (dvd_mul_left'' k h2)

/-- a divisor of 2 that divides an odd number is 1 -/
theorem one_of_dvd2 : ∀ (e k : Nat), e ∣ 2 → e ∣ 2 * k + 1 → e = 1
  | 0, _, ⟨c, hc⟩, _ => Nat.noConfusion (hc.trans (Nat.zero_mul c))
  | 1, _, _, _ => rfl
  | 2, k, _, ⟨c, hc⟩ => absurd hc (TorsionImage.odd_ne_even k c)
  | n + 3, _, h, _ =>
    absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (le_of_dvd' (Nat.zero_lt_succ 1) h)))
      (Nat.not_succ_le_zero n)

/-- Y = ±2k ⇒ Y = 2e with e = ±k -/
theorem half {Y : Int} {k : Nat} (h : PM Y (2 * k)) : ∃ e : Int, Y = 2 * e ∧ PM e k := by
  cases h with
  | inl h => exact ⟨Int.ofNat k, h, Or.inl rfl⟩
  | inr h =>
    refine ⟨-Int.ofNat k, h.trans ?_, Or.inr rfl⟩
    show -(Int.ofNat 2 * Int.ofNat k) = 2 * -Int.ofNat k
    lib_int

/-- 4m = n² ⇒ n = 2j, m = j² -/
theorem sq_four {n m : Nat} (h : 4 * m = n * n) : ∃ j, n = 2 * j ∧ m = j * j := by
  obtain ⟨j, hj⟩ := TorsionImage.parity n
  cases hj with
  | inl e =>
    subst e
    refine ⟨j, rfl, nat_cancel (n := 4) (Nat.zero_lt_succ 3) m (j * j) ?_⟩
    calc m * 4 = 4 * m := by lib_nat
      _ = 2 * j * (2 * j) := h
      _ = j * j * 4 := by lib_nat
  | inr e =>
    subst e
    exact absurd (calc 2 * (2 * (j * j + j)) + 1 = (2 * j + 1) * (2 * j + 1) := by lib_nat
        _ = 4 * m := h.symm
        _ = 2 * (2 * m) := by lib_nat) (TorsionImage.odd_ne_even _ _)

/-! ## The two cases -/

/-- **(A) u − d² odd: u = ±A², u − d² = ±B², u + d² = C² with the signs (+, +) or (−, −).** -/
theorem caseA (u D v s t : Int) (dn : Nat) (hD : D = Int.ofNat dn) (hst : s * u + t * D = 1)
    (hv : v * v = u * ((u - D * D) * (u + D * D))) (hv0 : v ≠ 0) (y k : Nat) (hy : PM (u - D * D) y)
    (hk : y = 2 * k + 1) :
    (∃ A B C : Nat, u = Int.ofNat (A * A) ∧ u - D * D = Int.ofNat (B * B) ∧ u + D * D = Int.ofNat (C * C)) ∨
    (∃ A B C : Nat, u = -Int.ofNat (A * A) ∧ u - D * D = -Int.ofNat (B * B) ∧ u + D * D = Int.ofNat (C * C)) := by
  obtain ⟨a, ha⟩ := pm_exists u
  obtain ⟨z, hz⟩ := pm_exists (u + D * D)
  obtain ⟨n, hn⟩ := pm_exists v
  have hyz := pm_mul hy hz
  have hn3 : a * (y * z) = n * n := pm_nat_sq ha hyz hn hv.symm
  have c_ayz := nat_cop ha hyz (fun _ h1 h2 => cop_uYZ hst h1 h2)
  have c_ay := nat_cop ha hy (fun _ h1 h2 => cop_sub hst h1 h2)
  have c_az := nat_cop ha hz (fun _ h1 h2 => cop_add hst h1 h2)
  have c_yz : ∀ e, e ∣ y → e ∣ z → e = 1 := fun e h1 h2 =>
    one_of_dvd2 e k (idv_nat (m := e) (r := 2) (cop_YZ hst (pm_dvd hy h1) (pm_dvd hz h2))) (by rw [hk] at h1; exact h1)
  obtain ⟨A, hA⟩ := CoprimeSq.coprime_sq a (y * z) n c_ayz hn3
  obtain ⟨B, hB⟩ := CoprimeSq.coprime_sq y (a * z) n (cop_mul (cop_symm c_ay) c_yz) (by rw [← hn3]; lib_nat)
  obtain ⟨C, hC⟩ := CoprimeSq.coprime_sq z (a * y) n (cop_mul (cop_symm c_az) (cop_symm c_yz)) (by rw [← hn3]; lib_nat)
  rw [hA] at ha
  rw [hB] at hy
  rw [hC] at hz
  cases signs (D := D * D) (k := 1) (m := dn * dn) ha hy hz (by subst hD; rfl)
      (by show (1 : Int) * (u - D * D) = u - D * D; lib_int)
      (by show (1 : Int) * (u + D * D) = u + D * D; lib_int) hv.symm hv0 with
  | inl h => exact Or.inl ⟨A, B, C, h⟩
  | inr h => exact Or.inr ⟨A, B, C, h⟩

/-- **(B) u − d² = 2e, u + d² = 2f: u = ±A², e = ±B², f = C² with the signs (+, +) or (−, −).** -/
theorem caseB (u D v s t : Int) (dn : Nat) (hD : D = Int.ofNat dn) (hst : s * u + t * D = 1)
    (hv : v * v = u * ((u - D * D) * (u + D * D))) (hv0 : v ≠ 0) (y k : Nat) (hy : PM (u - D * D) y)
    (hk : y = 2 * k) :
    ∃ e f : Int, u - D * D = 2 * e ∧ u + D * D = 2 * f ∧
      ((∃ A B C : Nat, u = Int.ofNat (A * A) ∧ e = Int.ofNat (B * B) ∧ f = Int.ofNat (C * C)) ∨
       (∃ A B C : Nat, u = -Int.ofNat (A * A) ∧ e = -Int.ofNat (B * B) ∧ f = Int.ofNat (C * C))) := by
  rw [hk] at hy
  obtain ⟨e, he, hek⟩ := half hy
  have hf : u + D * D = 2 * (e + D * D) := by
    calc u + D * D = (u - D * D) + 2 * (D * D) := by lib_int
      _ = 2 * e + 2 * (D * D) := by rw [he]
      _ = 2 * (e + D * D) := by lib_int
  obtain ⟨a, ha⟩ := pm_exists u
  obtain ⟨l, hl⟩ := pm_exists (e + D * D)
  obtain ⟨n, hn⟩ := pm_exists v
  have h4 : v * v = 2 * (2 * (u * (e * (e + D * D)))) := by
    rw [hv]
    calc u * ((u - D * D) * (u + D * D)) = u * ((2 * e) * (2 * (e + D * D))) := by rw [he, hf]
      _ = 2 * (2 * (u * (e * (e + D * D)))) := by lib_int
  have hpm := pm_mul ha (pm_mul hek hl)
  have hn4 : 4 * (a * (k * l)) = n * n :=
    pm_nat_sq (A := 4) (Or.inl rfl) hpm hn (by rw [h4]; lib_int)
  obtain ⟨j, hnj, hm⟩ := sq_four hn4
  have hW : u * (e * (e + D * D)) = Int.ofNat j * Int.ofNat j := by
    apply cancel2
    apply cancel2
    calc 2 * (2 * (u * (e * (e + D * D)))) = v * v := h4.symm
      _ = Int.ofNat (n * n) := pm_sq hn
      _ = Int.ofNat (2 * j * (2 * j)) := by rw [hnj]
      _ = 2 * (2 * (Int.ofNat j * Int.ofNat j)) := by
        show Int.ofNat 2 * Int.ofNat j * (Int.ofNat 2 * Int.ofNat j) = _
        lib_int
  have hW0 : Int.ofNat j ≠ 0 := fun h0 => by
    have j0 : j = 0 := Int.ofNat.inj h0
    subst j0
    rw [hnj] at hn
    cases hn with
    | inl h => exact hv0 h
    | inr h => exact hv0 h
  have c_akl := nat_cop ha (pm_mul hek hl) (fun _ h1 h2 => cop_uef hst he hf h1 h2)
  have c_kl := nat_cop hek hl (fun _ h1 h2 => cop_ef hst he hf h1 h2)
  have c_ak := cop_of_mul c_akl
  have c_al := cop_of_mul' c_akl
  obtain ⟨A, hA⟩ := CoprimeSq.coprime_sq a (k * l) j c_akl hm
  obtain ⟨B, hB⟩ := CoprimeSq.coprime_sq k (a * l) j (cop_mul (cop_symm c_ak) c_kl) (by rw [← hm]; lib_nat)
  obtain ⟨C, hC⟩ := CoprimeSq.coprime_sq l (a * k) j (cop_mul (cop_symm c_al) (cop_symm c_kl)) (by rw [← hm]; lib_nat)
  rw [hA] at ha
  rw [hB] at hek
  rw [hC] at hl
  refine ⟨e, e + D * D, he, hf, ?_⟩
  cases signs (D := D * D) (k := 2) (m := dn * dn) ha hek hl (by subst hD; rfl) he.symm hf.symm hW hW0 with
  | inl h => exact Or.inl ⟨A, B, C, h⟩
  | inr h => exact Or.inr ⟨A, B, C, h⟩

/-! ## The descent image for n = 1 -/

/-- **sel for n = 1: the image of every reduced point of E₁ is trivial or that of (0,0), (1,0), (−1,0).** -/
theorem sel1 (P : Pt) (hP : NT 1 P) : TrivImg 1 P ∨ Cls0 1 P ∨ ClsT 1 P ∨ ClsT (-1) P := by
  obtain ⟨_, ⟨s, t, hst⟩, hv, hv0⟩ := hP
  have hv' : P.v * P.v = P.u * ((P.u - Int.ofNat P.d * Int.ofNat P.d) * (P.u + Int.ofNat P.d * Int.ofNat P.d)) :=
    hv.trans (by lib_int)
  have hu0 : P.u ≠ 0 := fun h0 => x_ne hv'.symm hv0 h0
  obtain ⟨y, hy⟩ := pm_exists (P.u - Int.ofNat P.d * Int.ofNat P.d)
  obtain ⟨k, hk⟩ := TorsionImage.parity y
  cases hk with
  | inr hk =>
    cases caseA P.u (Int.ofNat P.d) P.v s t P.d rfl hst hv' hv0 y k hy hk with
    | inl h =>
      obtain ⟨A, B, C, h1, h2, h3⟩ := h
      refine Or.inl ⟨Int.ofNat A, Int.ofNat B, Int.ofNat C, h1.symm, ?_, ?_, ?_⟩
      · intro h0
        apply hu0
        rw [h1]
        show Int.ofNat A * Int.ofNat A = 0
        exact (congrArg (fun x => x * x) h0).trans rfl
      · show Int.ofNat (B * B) = Int.ofNat (A * A) - 1 * (Int.ofNat P.d * Int.ofNat P.d)
        rw [← h2, ← h1]
        lib_int
      · show Int.ofNat (C * C) = Int.ofNat (A * A) + 1 * (Int.ofNat P.d * Int.ofNat P.d)
        rw [← h3, ← h1]
        lib_int
    | inr h =>
      obtain ⟨A, B, C, h1, h2, h3⟩ := h
      refine Or.inr (Or.inl ⟨Int.ofNat A, Int.ofNat B, Int.ofNat C, ?_, ?_, ?_⟩)
      · show Int.ofNat (A * A) = -P.u
        rw [h1]
        lib_int
      · show Int.ofNat (B * B) = -1 * (P.u - 1 * (Int.ofNat P.d * Int.ofNat P.d))
        have e : -1 * (P.u - 1 * (Int.ofNat P.d * Int.ofNat P.d)) = -(P.u - Int.ofNat P.d * Int.ofNat P.d) := by
          lib_int
        rw [e, h2]
        lib_int
      · show Int.ofNat (C * C) = 1 * (P.u + 1 * (Int.ofNat P.d * Int.ofNat P.d))
        have e : 1 * (P.u + 1 * (Int.ofNat P.d * Int.ofNat P.d)) = P.u + Int.ofNat P.d * Int.ofNat P.d := by
          lib_int
        rw [e, h3]
  | inl hk =>
    obtain ⟨e, f, he, hf, h⟩ := caseB P.u (Int.ofNat P.d) P.v s t P.d rfl hst hv' hv0 y k hy hk
    cases h with
    | inl h =>
      obtain ⟨A, B, C, h1, h2, h3⟩ := h
      refine Or.inr (Or.inr (Or.inl ⟨Int.ofNat A, 2 * Int.ofNat B, 2 * Int.ofNat C, ?_, ?_, ?_⟩))
      · show Int.ofNat (A * A) = 1 * P.u
        rw [h1]
        lib_int
      · calc 2 * Int.ofNat B * (2 * Int.ofNat B) = 2 * (2 * Int.ofNat (B * B)) := by
              show 2 * Int.ofNat B * (2 * Int.ofNat B) = 2 * (2 * (Int.ofNat B * Int.ofNat B)); lib_int
          _ = 2 * (2 * e) := by rw [h2]
          _ = 2 * (P.u - Int.ofNat P.d * Int.ofNat P.d) := by rw [he]
          _ = 2 * (P.u - 1 * (Int.ofNat P.d * Int.ofNat P.d)) := by lib_int
      · calc 2 * Int.ofNat C * (2 * Int.ofNat C) = 2 * (2 * Int.ofNat (C * C)) := by
              show 2 * Int.ofNat C * (2 * Int.ofNat C) = 2 * (2 * (Int.ofNat C * Int.ofNat C)); lib_int
          _ = 2 * (2 * f) := by rw [h3]
          _ = 2 * (P.u + Int.ofNat P.d * Int.ofNat P.d) := by rw [hf]
          _ = 2 * 1 * (P.u + 1 * (Int.ofNat P.d * Int.ofNat P.d)) := by lib_int
    | inr h =>
      obtain ⟨A, B, C, h1, h2, h3⟩ := h
      refine Or.inr (Or.inr (Or.inr ⟨Int.ofNat A, 2 * Int.ofNat C, 2 * Int.ofNat B, ?_, ?_, ?_⟩))
      · show Int.ofNat (A * A) = -1 * P.u
        rw [h1]
        lib_int
      · calc 2 * Int.ofNat C * (2 * Int.ofNat C) = 2 * (2 * Int.ofNat (C * C)) := by
              show 2 * Int.ofNat C * (2 * Int.ofNat C) = 2 * (2 * (Int.ofNat C * Int.ofNat C)); lib_int
          _ = 2 * (2 * f) := by rw [h3]
          _ = 2 * (P.u + Int.ofNat P.d * Int.ofNat P.d) := by rw [hf]
          _ = 2 * (P.u - -1 * (Int.ofNat P.d * Int.ofNat P.d)) := by lib_int
      · calc 2 * Int.ofNat B * (2 * Int.ofNat B) = -(2 * (2 * -Int.ofNat (B * B))) := by
              show 2 * Int.ofNat B * (2 * Int.ofNat B) = -(2 * (2 * -(Int.ofNat B * Int.ofNat B))); lib_int
          _ = -(2 * (2 * e)) := by rw [h2]
          _ = -(2 * (P.u - Int.ofNat P.d * Int.ofNat P.d)) := by rw [he]
          _ = 2 * -1 * (P.u + -1 * (Int.ofNat P.d * Int.ofNat P.d)) := by lib_int

/-- **E₁ : y² = x³ − x has no reduced point with v ≠ 0.** -/
theorem no_point_e1 (P : Pt) : ¬ NT 1 P :=
  NoPoint3.no_point3 1 (fun h => Int.noConfusion h (fun h' => Nat.noConfusion h')) 8 1024 rfl (Nat.zero_lt_succ 7)
    ⟨0, IntOrd.intCone.nn_zero, rfl⟩ (Nat.le_refl 1024) sel1 BoxN.box1 P

end Sel1

#print axioms Sel1.cop_symm
#print axioms Sel1.dvd_mul_left''
#print axioms Sel1.cop_mul
#print axioms Sel1.cop_of_mul
#print axioms Sel1.cop_of_mul'
#print axioms Sel1.one_of_dvd2
#print axioms Sel1.half
#print axioms Sel1.sq_four
#print axioms Sel1.caseA
#print axioms Sel1.caseB
#print axioms Sel1.sel1
#print axioms Sel1.no_point_e1
