/-
  bsd/Sel2Cop.lean — T39 goal G906a4-3d2f-5c2: coprime splitting of v² = u(u − 2d²)(u + 2d²) (n = 2).
  For s·u + t·d = 1 every common divisor of u and u ∓ 2d² divides 2, of u − 2d² and u + 2d² divides 4, and of
  u and (u − 2d²)(u + 2d²) divides 4 (integer Bezout combinations). A divisor of 4 that divides an odd number is 1.
  signsG: the sign patterns of Sel1Cop.signs when X·Y·Z is any positive number (2·square in the even cases).
    cop2a, cop2b, cop2YZ, cop2uYZ, one_of_dvd4, signsG
  Lean 4 core plus bsd/Sel1 (and its imports: bsd/Sel1Cop, lib/ModN).
-/
import bsd.Sel1Cop
import bsd.Sel1

namespace Sel2Cop
open LibGcd LibInt LibBurnside SqRes Sel1Cop

/-- g ∣ u, g ∣ u − 2d² ⇒ g ∣ 2 -/
theorem cop2a {s t u d g : Int} (hst : s * u + t * d = 1) (h1 : IDv g u) (h2 : IDv g (u - 2 * (d * d))) :
    IDv g 2 :=
  idv_eq (idv_lin h1 h2 (2 * (s * s * u) + 4 * s * t * d + t * t) (-(t * t))) (by
    calc (2 * (s * s * u) + 4 * s * t * d + t * t) * u + -(t * t) * (u - 2 * (d * d))
        = 2 * ((s * u + t * d) * (s * u + t * d)) := by lib_int
      _ = 2 * (1 * 1) := by rw [hst]
      _ = 2 := rfl)

/-- g ∣ u, g ∣ u + 2d² ⇒ g ∣ 2 -/
theorem cop2b {s t u d g : Int} (hst : s * u + t * d = 1) (h1 : IDv g u) (h2 : IDv g (u + 2 * (d * d))) :
    IDv g 2 :=
  idv_eq (idv_lin h1 h2 (2 * (s * s * u) + 4 * s * t * d - t * t) (t * t)) (by
    calc (2 * (s * s * u) + 4 * s * t * d - t * t) * u + t * t * (u + 2 * (d * d))
        = 2 * ((s * u + t * d) * (s * u + t * d)) := by lib_int
      _ = 2 * (1 * 1) := by rw [hst]
      _ = 2 := rfl)

/-- the common divisors of u − 2d² and u + 2d² divide 4 -/
theorem cop2YZ {s t u d g : Int} (hst : s * u + t * d = 1) (h1 : IDv g (u - 2 * (d * d)))
    (h2 : IDv g (u + 2 * (d * d))) : IDv g 4 :=
  idv_eq (idv_lin h1 h2 (2 * (s * s * u) + 4 * s * t * d - t * t) (2 * (s * s * u) + 4 * s * t * d + t * t)) (by
    calc (2 * (s * s * u) + 4 * s * t * d - t * t) * (u - 2 * (d * d))
          + (2 * (s * s * u) + 4 * s * t * d + t * t) * (u + 2 * (d * d))
        = 4 * ((s * u + t * d) * (s * u + t * d)) := by lib_int
      _ = 4 * (1 * 1) := by rw [hst]
      _ = 4 := rfl)

/-- g ∣ u, g ∣ (u − 2d²)(u + 2d²) ⇒ g ∣ 4 -/
theorem cop2uYZ {s t u d g : Int} (hst : s * u + t * d = 1) (h1 : IDv g u)
    (h2 : IDv g ((u - 2 * (d * d)) * (u + 2 * (d * d)))) : IDv g 4 := by
  have hD : IDv g (4 * ((d * d) * (d * d))) := idv_eq (idv_lin h1 h2 u (-1)) (by lib_int)
  exact idv_eq (idv_lin h1 hD (4 * (s * s * (s * s) * (u * u * u) + 4 * (s * s * s) * t * (u * u) * d
      + 6 * (s * s) * (t * t) * u * (d * d) + 4 * s * (t * t * t) * (d * d * d))) (t * t * (t * t))) (by
    calc 4 * (s * s * (s * s) * (u * u * u) + 4 * (s * s * s) * t * (u * u) * d
          + 6 * (s * s) * (t * t) * u * (d * d) + 4 * s * (t * t * t) * (d * d * d)) * u
          + t * t * (t * t) * (4 * ((d * d) * (d * d)))
        = 4 * ((s * u + t * d) * (s * u + t * d) * ((s * u + t * d) * (s * u + t * d))) := by lib_int
      _ = 4 * (1 * 1 * (1 * 1)) := by rw [hst]
      _ = 4 := rfl)

/-- a divisor of 4 that divides an odd number is 1 -/
theorem one_of_dvd4 : ∀ (e k : Nat), e ∣ 4 → e ∣ 2 * k + 1 → e = 1
  | 0, _, ⟨c, hc⟩, _ => Nat.noConfusion (hc.trans (Nat.zero_mul c))
  | 1, _, _, _ => rfl
  | 2, k, _, ⟨c, hc⟩ => absurd hc (TorsionImage.odd_ne_even k c)
  | 3, _, h, _ => Nat.noConfusion ((LibMod.md_zero_of_dvd (Nat.succ_pos 2) h).symm.trans (rfl : LibMod.md 3 4 = 1))
  | 4, k, _, ⟨c, hc⟩ => absurd (hc.trans (show 4 * c = 2 * (2 * c) by lib_nat)) (TorsionImage.odd_ne_even k (2 * c))
  | n + 5, _, h, _ =>
    absurd (le_of_dvd' (Nat.zero_lt_succ 3) h) (fun h' => Nat.not_succ_le_self 4
      (Nat.le_trans (Nat.le_add_left 5 n) h'))

/-- **the sign patterns of X·Y·Z = P > 0 with kY = X − D, kZ = X + D, D ≥ 0 (Sel1Cop.signs for any |X|, |Y|, |Z|)** -/
theorem signsG {X Y Z D : Int} {x y z k m P : Nat} (hX : PM X x) (hY : PM Y y) (hZ : PM Z z)
    (hD : D = Int.ofNat m) (hk : Int.ofNat k * Y = X - D) (hk' : Int.ofNat k * Z = X + D)
    (h : X * (Y * Z) = Int.ofNat P) (hP : P ≠ 0) :
    (X = Int.ofNat (x) ∧ Y = Int.ofNat (y) ∧ Z = Int.ofNat (z)) ∨
    (X = -Int.ofNat (x) ∧ Y = -Int.ofNat (y) ∧ Z = Int.ofNat (z)) := by
  subst hD
  cases hX with
  | inl eX =>
    cases hY with
    | inl eY =>
      cases hZ with
      | inl eZ => exact Or.inl ⟨eX, eY, eZ⟩
      | inr eZ =>
        subst eX; subst eY; subst eZ
        exact absurd (neg_zero (h.symm.trans (by
          show Int.ofNat (x) * (Int.ofNat (y) * -Int.ofNat (z))
            = -(Int.ofNat (x) * (Int.ofNat (y) * Int.ofNat (z)))
          lib_int))).1 hP
    | inr eY =>
      cases hZ with
      | inl eZ =>
        subst eX; subst eY; subst eZ
        exact absurd (neg_zero (h.symm.trans (by
          show Int.ofNat (x) * (-Int.ofNat (y) * Int.ofNat (z))
            = -(Int.ofNat (x) * (Int.ofNat (y) * Int.ofNat (z)))
          lib_int))).1 hP
      | inr eZ =>
        subst eX; subst eZ
        have e1 : Int.ofNat (x + m) = -Int.ofNat (k * (z)) := by
          calc Int.ofNat (x + m) = Int.ofNat (x) + Int.ofNat m := rfl
            _ = Int.ofNat k * -Int.ofNat (z) := hk'.symm
            _ = -(Int.ofNat k * Int.ofNat (z)) := by lib_int
        have a0 := (nat_add_zero (neg_zero e1).1).1
        rw [a0] at h
        exact (hP (Int.ofNat.inj (h.symm.trans (by lib_int)))).elim
  | inr eX =>
    cases hY with
    | inl eY =>
      cases hZ with
      | inl eZ =>
        subst eX; subst eY; subst eZ
        exact absurd (neg_zero (h.symm.trans (by
          show -Int.ofNat (x) * (Int.ofNat (y) * Int.ofNat (z))
            = -(Int.ofNat (x) * (Int.ofNat (y) * Int.ofNat (z)))
          lib_int))).1 hP
      | inr eZ =>
        subst eX; subst eY
        have e1 : Int.ofNat (k * (y)) = -Int.ofNat (x + m) := by
          calc Int.ofNat (k * (y)) = Int.ofNat k * Int.ofNat (y) := rfl
            _ = -Int.ofNat (x) - Int.ofNat m := hk
            _ = -(Int.ofNat (x) + Int.ofNat m) := by lib_int
        have a0 := (nat_add_zero (neg_zero e1).2).1
        rw [a0] at h
        exact (hP (Int.ofNat.inj (h.symm.trans (by lib_int)))).elim
    | inr eY =>
      cases hZ with
      | inl eZ => exact Or.inr ⟨eX, eY, eZ⟩
      | inr eZ =>
        subst eX; subst eY; subst eZ
        exact absurd (neg_zero (h.symm.trans (by
          show -Int.ofNat (x) * (-Int.ofNat (y) * -Int.ofNat (z))
            = -(Int.ofNat (x) * (Int.ofNat (y) * Int.ofNat (z)))
          lib_int))).1 hP


end Sel2Cop

#print axioms Sel2Cop.cop2a
#print axioms Sel2Cop.cop2b
#print axioms Sel2Cop.cop2YZ
#print axioms Sel2Cop.cop2uYZ
#print axioms Sel2Cop.one_of_dvd4
#print axioms Sel2Cop.signsG
