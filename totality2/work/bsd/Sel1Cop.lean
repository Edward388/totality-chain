/-
  bsd/Sel1Cop.lean — T39 goal G906a4-3d2f-5b (steps 5b1–5b3): coprime splitting of v² = u(u − d²)(u + d²).
  For s·u + t·d = 1 every common divisor of u and d², of u and d⁴, of u ∓ d² and u, or of e and f with
  u − d² = 2e, u + d² = 2f, divides 1; the common divisors of u − d² and u + d² divide 2.
    cop1, cop2, cop_sub, cop_add, cop_ef, cop_uef, cop_uYZ, cop_YZ   integer Bezout combinations
    nat_cop         an integer coprimality turns into the natural-number form of CoprimeSq
    sq_of_cop       X·Y = W², gcd(|X|, |Y|) = 1 ⇒ X = ±a²                                     (5b1)
    signs           X = ±a², Y = ±b², Z = ±c², kY = X − D, kZ = X + D (D ≥ 0), X·Y·Z = W² ≠ 0
                    ⇒ the signs are (+, +, +) or (−, −, +)                                      (5b3)
  Lean 4 core plus lib/Gcd, lib/IntRing and bsd/SqRes.
-/
import lib.Gcd
import lib.IntRing
import bsd.SqRes

namespace Sel1Cop
open LibGcd LibInt SqRes

theorem idv_eq {g a b : Int} (h : IDv g a) (e : a = b) : IDv g b := e ▸ h

/-- s·u + t·d = 1, g ∣ u, g ∣ d² ⇒ g ∣ 1 -/
theorem cop1 {s t u d g : Int} (hst : s * u + t * d = 1) (hu : IDv g u) (hD : IDv g (d * d)) : IDv g 1 :=
  idv_eq (idv_lin hu hD (s * s * u + 2 * s * t * d) (t * t)) (by
    calc (s * s * u + 2 * s * t * d) * u + t * t * (d * d) = (s * u + t * d) * (s * u + t * d) := by lib_int
      _ = 1 := by rw [hst]; rfl)

/-- s·u + t·d = 1, g ∣ u, g ∣ d⁴ ⇒ g ∣ 1 -/
theorem cop2 {s t u d g : Int} (hst : s * u + t * d = 1) (hu : IDv g u) (hD : IDv g ((d * d) * (d * d))) :
    IDv g 1 :=
  idv_eq (idv_lin hu hD (s * s * (s * s) * (u * u * u) + 4 * (s * s * s) * t * (u * u) * d
      + 6 * (s * s) * (t * t) * u * (d * d) + 4 * s * (t * t * t) * (d * d * d)) (t * t * (t * t))) (by
    calc (s * s * (s * s) * (u * u * u) + 4 * (s * s * s) * t * (u * u) * d
          + 6 * (s * s) * (t * t) * u * (d * d) + 4 * s * (t * t * t) * (d * d * d)) * u
          + t * t * (t * t) * ((d * d) * (d * d))
        = (s * u + t * d) * (s * u + t * d) * ((s * u + t * d) * (s * u + t * d)) := by lib_int
      _ = 1 * 1 * (1 * 1) := by rw [hst]
      _ = 1 := rfl)

theorem cop_sub {s t u d g : Int} (hst : s * u + t * d = 1) (h1 : IDv g u) (h2 : IDv g (u - d * d)) : IDv g 1 :=
  cop1 hst h1 (idv_eq (idv_lin h1 h2 1 (-1)) (by lib_int))

theorem cop_add {s t u d g : Int} (hst : s * u + t * d = 1) (h1 : IDv g u) (h2 : IDv g (u + d * d)) : IDv g 1 :=
  cop1 hst h1 (idv_eq (idv_lin h1 h2 (-1) 1) (by lib_int))

/-- the common divisors of u − d² and u + d² divide 2 -/
theorem cop_YZ {s t u d g : Int} (hst : s * u + t * d = 1) (h1 : IDv g (u - d * d)) (h2 : IDv g (u + d * d)) :
    IDv g 2 :=
  idv_eq (idv_lin h1 h2 (s * s * u + 2 * s * t * d - t * t) (s * s * u + 2 * s * t * d + t * t)) (by
    calc (s * s * u + 2 * s * t * d - t * t) * (u - d * d) + (s * s * u + 2 * s * t * d + t * t) * (u + d * d)
        = 2 * ((s * u + t * d) * (s * u + t * d)) := by lib_int
      _ = 2 * (1 * 1) := by rw [hst]
      _ = 2 := rfl)

/-- g ∣ u, g ∣ (u − d²)(u + d²) ⇒ g ∣ 1 -/
theorem cop_uYZ {s t u d g : Int} (hst : s * u + t * d = 1) (h1 : IDv g u)
    (h2 : IDv g ((u - d * d) * (u + d * d))) : IDv g 1 :=
  cop2 hst h1 (idv_eq (idv_lin h1 h2 u (-1)) (by lib_int))

theorem cancel2 {x y : Int} (h : 2 * x = 2 * y) : x = y := by
  have e : 2 * (x - y) = 0 := by
    calc 2 * (x - y) = 2 * x - 2 * y := by lib_int
      _ = 2 * y - 2 * y := by rw [h]
      _ = 0 := by lib_int
  cases int_noZD 2 (x - y) e with
  | inl e2 => exact Int.noConfusion (e2 : (2 : Int) = 0) (fun h => Nat.noConfusion h)
  | inr e0 =>
    calc x = (x - y) + y := by lib_int
      _ = 0 + y := by rw [show x - y = 0 from e0]
      _ = y := by lib_int

/-- u − d² = 2e, u + d² = 2f, g ∣ e, g ∣ f ⇒ g ∣ 1 -/
theorem cop_ef {s t u d e f g : Int} (hst : s * u + t * d = 1) (he : u - d * d = 2 * e) (hf : u + d * d = 2 * f)
    (h1 : IDv g e) (h2 : IDv g f) : IDv g 1 := by
  have hu : u = e + f := cancel2 (by
    calc 2 * u = (u - d * d) + (u + d * d) := by lib_int
      _ = 2 * e + 2 * f := by rw [he, hf]
      _ = 2 * (e + f) := by lib_int)
  have hd : d * d = f - e := cancel2 (by
    calc 2 * (d * d) = (u + d * d) - (u - d * d) := by lib_int
      _ = 2 * f - 2 * e := by rw [he, hf]
      _ = 2 * (f - e) := by lib_int)
  exact cop1 hst (idv_eq (idv_lin h1 h2 1 1) (by rw [hu]; lib_int)) (idv_eq (idv_lin h1 h2 (-1) 1) (by rw [hd]; lib_int))

/-- u − d² = 2e, u + d² = 2f, g ∣ u, g ∣ e·f ⇒ g ∣ 1 -/
theorem cop_uef {s t u d e f g : Int} (hst : s * u + t * d = 1) (he : u - d * d = 2 * e) (hf : u + d * d = 2 * f)
    (h1 : IDv g u) (h2 : IDv g (e * f)) : IDv g 1 :=
  cop2 hst h1 (idv_eq (idv_lin h1 h2 u (-4)) (by
    calc u * u + -4 * (e * f) = u * u - (2 * e) * (2 * f) := by lib_int
      _ = u * u - (u - d * d) * (u + d * d) := by rw [he, hf]
      _ = (d * d) * (d * d) := by lib_int))

/-! ## Natural-number form and squares -/

theorem nat_cop {X Y : Int} {x y : Nat} (hx : PM X x) (hy : PM Y y) (h : ∀ g, IDv g X → IDv g Y → IDv g 1) :
    ∀ e, e ∣ x → e ∣ y → e = 1 :=
  fun e h1 h2 => dvd_one' (idv_nat (m := e) (r := 1) (h _ (pm_dvd hx h1) (pm_dvd hy h2)))

/-- **5b1: X·Y = W², |X| and |Y| coprime ⇒ X = ±a²** -/
theorem sq_of_cop {X Y W : Int} (h : X * Y = W * W) (hc : ∀ g, IDv g X → IDv g Y → IDv g 1) :
    ∃ a : Nat, PM X (a * a) := by
  obtain ⟨x, hx⟩ := pm_exists X
  obtain ⟨y, hy⟩ := pm_exists Y
  obtain ⟨w, hw⟩ := pm_exists W
  obtain ⟨a, ha⟩ := CoprimeSq.coprime_sq x y w (nat_cop hx hy hc) (pm_nat_sq hx hy hw h)
  rw [ha] at hx
  exact ⟨a, hx⟩

/-! ## Signs -/

theorem sq_zero : ∀ w : Nat, w * w = 0 → w = 0
  | 0, _ => rfl
  | k + 1, h => Nat.noConfusion (h : Nat.succ ((k + 1) * k + k) = 0)

theorem w_zero {W : Int} {q : Nat} (e : W * W = -Int.ofNat q) : W = 0 := by
  obtain ⟨w, hw⟩ := pm_exists W
  have e1 := (pm_sq hw).symm.trans e
  have w0 := sq_zero w (neg_zero e1).1
  subst w0
  cases hw with
  | inl h => exact h
  | inr h => exact h

theorem x_ne {X Y Z W : Int} (h : X * (Y * Z) = W * W) (hW : W ≠ 0) (hX : X = 0) : False := by
  subst hX
  have e : W * W = 0 := h.symm.trans (by lib_int)
  cases int_noZD W W e with
  | inl e => exact hW e
  | inr e => exact hW e

/-- **5b3: the sign patterns of X·Y·Z = W² with kY = X − D, kZ = X + D, D ≥ 0** -/
theorem signs {X Y Z W D : Int} {a b c k m : Nat} (hX : PM X (a * a)) (hY : PM Y (b * b)) (hZ : PM Z (c * c))
    (hD : D = Int.ofNat m) (hk : Int.ofNat k * Y = X - D) (hk' : Int.ofNat k * Z = X + D)
    (h : X * (Y * Z) = W * W) (hW : W ≠ 0) :
    (X = Int.ofNat (a * a) ∧ Y = Int.ofNat (b * b) ∧ Z = Int.ofNat (c * c)) ∨
    (X = -Int.ofNat (a * a) ∧ Y = -Int.ofNat (b * b) ∧ Z = Int.ofNat (c * c)) := by
  subst hD
  cases hX with
  | inl eX =>
    cases hY with
    | inl eY =>
      cases hZ with
      | inl eZ => exact Or.inl ⟨eX, eY, eZ⟩
      | inr eZ =>
        subst eX; subst eY; subst eZ
        exact absurd (w_zero (q := a * a * (b * b * (c * c))) (h.symm.trans (by
          show Int.ofNat (a * a) * (Int.ofNat (b * b) * -Int.ofNat (c * c))
            = -(Int.ofNat (a * a) * (Int.ofNat (b * b) * Int.ofNat (c * c)))
          lib_int))) hW
    | inr eY =>
      cases hZ with
      | inl eZ =>
        subst eX; subst eY; subst eZ
        exact absurd (w_zero (q := a * a * (b * b * (c * c))) (h.symm.trans (by
          show Int.ofNat (a * a) * (-Int.ofNat (b * b) * Int.ofNat (c * c))
            = -(Int.ofNat (a * a) * (Int.ofNat (b * b) * Int.ofNat (c * c)))
          lib_int))) hW
      | inr eZ =>
        subst eX; subst eZ
        have e1 : Int.ofNat (a * a + m) = -Int.ofNat (k * (c * c)) := by
          calc Int.ofNat (a * a + m) = Int.ofNat (a * a) + Int.ofNat m := rfl
            _ = Int.ofNat k * -Int.ofNat (c * c) := hk'.symm
            _ = -(Int.ofNat k * Int.ofNat (c * c)) := by lib_int
        have a0 := (nat_add_zero (neg_zero e1).1).1
        exact (x_ne h hW (by show Int.ofNat (a * a) = Int.ofNat 0; rw [a0])).elim
  | inr eX =>
    cases hY with
    | inl eY =>
      cases hZ with
      | inl eZ =>
        subst eX; subst eY; subst eZ
        exact absurd (w_zero (q := a * a * (b * b * (c * c))) (h.symm.trans (by
          show -Int.ofNat (a * a) * (Int.ofNat (b * b) * Int.ofNat (c * c))
            = -(Int.ofNat (a * a) * (Int.ofNat (b * b) * Int.ofNat (c * c)))
          lib_int))) hW
      | inr eZ =>
        subst eX; subst eY
        have e1 : Int.ofNat (k * (b * b)) = -Int.ofNat (a * a + m) := by
          calc Int.ofNat (k * (b * b)) = Int.ofNat k * Int.ofNat (b * b) := rfl
            _ = -Int.ofNat (a * a) - Int.ofNat m := hk
            _ = -(Int.ofNat (a * a) + Int.ofNat m) := by lib_int
        have a0 := (nat_add_zero (neg_zero e1).2).1
        exact (x_ne h hW (by show -Int.ofNat (a * a) = -Int.ofNat 0; rw [a0])).elim
    | inr eY =>
      cases hZ with
      | inl eZ => exact Or.inr ⟨eX, eY, eZ⟩
      | inr eZ =>
        subst eX; subst eY; subst eZ
        exact absurd (w_zero (q := a * a * (b * b * (c * c))) (h.symm.trans (by
          show -Int.ofNat (a * a) * (-Int.ofNat (b * b) * -Int.ofNat (c * c))
            = -(Int.ofNat (a * a) * (Int.ofNat (b * b) * Int.ofNat (c * c)))
          lib_int))) hW

end Sel1Cop

#print axioms Sel1Cop.cop1
#print axioms Sel1Cop.cop2
#print axioms Sel1Cop.cop_sub
#print axioms Sel1Cop.cop_add
#print axioms Sel1Cop.cop_YZ
#print axioms Sel1Cop.cop_uYZ
#print axioms Sel1Cop.cancel2
#print axioms Sel1Cop.cop_ef
#print axioms Sel1Cop.cop_uef
#print axioms Sel1Cop.nat_cop
#print axioms Sel1Cop.sq_of_cop
#print axioms Sel1Cop.sq_zero
#print axioms Sel1Cop.w_zero
#print axioms Sel1Cop.x_ne
#print axioms Sel1Cop.signs
