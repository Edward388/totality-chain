/-
  lang/G4Mass11 — G4 (b), form side, at every odd prime p ≠ 11: **the Eisenstein relation of the two Brandt theta
  series and the congruence a(p) ≡ p + 1 (mod 5)** for a(n) = [q^n] η(z)²η(11z)², without a Sturm bound:
    eis_p     3 r₁(p) + 2 r_A(p) = (p + 1)(3 r₁(1) + 2 r_A(1))
    a_cong    a(p) = p + 1 + 5K.
  Inputs: row 1 of the Brandt matrix B(p) at N = 1 and N = 2 (lang/InertRow11.row1, lang/SplitRow11.row1_split), the two
  rows of B(2) at N = 1 and row 1 of B(2) at N = p (lang/Iso11T2z.row1, row2), and r₁ − r_A = 4a (Iso11T2z.e1a).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.HeckeOdd11
import lib.IntRing
import lib.Semi

namespace G4Mass11

open FTAChain ZMod YMChain FiniteRecChain BijCount
open Iso11T2z (a S1 SA)

variable (m : Nat)

/-- an odd prime p ≥ 3 does not divide 2. -/
theorem two_ne (K : Int) : ((2 : Nat) : Int) ≠ ((2 * m + 1 + 1 + 1 : Nat) : Int) * K := by
  cases K with
  | ofNat k =>
    cases k with
    | zero => exact fun h => Nat.noConfusion (Int.ofNat.inj h)
    | succ k => exact fun h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Int.ofNat.inj h)))
  | negSucc k => exact fun h => Int.noConfusion h

theorem strip (s P r : Int) (h : s + P * 0 = r) : s = r :=
  (show s = s + P * 0 by lib_int).trans h

/-- row 1 of B(p) at N = 1 and N = 2, with one k. -/
theorem row_12 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11 : md 10 (2 * m + 1 + 1 + 1) ≠ 0) :
    ∃ k : Int,
      S1 ((2 * m + 1 + 1 + 1) * 1) = k * S1 1 + (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 - k) * SA 1 ∧
      S1 ((2 * m + 1 + 1 + 1) * 2) = k * S1 2 + (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 - k) * SA 2 := by
  rcases Dich11.dichotomy (2 * m + 1 + 1 + 1) h11 with hres | hin
  · obtain ⟨x, y, hxy⟩ := Dich11.split_norm m hpr hres
    obtain ⟨r, e, hr, he, h0⟩ := SplitHecke11.root_of m hpr (fun e => h11 (by rw [e]; rfl)) (x, y) hxy
    obtain ⟨k1, r1⟩ := SplitRow11.row1_split m hpr r e hr he (x, y) hxy h0
    refine ⟨k1 + 2, ?_, ?_⟩
    · have q := (r1 1).trans (SplitHecke11.conv _ _ _ _)
      rw [ScaleRow11.d_zero m 1 _ (ScaleRow11.one_ne m)] at q
      exact strip _ _ _ q
    · have q := (r1 2).trans (SplitHecke11.conv _ _ _ _)
      rw [ScaleRow11.d_zero m 2 _ (two_ne m)] at q
      exact strip _ _ _ q
  · obtain ⟨k1, r1⟩ := InertRow11.row1 m hpr (HeckeOdd11.chi_inert m hpr h11 hin)
    refine ⟨k1, ?_, ?_⟩
    · have q := r1 1
      rw [ScaleRow11.d_zero m 1 _ (ScaleRow11.one_ne m)] at q
      exact strip _ _ _ q
    · have q := r1 2
      rw [ScaleRow11.d_zero m 2 _ (two_ne m)] at q
      exact strip _ _ _ q

/-- the rows of B(2) at N = 1: r₁(2) = r₁(1) + 2 r_A(1), r_A(2) = 3 r₁(1). -/
theorem t2_one : S1 2 = S1 1 + 2 * SA 1 ∧ SA 2 = 3 * S1 1 := by
  have t1 := Iso11T2z.row1 1
  have t2 := Iso11T2z.row2 1
  have y1 : sumK ZZ (Iso11T2v.Q 1 Iso11E1a.one) (box4 (24 * 1)) = 0 := Iso11T2z.Y1_odd 0
  have y2 : sumK ZZ (Iso11R2w.QvA 1 Iso11E1a.one) (box4 (240 * 1)) = 0 := Iso11T2z.YA_odd 0
  rw [y1] at t1
  rw [y2] at t2
  exact ⟨strip _ 2 _ t1, strip _ 2 _ t2⟩

/-- row 1 of B(2) at N = p (odd): r₁(2p) = r₁(p) + 2 r_A(p). -/
theorem t2_p : S1 (2 * (2 * m + 1 + 1 + 1)) = S1 (2 * m + 1 + 1 + 1) + 2 * SA (2 * m + 1 + 1 + 1) := by
  have t1 := Iso11T2z.row1 (2 * m + 1 + 1 + 1)
  have y1 : sumK ZZ (Iso11T2v.Q (2 * m + 1 + 1 + 1) Iso11E1a.one) (box4 (24 * (2 * m + 1 + 1 + 1))) = 0 :=
    Iso11T2z.Y1_odd (m + 1)
  rw [y1] at t1
  exact strip _ 2 _ t1

/-- the linear algebra of eis_p, on atoms. -/
theorem eis_core (X Y Z s1 t1 s2 t2 k P : Int) (h1 : X = k * s1 + (P + 1 - k) * t1)
    (h2 : Z = k * s2 + (P + 1 - k) * t2) (u1 : s2 = s1 + 2 * t1) (u2 : t2 = 3 * s1) (t3 : Z = X + 2 * Y) :
    3 * X + 2 * Y = (P + 1) * (3 * s1 + 2 * t1) := by
  calc 3 * X + 2 * Y = 2 * X + (X + 2 * Y) := by lib_int
    _ = 2 * X + Z := by rw [← t3]
    _ = 2 * (k * s1 + (P + 1 - k) * t1) + (k * s2 + (P + 1 - k) * t2) := by rw [h1, h2]
    _ = 2 * (k * s1 + (P + 1 - k) * t1) + (k * (s1 + 2 * t1) + (P + 1 - k) * (3 * s1)) := by rw [u1, u2]
    _ = (P + 1) * (3 * s1 + 2 * t1) := by lib_int

/-- **the Eisenstein relation at p.** -/
theorem eis_p (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11 : md 10 (2 * m + 1 + 1 + 1) ≠ 0) :
    3 * S1 (2 * m + 1 + 1 + 1) + 2 * SA (2 * m + 1 + 1 + 1)
      = (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (3 * S1 1 + 2 * SA 1) := by
  obtain ⟨k, h1, h2⟩ := row_12 m hpr h11
  obtain ⟨u1, u2⟩ := t2_one
  rw [InertHecke11.p_one m] at h1
  rw [show (2 * m + 1 + 1 + 1) * 2 = 2 * (2 * m + 1 + 1 + 1) by lib_nat] at h2
  exact eis_core _ _ _ _ _ _ _ k _ h1 h2 u1 u2 (t2_p m)

/-- the arithmetic of a_cong, on atoms. -/
theorem a_core (Y A t1 P : Int) (E : 3 * (Y + 4 * A) + 2 * Y = (P + 1) * (3 * (t1 + 4 * 1) + 2 * t1)) :
    A = P + 1 + 5 * (3 * ((P + 1) * t1 - Y) - 7 * (A - P - 1)) := by
  calc A = P + 1 + 5 * (3 * ((P + 1) * t1 - Y) - 7 * (A - P - 1))
        + 3 * ((3 * (Y + 4 * A) + 2 * Y) - (P + 1) * (3 * (t1 + 4 * 1) + 2 * t1)) := by lib_int
    _ = P + 1 + 5 * (3 * ((P + 1) * t1 - Y) - 7 * (A - P - 1))
        + 3 * ((P + 1) * (3 * (t1 + 4 * 1) + 2 * t1) - (P + 1) * (3 * (t1 + 4 * 1) + 2 * t1)) := by rw [E]
    _ = P + 1 + 5 * (3 * ((P + 1) * t1 - Y) - 7 * (A - P - 1)) := by lib_int

/-- **a(p) ≡ p + 1 (mod 5) at every odd prime p ≠ 11** (form side of G4 (b)). -/
theorem a_cong (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11 : md 10 (2 * m + 1 + 1 + 1) ≠ 0) :
    ∃ K : Int, a (2 * m + 1 + 1 + 1) = ((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + 5 * K := by
  have E := eis_p m hpr h11
  rw [Iso11T2z.e1a (2 * m + 1 + 1 + 1), Iso11T2z.e1a 1, InertHecke11.a_one] at E
  exact ⟨_, a_core _ _ _ _ E⟩

end G4Mass11

#print axioms G4Mass11.two_ne
#print axioms G4Mass11.strip
#print axioms G4Mass11.row_12
#print axioms G4Mass11.t2_one
#print axioms G4Mass11.t2_p
#print axioms G4Mass11.eis_core
#print axioms G4Mass11.eis_p
#print axioms G4Mass11.a_core
#print axioms G4Mass11.a_cong
