/-
  lib/EvenTrace.lean — T46 shared library (G2473, for agent1 T48 (the rational 2-torsion of 49a, seen on coefficients)):
    le1_cases     r ≤ 1 ⇒ r = 0 ∨ r = 1
    sq_mod8       every integer is even or has square ≡ 1 mod 8
    even_trace    d ≡ 7 mod 8, p ≠ 2 prime, t² + d y² = 4p ⇒ t even
    aZ_even7      d = 7: aZ(p) is even for every split prime p ≠ 2, 7
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARat
import lib.NormAll

namespace LibEvenTrace
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARat LibRepRed

theorem le1_cases : ∀ r : Nat, r ≤ 1 → r = 0 ∨ r = 1
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | r + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero r)

theorem sq_mod8 (z : Int) : IDv 2 z ∨ ∃ A : Int, z * z = 8 * A + 1 := by
  obtain ⟨r, s, hr, hz⟩ := divZ 1 z
  cases le1_cases r hr with
  | inl h0 => exact Or.inl ⟨s, by rw [hz, h0]; show (0 : Int) + 2 * s = 2 * s; lib_int⟩
  | inr h1 =>
    right
    obtain ⟨r', u, hr', hs⟩ := divZ 1 s
    cases le1_cases r' hr' with
    | inl h0 =>
      refine ⟨u + 2 * (u * u), ?_⟩
      rw [hz, h1, hs, h0]
      show ((1 : Int) + 2 * (0 + 2 * u)) * (1 + 2 * (0 + 2 * u)) = _
      lib_int
    | inr h1' =>
      refine ⟨1 + 3 * u + 2 * (u * u), ?_⟩
      rw [hz, h1, hs, h1']
      show ((1 : Int) + 2 * (1 + 2 * u)) * (1 + 2 * (1 + 2 * u)) = _
      lib_int

theorem not_two_dvd_one : ¬ IDv (2 : Int) 1 := fun h => by
  have h' : 2 ∣ 1 := idv_natAbs (p := 2) h
  obtain ⟨c, hc⟩ := h'
  cases c with
  | zero => exact Nat.noConfusion hc
  | succ c =>
    have : 2 ≤ 1 := by rw [hc]; exact Nat.le_add_left 2 (2 * c)
    exact absurd this (by decide)

/-- **t is even.** -/
theorem even_trace (w : Nat) (t y : Int) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp2 : p ≠ 2)
    (h : t * t + ((8 * w + 7 : Nat) : Int) * (y * y) = 4 * (p : Int)) : IDv 2 t := by
  cases sq_mod8 t with
  | inl ht => exact ht
  | inr ht =>
    exfalso
    obtain ⟨A, hA⟩ := ht
    cases sq_mod8 y with
    | inl hy =>
      obtain ⟨b, hb⟩ := hy
      apply not_two_dvd_one
      refine ⟨2 * (p : Int) - 4 * A - 2 * ((8 * w + 7 : Nat) : Int) * (b * b), ?_⟩
      have e1 : (1 : Int) = t * t - 8 * A := by rw [hA]; lib_int
      rw [e1]
      have e2 : t * t = 4 * (p : Int) - ((8 * w + 7 : Nat) : Int) * (y * y) := by rw [← h]; lib_int
      rw [e2, hb]; lib_int
    | inr hy =>
      obtain ⟨B, hB⟩ := hy
      -- 4p = 8A + 1 + d (8B + 1) = 8 (A + d B + w + 1)
      have h4 : (4 : Int) * (p : Int) = 8 * (A + ((8 * w + 7 : Nat) : Int) * B + ((w : Nat) : Int) + 1) := by
        rw [← h, hA, hB]
        show (8 * A + 1) + ((8 * (w : Int) + 7)) * (8 * B + 1) = 8 * (A + (8 * (w : Int) + 7) * B + (w : Int) + 1)
        lib_int
      have h2 : IDv (2 : Int) (p : Int) := ⟨A + ((8 * w + 7 : Nat) : Int) * B + ((w : Nat) : Int) + 1, by
        have e8 : (8 : Int) * (A + ((8 * w + 7 : Nat) : Int) * B + ((w : Nat) : Int) + 1)
            = 4 * (2 * (A + ((8 * w + 7 : Nat) : Int) * B + ((w : Nat) : Int) + 1)) := by lib_int
        exact int_cancel (q := (4 : Int)) (by decide) (h4.trans e8)⟩
      cases hP 2 (idv_natAbs h2) with
      | inl e1 => exact absurd e1 (by decide)
      | inr e2 => exact hp2 e2.symm
where
  int_cancel {q a b : Int} (hq : q ≠ 0) (h : q * a = q * b) : a = b := LibAQn.int_cancel hq h

/-- **d = 7: aZ(p) is even for split p ≠ 2, 7.** -/
theorem aZ_even7 {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (x y : Int) (hxy : N 2 x y = (p : Int)) (hπ : Nrm 7 2 (x, y)) : IDv 2 (aZ 0 6 p) := by
  have t7 := LibNormAll.split3 LibNormAll.t7
  have hr := ramanujan 0 6 (by decide) t7.1 t7.2.1 t7.2.2 rfl hP hp1 hp7 x y hxy hπ
  exact even_trace 0 (aZ 0 6 p) y hP hp2 hr

end LibEvenTrace

#print axioms LibEvenTrace.sq_mod8
#print axioms LibEvenTrace.even_trace
#print axioms LibEvenTrace.aZ_even7

#print axioms LibEvenTrace.le1_cases
#print axioms LibEvenTrace.not_two_dvd_one
