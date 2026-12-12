/-
  bsd/Sel2D.lean — T39 goal G906a4-3d2f-5c4: E_2 : y² = x³ − 4x has no rational point with y ≠ 0.
  sel2: the 2-descent image of every reduced point is trivial (u odd, bsd/Sel2), the class of (0,0) (u ≡ 0 mod 4,
  bsd/Sel2B), or that of (2,0) or (−2,0) (u ≡ 2 mod 4, bsd/Sel2C). With the descent bsd/NoPoint3 and the empty box
  bsd/Box2 (μ ≤ 2621440) no reduced point with v ≠ 0 exists.
    sq_of, sel2, no_point_e2
  Lean 4 core plus bsd/Sel2C, bsd/Box2, bsd/NoPoint3.
-/
import bsd.Sel2C
import bsd.Box2
import bsd.NoPoint3

namespace Sel2D
open LibGcd LibInt SqRes Sel1Cop HalfDesc TorImage4

theorem sq_of (k : Int) (A : Nat) : (k * Int.ofNat A) * (k * Int.ofNat A) = k * k * Int.ofNat (A * A) := by
  show (k * Int.ofNat A) * (k * Int.ofNat A) = k * k * (Int.ofNat A * Int.ofNat A)
  lib_int

/-- **sel for n = 2.** -/
theorem sel2 (P : Pt) (hP : NT 2 P) : TrivImg 2 P ∨ Cls0 2 P ∨ ClsT 2 P ∨ ClsT (-2) P := by
  obtain ⟨_, ⟨s, t, hst⟩, hv, hv0⟩ := hP
  have hv' : P.v * P.v = P.u * ((P.u - 2 * (Int.ofNat P.d * Int.ofNat P.d)) *
      (P.u + 2 * (Int.ofNat P.d * Int.ofNat P.d))) := hv.trans (by lib_int)
  have hu0 : P.u ≠ 0 := fun h0 => x_ne hv'.symm hv0 h0
  obtain ⟨a, ha⟩ := pm_exists P.u
  obtain ⟨k, hk⟩ := TorsionImage.parity a
  cases hk with
  | inr hk =>
    obtain ⟨A, B, C, h1, h2, h3⟩ := Sel2.caseA2 P.u (Int.ofNat P.d) P.v s t P.d rfl hst hv' hv0 a k ha hk
    refine Or.inl ⟨Int.ofNat A, Int.ofNat B, Int.ofNat C, h1.symm, fun h0 => hu0 ?_, ?_, ?_⟩
    · rw [h1]
      show Int.ofNat A * Int.ofNat A = 0
      rw [h0] <;> rfl
    · show Int.ofNat (B * B) = Int.ofNat (A * A) - 2 * (Int.ofNat P.d * Int.ofNat P.d)
      rw [← h1]; exact h2.symm
    · show Int.ofNat (C * C) = Int.ofNat (A * A) + 2 * (Int.ofNat P.d * Int.ofNat P.d)
      rw [← h1]; exact h3.symm
  | inl hk =>
    rw [hk] at ha
    obtain ⟨c, hc, hck⟩ := Sel1.half ha
    obtain ⟨m, hm⟩ := TorsionImage.parity k
    cases hm with
    | inr hm =>
      rw [hm] at hck
      cases Sel2C.caseB1 P.u (Int.ofNat P.d) P.v s t c P.d m rfl hst hc hck hv' hv0 with
      | inl h =>
        obtain ⟨A, B, C, h1, h2, h3⟩ := h
        refine Or.inr (Or.inr (Or.inl ⟨2 * Int.ofNat A, 4 * Int.ofNat B, 4 * Int.ofNat C, ?_, ?_, ?_⟩))
        · rw [sq_of, h1]; lib_int
        · rw [sq_of, h2]; lib_int
        · rw [sq_of, h3]; lib_int
      | inr h =>
        obtain ⟨A, B, C, h1, h2, h3⟩ := h
        refine Or.inr (Or.inr (Or.inr ⟨2 * Int.ofNat A, 4 * Int.ofNat C, 4 * Int.ofNat B, ?_, ?_, ?_⟩))
        · rw [sq_of, h1]; lib_int
        · rw [sq_of]
          have e : P.u - -2 * (Int.ofNat P.d * Int.ofNat P.d) = P.u + 2 * (Int.ofNat P.d * Int.ofNat P.d) := by
            lib_int
          rw [e, h3]; lib_int
        · rw [sq_of]
          have e : P.u + -2 * (Int.ofNat P.d * Int.ofNat P.d) = P.u - 2 * (Int.ofNat P.d * Int.ofNat P.d) := by
            lib_int
          rw [e, h2]; lib_int
    | inl hm =>
      rw [hm] at hck
      obtain ⟨c', hc', _⟩ := Sel1.half hck
      have hu4 : P.u = 4 * c' := by rw [hc, hc']; lib_int
      obtain ⟨A, B, C, h1, h2, h3⟩ := Sel2B.caseB2 P.u (Int.ofNat P.d) P.v s t c' P.d rfl hst hu4 hv' hv0
      refine Or.inr (Or.inl ⟨2 * Int.ofNat A, 2 * Int.ofNat B, 2 * Int.ofNat C, ?_, ?_, ?_⟩)
      · rw [sq_of, h1]; lib_int
      · rw [sq_of, h2]; lib_int
      · rw [sq_of, h3]; lib_int

/-- **E₂ : y² = x³ − 4x has no reduced point with v ≠ 0.** -/
theorem no_point_e2 (P : Pt) : ¬ NT 2 P :=
  NoPoint3.no_point3 2 (fun h => Int.noConfusion h (fun h' => Nat.noConfusion h'))
    128 2621440 rfl (Nat.zero_lt_succ 127) ⟨3, ⟨3, rfl⟩, rfl⟩ (Nat.le_of_ble_eq_true rfl) sel2 Box2.box2 P

end Sel2D

#print axioms Sel2D.sq_of
#print axioms Sel2D.sel2
#print axioms Sel2D.no_point_e2
