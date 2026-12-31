/-
  lib/Pair31Small.lean — T46 shared library (G1583d, discriminant −31): the non-principal packages at 2 = f₁(1, 0)
  (cover by parity: 2 ∣ x(x + y) for f₀, 2 ∣ xy for f₁).

    pair01_2   FPair f₀ f₁ 2        trip_2   FTri f₁ f₀ f₁ 2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pair31B

namespace LibPair31Small
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibFormRel3 LibPair31A LibPair31B

theorem e2 : ((2 : Nat) : Int) = f1 1 0 := by unfold f1; rfl
theorem c2 : ((2 : Nat) : Int) = 2 := rfl

/-- **p = 2, f₀ ↔ f₁.** -/
def pair01_2 : FPair f0 f1 2 where
  A := A01 1 0
  B := B01 1 0
  A' := A01' 1 0
  B' := B01' 1 0
  hp1 := by decide
  hP := LibSplit23.P2.2
  hFb := f0_bound
  hGb := f1_bound
  hFs := f0_s
  hGs := f1_s
  hFA := fun x y => by unfold A01; dsimp only; rw [e2]; unfold f0 f1; lib_int
  hGB := fun x y => by unfold B01; dsimp only; rw [e2]; unfold f0 f1; lib_int
  hBA1 := fun x y => by unfold A01 B01; dsimp only; rw [e2]; unfold f1; lib_int
  hBA2 := fun x y => by unfold A01 B01; dsimp only; rw [e2]; unfold f1; lib_int
  hAB1 := fun x y => by unfold A01 B01; dsimp only; rw [e2]; unfold f1; lib_int
  hAB2 := fun x y => by unfold A01 B01; dsimp only; rw [e2]; unfold f1; lib_int
  hA1 := fun k u v => by unfold A01; dsimp only; lib_int
  hA2 := fun k u v => by unfold A01; dsimp only; lib_int
  hFA' := fun x y => by unfold A01'; dsimp only; rw [e2]; unfold f0 f1; lib_int
  hGB' := fun x y => by unfold B01'; dsimp only; rw [e2]; unfold f0 f1; lib_int
  hBA1' := fun x y => by unfold A01' B01'; dsimp only; rw [e2]; unfold f1; lib_int
  hBA2' := fun x y => by unfold A01' B01'; dsimp only; rw [e2]; unfold f1; lib_int
  hAB1' := fun x y => by unfold A01' B01'; dsimp only; rw [e2]; unfold f1; lib_int
  hAB2' := fun x y => by unfold A01' B01'; dsimp only; rw [e2]; unfold f1; lib_int
  hA1' := fun k u v => by unfold A01'; dsimp only; lib_int
  hA2' := fun k u v => by unfold A01'; dsimp only; lib_int
  cover := fun x y hF => by
    have hd : IDv ((2 : Nat) : Int) (x * (x + y)) := idv_eq (idv_lin hF (idv_self ((2 : Nat) : Int)) 1 (-(4 * (y * y)))) (by unfold f0; (try rw [c2]); (try rw [c3]); lib_int)
    cases euclid_int LibSplit23.P2.2 hd with
    | inl h =>
      left; show (dB 2 (1 * x - 4 * (0 * y)) && dB 2 (0 * x + 0 * y + 2 * (1 * y))) = true
      rw [LibPair31A.dB_t (by decide) (idv_eq h (by (try rw [c2]); (try rw [c3]); lib_int)), LibPair31A.dB_t (by decide) (⟨y, by (try rw [c2]); (try rw [c3]); lib_int⟩ : IDv ((2 : Nat) : Int) _)]; rfl
    | inr h =>
      right; show (dB 2 (1 * x + 1 * y + 4 * (0 * y)) && dB 2 (0 * x - 2 * (1 * y))) = true
      rw [LibPair31A.dB_t (by decide) (idv_eq h (by (try rw [c2]); (try rw [c3]); lib_int)), LibPair31A.dB_t (by decide) (⟨-y, by (try rw [c2]); (try rw [c3]); lib_int⟩ : IDv ((2 : Nat) : Int) _)]; rfl
  both := fun x y e1 e2 => by
    have d1 := dB_true (LibTwoSqPiQ.and_split e1).1
    have d3 := dB_true (LibTwoSqPiQ.and_split e2).1
    exact ⟨idv_eq d1 (by (try unfold B01); (try unfold B01'); (try unfold A01); (try unfold M); (try dsimp only); (try rw [c2]); (try rw [c3]); lib_int), idv_eq (idv_lin d3 d1 1 (-1)) (by (try unfold B01); (try unfold B01'); (try unfold A01); (try unfold M); (try dsimp only); (try rw [c2]); (try rw [c3]); lib_int)⟩
  dvdb := fun x y hx hy => ⟨by
      show (dB 2 (1 * x - 4 * (0 * y)) && dB 2 (0 * x + 0 * y + 2 * (1 * y))) = true
      rw [LibPair31A.dB_t (by decide) (idv_eq hx (by (try rw [c2]); (try rw [c3]); lib_int)), LibPair31A.dB_t (by decide) (idv_eq (idv_mul_l 2 hy) (by (try rw [c2]); (try rw [c3]); lib_int))]; rfl, by
      show (dB 2 (1 * x + 1 * y + 4 * (0 * y)) && dB 2 (0 * x - 2 * (1 * y))) = true
      rw [LibPair31A.dB_t (by decide) (idv_eq (idv_lin hx hy 1 1) (by (try rw [c2]); (try rw [c3]); lib_int)), LibPair31A.dB_t (by decide) (idv_eq (idv_mul_l (-2) hy) (by (try rw [c2]); (try rw [c3]); lib_int))]; rfl⟩


/-- **p = 2, f₁ → (f₀, f₁).** -/
def trip_2 : FTri f1 f0 f1 2 where
  A := B01 1 0
  B := A01 1 0
  A' := M 1 0
  B' := M 1 0
  hp1 := by decide
  hP := LibSplit23.P2.2
  hFb := f1_bound
  hGb := f0_bound
  hFs := f1_s
  hGs := f0_s
  hHb := f1_bound
  hHs := f1_s
  hFA := fun x y => by unfold B01; dsimp only; rw [e2]; unfold f0 f1; lib_int
  hGB := fun x y => by unfold A01; dsimp only; rw [e2]; unfold f0 f1; lib_int
  hBA1 := fun x y => by unfold A01 B01; dsimp only; rw [e2]; unfold f1; lib_int
  hBA2 := fun x y => by unfold A01 B01; dsimp only; rw [e2]; unfold f1; lib_int
  hAB1 := fun x y => by unfold A01 B01; dsimp only; rw [e2]; unfold f1; lib_int
  hAB2 := fun x y => by unfold A01 B01; dsimp only; rw [e2]; unfold f1; lib_int
  hA1 := fun k u v => by unfold B01; dsimp only; lib_int
  hA2 := fun k u v => by unfold B01; dsimp only; lib_int
  hFA' := fun x y => by unfold M; dsimp only; rw [e2]; unfold f1; lib_int
  hGB' := fun x y => by unfold M; dsimp only; rw [e2]; unfold f1; lib_int
  hBA1' := fun x y => by unfold M; dsimp only; rw [e2]; unfold f1; lib_int
  hBA2' := fun x y => by unfold M; dsimp only; rw [e2]; unfold f1; lib_int
  hAB1' := fun x y => by unfold M; dsimp only; rw [e2]; unfold f1; lib_int
  hAB2' := fun x y => by unfold M; dsimp only; rw [e2]; unfold f1; lib_int
  hA1' := fun k u v => by unfold M; dsimp only; lib_int
  hA2' := fun k u v => by unfold M; dsimp only; lib_int
  cover := fun x y hF => by
    have hd : IDv ((2 : Nat) : Int) (x * y) := idv_eq (idv_lin hF (idv_self ((2 : Nat) : Int)) 1 (-(x * x + 2 * (y * y)))) (by unfold f1; rw [c2]; lib_int)
    cases euclid_int LibSplit23.P2.2 hd with
    | inl h =>
      right; show (dB 2 (2 * (0 * x) + (2 * 1 + 0) * y) && dB 2 (1 * x - 2 * (0 * y))) = true
      rw [LibPair31A.dB_t (by decide) (⟨y, by rw [c2]; lib_int⟩ : IDv ((2 : Nat) : Int) _), LibPair31A.dB_t (by decide) (idv_eq h (by lib_int))]; rfl
    | inr h =>
      left; show (dB 2 (2 * (1 * x) + 0 * x + 4 * (0 * y)) && dB 2 (1 * y - 0 * x)) = true
      rw [LibPair31A.dB_t (by decide) (⟨x, by rw [c2]; lib_int⟩ : IDv ((2 : Nat) : Int) _), LibPair31A.dB_t (by decide) (idv_eq h (by lib_int))]; rfl
  both := fun x y e1 e2' => by
    have d2 := dB_true (LibTwoSqPiQ.and_split e1).2
    have d4 := dB_true (LibTwoSqPiQ.and_split e2').2
    exact ⟨idv_eq d4 (by unfold M; dsimp only; lib_int), idv_eq d2 (by unfold A01; dsimp only; lib_int)⟩
  dvdb := fun x y hx hy => ⟨by
      show (dB 2 (2 * (1 * x) + 0 * x + 4 * (0 * y)) && dB 2 (1 * y - 0 * x)) = true
      rw [LibPair31A.dB_t (by decide) (idv_eq (idv_mul_l 2 hx) (by lib_int)), LibPair31A.dB_t (by decide) (idv_eq hy (by lib_int))]; rfl, by
      show (dB 2 (2 * (0 * x) + (2 * 1 + 0) * y) && dB 2 (1 * x - 2 * (0 * y))) = true
      rw [LibPair31A.dB_t (by decide) (idv_eq (idv_mul_l 2 hy) (by lib_int)), LibPair31A.dB_t (by decide) (idv_eq hx (by lib_int))]; rfl⟩

end LibPair31Small

#print axioms LibPair31Small.pair01_2
#print axioms LibPair31Small.trip_2

#print axioms LibPair31Small.e2
#print axioms LibPair31Small.c2
