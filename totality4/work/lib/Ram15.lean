/-
  lib/Ram15.lean — T46 shared library (G1557d, discriminant −15): the ramified primes 3 = f₂(1, −1) and
  5 = f₂(1, 1) both swap the forms f₁ = x² + xy + 4y² and f₂ = 2x² + xy + 2y².

    ram3    RF f₁ (3n) = RF f₂ n,  RF f₂ (3n) = RF f₁ n      (f₁ ≡ (x − y)², f₂ ≡ 2(x + y)² mod 3)
    ram5    RF f₁ (5n) = RF f₂ n,  RF f₂ (5n) = RF f₁ n      (f₁ ≡ (x − 2y)², f₂ ≡ 2(x − y)² mod 5)
  The maps are AX, BX of Pair15B at (a, b) = (1, −1) and (1, 1).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pair15B
import lib.FormRam

namespace LibRam15
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibSplit15 LibFormCount LibFormRel LibFormRam LibPair15A LibPair15B

theorem c3 : ((3 : Nat) : Int) = 3 := rfl
theorem c5 : ((5 : Nat) : Int) = 5 := rfl

theorem nd {q : Nat} (h1 : q ≠ 1) (h2 : q ≠ 2) : ¬ q ∣ Int.natAbs ((2 : Nat) : Int) := fun hd => by
  cases LibRoot15.P2.2 q hd with
  | inl e => exact h1 e
  | inr e => exact h2 e

theorem ram3 (n : Nat) : RF f1 (3 * n) = RF f2 n ∧ RF f2 (3 * n) = RF f1 n := by
  refine ⟨ram_gen f1 f2 (AX 1 (-1)) (BX 1 (-1)) (p := 3) (by decide) n f1_bound f2_bound
    (fun x y => by unfold AX f1 f2; dsimp only; rw [c3]; lib_int)
    (fun x y => by unfold BX f1 f2; dsimp only; rw [c3]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c3]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c3]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c3]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c3]; lib_int)
    (fun k u v => by unfold AX; dsimp only; lib_int) (fun k u v => by unfold AX; dsimp only; lib_int) f2_s
    (fun x y hF => ?_),
    ram_gen f2 f1 (BX 1 (-1)) (AX 1 (-1)) (p := 3) (by decide) n f2_bound f1_bound
    (fun x y => by unfold BX f1 f2; dsimp only; rw [c3]; lib_int)
    (fun x y => by unfold AX f1 f2; dsimp only; rw [c3]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c3]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c3]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c3]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c3]; lib_int)
    (fun k u v => by unfold BX; dsimp only; lib_int) (fun k u v => by unfold BX; dsimp only; lib_int) f1_s
    (fun x y hF => ?_)⟩
  · have hs : IDv ((3 : Nat) : Int) ((x - y) * (x - y)) :=
      idv_eq (idv_lin hF (idv_self ((3 : Nat) : Int)) 1 (-(x * y + y * y))) (by unfold f1; rw [c3]; lib_int)
    have h := (euclid_int LibSplit15.P3.2 hs).elim id id
    show (dB 3 (1 * x - 2 * (-1 * y)) && dB 3 (-1 * x + 2 * (1 * y) + -1 * y)) = true
    rw [dB_t (by decide) (idv_eq (E := 1 * x - 2 * (-1 * y)) (idv_lin h (idv_self ((3 : Nat) : Int)) 1 y) (by rw [c3]; lib_int)),
      dB_t (by decide) (idv_eq (E := -1 * x + 2 * (1 * y) + -1 * y) (idv_mul_l (-1) h) (by lib_int))]; rfl
  · have hs : IDv ((3 : Nat) : Int) (2 * ((x + y) * (x + y))) :=
      idv_eq (idv_lin hF (idv_self ((3 : Nat) : Int)) 1 (x * y)) (by unfold f2; rw [c3]; lib_int)
    have h2 := (euclid_int LibSplit15.P3.2 hs).resolve_left (fun h => nd (q := 3) (by decide) (by decide) (idv_natAbs h))
    have h := (euclid_int LibSplit15.P3.2 h2).elim id id
    show (dB 3 ((2 * 1 + -1) * x + 2 * (-1 * y)) && dB 3 (1 * y - -1 * x)) = true
    rw [dB_t (by decide) (idv_eq (E := (2 * 1 + -1) * x + 2 * (-1 * y)) (idv_lin h (idv_self ((3 : Nat) : Int)) 1 (-y)) (by rw [c3]; lib_int)),
      dB_t (by decide) (idv_eq (E := 1 * y - -1 * x) h (by lib_int))]; rfl

theorem ram5 (n : Nat) : RF f1 (5 * n) = RF f2 n ∧ RF f2 (5 * n) = RF f1 n := by
  refine ⟨ram_gen f1 f2 (AX 1 1) (BX 1 1) (p := 5) (by decide) n f1_bound f2_bound
    (fun x y => by unfold AX f1 f2; dsimp only; rw [c5]; lib_int)
    (fun x y => by unfold BX f1 f2; dsimp only; rw [c5]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c5]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c5]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c5]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c5]; lib_int)
    (fun k u v => by unfold AX; dsimp only; lib_int) (fun k u v => by unfold AX; dsimp only; lib_int) f2_s
    (fun x y hF => ?_),
    ram_gen f2 f1 (BX 1 1) (AX 1 1) (p := 5) (by decide) n f2_bound f1_bound
    (fun x y => by unfold BX f1 f2; dsimp only; rw [c5]; lib_int)
    (fun x y => by unfold AX f1 f2; dsimp only; rw [c5]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c5]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c5]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c5]; lib_int)
    (fun x y => by unfold AX BX; dsimp only; rw [c5]; lib_int)
    (fun k u v => by unfold BX; dsimp only; lib_int) (fun k u v => by unfold BX; dsimp only; lib_int) f1_s
    (fun x y hF => ?_)⟩
  · have hs : IDv ((5 : Nat) : Int) ((x - 2 * y) * (x - 2 * y)) :=
      idv_eq (idv_lin hF (idv_self ((5 : Nat) : Int)) 1 (-(x * y))) (by unfold f1; rw [c5]; lib_int)
    have h := (euclid_int LibSplit15.P5.2 hs).elim id id
    show (dB 5 (1 * x - 2 * (1 * y)) && dB 5 (1 * x + 2 * (1 * y) + 1 * y)) = true
    rw [dB_t (by decide) (idv_eq (E := 1 * x - 2 * (1 * y)) h (by lib_int)),
      dB_t (by decide) (idv_eq (E := 1 * x + 2 * (1 * y) + 1 * y) (idv_lin h (idv_self ((5 : Nat) : Int)) 1 y) (by rw [c5]; lib_int))]; rfl
  · have hs : IDv ((5 : Nat) : Int) (2 * ((x - y) * (x - y))) :=
      idv_eq (idv_lin hF (idv_self ((5 : Nat) : Int)) 1 (-(x * y))) (by unfold f2; rw [c5]; lib_int)
    have h2 := (euclid_int LibSplit15.P5.2 hs).resolve_left (fun h => nd (q := 5) (by decide) (by decide) (idv_natAbs h))
    have h := (euclid_int LibSplit15.P5.2 h2).elim id id
    show (dB 5 ((2 * 1 + 1) * x + 2 * (1 * y)) && dB 5 (1 * y - 1 * x)) = true
    rw [dB_t (by decide) (idv_eq (E := (2 * 1 + 1) * x + 2 * (1 * y)) (idv_lin h (idv_self ((5 : Nat) : Int)) 3 y) (by rw [c5]; lib_int)),
      dB_t (by decide) (idv_eq (E := 1 * y - 1 * x) (idv_mul_l (-1) h) (by lib_int))]; rfl

end LibRam15

#print axioms LibRam15.ram3
#print axioms LibRam15.ram5

#print axioms LibRam15.c3
#print axioms LibRam15.c5
#print axioms LibRam15.nd
