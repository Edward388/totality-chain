/-
  lib/Pair15Two.lean — T46 shared library (G1557c, discriminant −15): the cross packages at the split prime 2
  (2 = f₂(1, 0) = f₂(0, 1); ρ = 2 and ρ′ = ω), where the odd-prime arguments of Pair15B do not apply.

    pairT12    FPair f₁ f₂ 2   (B = BX 1 0 = (x, 2y), B′ = BX 0 1 = (−2y, x + y);  cover by parity of x, x + y)
    pairT21    FPair f₂ f₁ 2   (B = AX 1 0 = (2u, v), B′ = AX 0 1 = (u + 2v, −u);   cover by parity of u, v)
    relT       r₁(2n) + [2 ∣ n] r₁(n/2) = 2 r₂(n),  r₂(2n) + [2 ∣ n] r₂(n/2) = 2 r₁(n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pair15B

namespace LibPair15Two
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibSplit15 LibFormCount LibFormRel LibPair15A LibPair15B

theorem hp : f2 1 0 = ((2 : Nat) : Int) := by unfold f2; rfl

theorem t2 {z : Int} (c : Int) (h : z = 2 * c) : dB 2 z = true := dB_of (by decide) ⟨c, h⟩

def pairT12 : FPair f1 f2 2 where
  A := AX 1 0
  B := BX 1 0
  A' := AX 0 1
  B' := BX 0 1
  hp1 := by decide
  hP := LibRoot15.P2.2
  hFb := f1_bound
  hGb := f2_bound
  hFs := f1_s
  hGs := f2_s
  hFA := fun x y => by unfold AX; dsimp only; rw [LibGenus20.c2]; unfold f1 f2; lib_int
  hGB := fun x y => by unfold BX; dsimp only; rw [LibGenus20.c2]; unfold f1 f2; lib_int
  hBA1 := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hBA2 := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hAB1 := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hAB2 := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hA1 := fun k u v => by unfold AX; dsimp only; lib_int
  hA2 := fun k u v => by unfold AX; dsimp only; lib_int
  hFA' := fun x y => by unfold AX; dsimp only; rw [LibGenus20.c2]; unfold f1 f2; lib_int
  hGB' := fun x y => by unfold BX; dsimp only; rw [LibGenus20.c2]; unfold f1 f2; lib_int
  hBA1' := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hBA2' := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hAB1' := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hAB2' := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hA1' := fun k u v => by unfold AX; dsimp only; lib_int
  hA2' := fun k u v => by unfold AX; dsimp only; lib_int
  cover := fun x y hF => by
    obtain ⟨k, hk⟩ := LibSplit11.int_parity x
    obtain ⟨l, hl⟩ := LibSplit11.int_parity y
    rcases hk with hk | hk
    · left
      show (dB 2 (1 * x - 2 * (0 * y)) && dB 2 (0 * x + 2 * (1 * y) + 0 * y)) = true
      rw [t2 (z := 1 * x - 2 * (0 * y)) k (by rw [hk]; lib_int), t2 (z := 0 * x + 2 * (1 * y) + 0 * y) y (by lib_int)]; rfl
    · rcases hl with hl | hl
      · exfalso
        obtain ⟨c, hc⟩ := hF
        exact LibSplit11.not_two_odd (2 * (k * k) + 2 * k + 2 * (k * l) + l + 8 * (l * l))
          ⟨c, by rw [show (2 : Int) * c = ((2 : Nat) : Int) * c from rfl, ← hc, hk, hl]; unfold f1; lib_int⟩
      · right
        show (dB 2 (0 * x - 2 * (1 * y)) && dB 2 (1 * x + 2 * (0 * y) + 1 * y)) = true
        rw [t2 (z := 0 * x - 2 * (1 * y)) (-y) (by lib_int), t2 (z := 1 * x + 2 * (0 * y) + 1 * y) (k + l + 1) (by rw [hk, hl]; lib_int)]; rfl
  both := fun x y e1 e2 => by
    obtain ⟨u1, _⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨_, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d4 := dB_true w2
    exact ⟨idv_eq d1 (by unfold BX; dsimp only; lib_int), idv_eq (idv_lin d4 d1 1 (-1)) (by unfold BX; dsimp only; lib_int)⟩
  dvdb := fun x y hx hy => by
    refine ⟨?_, ?_⟩
    · show (dB 2 (1 * x - 2 * (0 * y)) && dB 2 (0 * x + 2 * (1 * y) + 0 * y)) = true
      rw [dB_t (by decide) (idv_eq (E := 1 * x - 2 * (0 * y)) hx (by lib_int)), dB_t (by decide) (idv_eq (E := 0 * x + 2 * (1 * y) + 0 * y) (idv_mul_l 2 hy) (by lib_int))]; rfl
    · show (dB 2 (0 * x - 2 * (1 * y)) && dB 2 (1 * x + 2 * (0 * y) + 1 * y)) = true
      rw [dB_t (by decide) (idv_eq (E := 0 * x - 2 * (1 * y)) (idv_lin hx hy 0 (-2)) (by lib_int)), dB_t (by decide) (idv_eq (E := 1 * x + 2 * (0 * y) + 1 * y) (idv_lin hx hy 1 1) (by lib_int))]; rfl

def pairT21 : FPair f2 f1 2 where
  A := BX 1 0
  B := AX 1 0
  A' := BX 0 1
  B' := AX 0 1
  hp1 := by decide
  hP := LibRoot15.P2.2
  hFb := f2_bound
  hGb := f1_bound
  hFs := f2_s
  hGs := f1_s
  hFA := fun x y => by unfold BX; dsimp only; rw [LibGenus20.c2]; unfold f1 f2; lib_int
  hGB := fun x y => by unfold AX; dsimp only; rw [LibGenus20.c2]; unfold f1 f2; lib_int
  hBA1 := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hBA2 := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hAB1 := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hAB2 := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hA1 := fun k u v => by unfold BX; dsimp only; lib_int
  hA2 := fun k u v => by unfold BX; dsimp only; lib_int
  hFA' := fun x y => by unfold BX; dsimp only; rw [LibGenus20.c2]; unfold f1 f2; lib_int
  hGB' := fun x y => by unfold AX; dsimp only; rw [LibGenus20.c2]; unfold f1 f2; lib_int
  hBA1' := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hBA2' := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hAB1' := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hAB2' := fun x y => by unfold AX BX; dsimp only; rw [LibGenus20.c2]; lib_int
  hA1' := fun k u v => by unfold BX; dsimp only; lib_int
  hA2' := fun k u v => by unfold BX; dsimp only; lib_int
  cover := fun x y hF => by
    obtain ⟨k, hk⟩ := LibSplit11.int_parity x
    obtain ⟨l, hl⟩ := LibSplit11.int_parity y
    rcases hk with hk | hk
    · right
      show (dB 2 ((2 * 0 + 1) * x + 2 * (1 * y)) && dB 2 (0 * y - 1 * x)) = true
      rw [t2 (z := (2 * 0 + 1) * x + 2 * (1 * y)) (k + y) (by rw [hk]; lib_int), t2 (z := 0 * y - 1 * x) (-k) (by rw [hk]; lib_int)]; rfl
    · rcases hl with hl | hl
      · left
        show (dB 2 ((2 * 1 + 0) * x + 2 * (0 * y)) && dB 2 (1 * y - 0 * x)) = true
        rw [t2 (z := (2 * 1 + 0) * x + 2 * (0 * y)) x (by lib_int), t2 (z := 1 * y - 0 * x) l (by rw [hl]; lib_int)]; rfl
      · exfalso
        obtain ⟨c, hc⟩ := hF
        exact LibSplit11.not_two_odd (4 * (k * k) + 5 * k + 4 * (l * l) + 5 * l + 2 * (k * l) + 2)
          ⟨c, by rw [show (2 : Int) * c = ((2 : Nat) : Int) * c from rfl, ← hc, hk, hl]; unfold f2; lib_int⟩
  both := fun x y e1 e2 => by
    obtain ⟨_, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨_, w2⟩ := LibTwoSqPiQ.and_split e2
    have d2 := dB_true u2; have d4 := dB_true w2
    exact ⟨idv_eq (idv_mul_l (-1) d4) (by unfold AX; dsimp only; lib_int), idv_eq d2 (by unfold AX; dsimp only; lib_int)⟩
  dvdb := fun x y hx hy => by
    refine ⟨?_, ?_⟩
    · show (dB 2 ((2 * 1 + 0) * x + 2 * (0 * y)) && dB 2 (1 * y - 0 * x)) = true
      rw [dB_t (by decide) (idv_eq (E := (2 * 1 + 0) * x + 2 * (0 * y)) (idv_lin hx hy 2 0) (by lib_int)), dB_t (by decide) (idv_eq (E := 1 * y - 0 * x) hy (by lib_int))]; rfl
    · show (dB 2 ((2 * 0 + 1) * x + 2 * (1 * y)) && dB 2 (0 * y - 1 * x)) = true
      rw [dB_t (by decide) (idv_eq (E := (2 * 0 + 1) * x + 2 * (1 * y)) (idv_lin hx hy 1 2) (by lib_int)), dB_t (by decide) (idv_eq (E := 0 * y - 1 * x) (idv_mul_l (-1) hx) (by lib_int))]; rfl

/-- **The prime 2.** r₁(2n) + [2 ∣ n] r₁(n/2) = 2 r₂(n) and r₂(2n) + [2 ∣ n] r₂(n/2) = 2 r₁(n). -/
theorem relT (n : Nat) : RF f1 (2 * n) + Cn pairT12 n = RF f2 n + RF f2 n
    ∧ RF f2 (2 * n) + Cn pairT21 n = RF f1 n + RF f1 n :=
  ⟨rel _ n, rel _ n⟩

end LibPair15Two

#print axioms LibPair15Two.pairT12
#print axioms LibPair15Two.pairT21
#print axioms LibPair15Two.relT

#print axioms LibPair15Two.hp
#print axioms LibPair15Two.t2
