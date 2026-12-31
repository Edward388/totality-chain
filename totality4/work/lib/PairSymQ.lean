/-
  lib/PairSymQ.lean — T46 shared library (G1563a): the cross packages of the genus pair f₁ = x² + xy + q²y²,
  f₂ = qx² + xy + qy² at the split prime p = q itself (q = f₂(1, 0) = f₂(0, 1), q prime), where Pair­SymB needs p ∤ q.
  Generalises Pair15Two (q = 2, by parity) to every prime q.

    pairQ12    FPair f₁ f₂ q   (B = BX 1 0 = (x, qy), B′ = BX 0 1 = (−qy, x + y);  q ∣ f₁ ⇒ q ∣ x(x + y))
    pairQ21    FPair f₂ f₁ q   (B = AX 1 0 = (qu, v), B′ = AX 0 1 = (u + qv, −u);   q ∣ f₂ ⇒ q ∣ uv)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PairSymB

namespace LibPairSymQ
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibPairSymA LibPairSymB

section
variable {qN : Nat} (hQ : LibPrimePow.Prime (qN + 1))

theorem qc : ((qN + 1 : Nat) : Int) = Qc qN := rfl

include hQ in
def pairQ12 : FPair (f1q (Qc qN)) (f2q (Qc qN)) (qN + 1) where
  A := AX (Qc qN) 1 0
  B := BX (Qc qN) 1 0
  A' := AX (Qc qN) 0 1
  B' := BX (Qc qN) 0 1
  hp1 := hQ.1
  hP := hQ.2
  hFb := f1q_bound qN
  hGb := f2q_bound qN
  hFs := f1q_s (Qc qN)
  hGs := f2q_s (Qc qN)
  hFA := fun x y => by unfold AX; dsimp only; rw [qc]; unfold f1q f2q; lib_int
  hGB := fun x y => by unfold BX; dsimp only; rw [qc]; unfold f1q f2q; lib_int
  hBA1 := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hBA2 := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hAB1 := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hAB2 := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hA1 := fun k u v => by unfold AX; dsimp only; lib_int
  hA2 := fun k u v => by unfold AX; dsimp only; lib_int
  hFA' := fun x y => by unfold AX; dsimp only; rw [qc]; unfold f1q f2q; lib_int
  hGB' := fun x y => by unfold BX; dsimp only; rw [qc]; unfold f1q f2q; lib_int
  hBA1' := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hBA2' := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hAB1' := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hAB2' := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hA1' := fun k u v => by unfold AX; dsimp only; lib_int
  hA2' := fun k u v => by unfold AX; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < qN + 1 := Nat.succ_pos qN
    have prod : IDv ((qN + 1 : Nat) : Int) (x * (x + y)) :=
      idv_eq (idv_lin hF (idv_self ((qN + 1 : Nat) : Int)) 1 (-(Qc qN * (y * y)))) (by rw [qc]; unfold f1q; lib_int)
    cases euclid_int hQ.2 prod with
    | inl h' =>
      left
      show (dB (qN + 1) (1 * x - Qc qN * (0 * y)) && dB (qN + 1) (0 * x + Qc qN * (1 * y) + 0 * y)) = true
      rw [dB_t hp0 (idv_eq (E := 1 * x - Qc qN * (0 * y)) h' (by lib_int)),
        dB_t hp0 (idv_eq (E := 0 * x + Qc qN * (1 * y) + 0 * y) (idv_mul_l y (idv_self ((qN + 1 : Nat) : Int))) (by rw [qc]; lib_int))]; rfl
    | inr h' =>
      right
      show (dB (qN + 1) (0 * x - Qc qN * (1 * y)) && dB (qN + 1) (1 * x + Qc qN * (0 * y) + 1 * y)) = true
      rw [dB_t hp0 (idv_eq (E := 0 * x - Qc qN * (1 * y)) (idv_mul_l (-y) (idv_self ((qN + 1 : Nat) : Int))) (by rw [qc]; lib_int)),
        dB_t hp0 (idv_eq (E := 1 * x + Qc qN * (0 * y) + 1 * y) h' (by lib_int))]; rfl
  both := fun x y e1 e2 => by
    obtain ⟨u1, _⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨_, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d4 := dB_true w2
    exact ⟨idv_eq d1 (by unfold BX; dsimp only; lib_int), idv_eq (idv_lin d4 d1 1 (-1)) (by unfold BX; dsimp only; lib_int)⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < qN + 1 := Nat.succ_pos qN
    refine ⟨?_, ?_⟩
    · show (dB (qN + 1) (1 * x - Qc qN * (0 * y)) && dB (qN + 1) (0 * x + Qc qN * (1 * y) + 0 * y)) = true
      rw [dB_t hp0 (idv_eq (E := 1 * x - Qc qN * (0 * y)) hx (by lib_int)),
        dB_t hp0 (idv_eq (E := 0 * x + Qc qN * (1 * y) + 0 * y) (idv_mul_l (Qc qN) hy) (by lib_int))]; rfl
    · show (dB (qN + 1) (0 * x - Qc qN * (1 * y)) && dB (qN + 1) (1 * x + Qc qN * (0 * y) + 1 * y)) = true
      rw [dB_t hp0 (idv_eq (E := 0 * x - Qc qN * (1 * y)) (idv_mul_l (-Qc qN) hy) (by lib_int)),
        dB_t hp0 (idv_eq (E := 1 * x + Qc qN * (0 * y) + 1 * y) (idv_lin hx hy 1 1) (by lib_int))]; rfl

include hQ in
def pairQ21 : FPair (f2q (Qc qN)) (f1q (Qc qN)) (qN + 1) where
  A := BX (Qc qN) 1 0
  B := AX (Qc qN) 1 0
  A' := BX (Qc qN) 0 1
  B' := AX (Qc qN) 0 1
  hp1 := hQ.1
  hP := hQ.2
  hFb := f2q_bound qN
  hGb := f1q_bound qN
  hFs := f2q_s (Qc qN)
  hGs := f1q_s (Qc qN)
  hFA := fun x y => by unfold BX; dsimp only; rw [qc]; unfold f1q f2q; lib_int
  hGB := fun x y => by unfold AX; dsimp only; rw [qc]; unfold f1q f2q; lib_int
  hBA1 := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hBA2 := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hAB1 := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hAB2 := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hA1 := fun k u v => by unfold BX; dsimp only; lib_int
  hA2 := fun k u v => by unfold BX; dsimp only; lib_int
  hFA' := fun x y => by unfold BX; dsimp only; rw [qc]; unfold f1q f2q; lib_int
  hGB' := fun x y => by unfold AX; dsimp only; rw [qc]; unfold f1q f2q; lib_int
  hBA1' := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hBA2' := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hAB1' := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hAB2' := fun x y => by unfold AX BX; dsimp only; rw [qc]; lib_int
  hA1' := fun k u v => by unfold BX; dsimp only; lib_int
  hA2' := fun k u v => by unfold BX; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < qN + 1 := Nat.succ_pos qN
    have prod : IDv ((qN + 1 : Nat) : Int) (x * y) :=
      idv_eq (idv_lin hF (idv_self ((qN + 1 : Nat) : Int)) 1 (-(x * x + y * y))) (by rw [qc]; unfold f2q; lib_int)
    cases euclid_int hQ.2 prod with
    | inl h' =>
      right
      show (dB (qN + 1) ((Qc qN * 0 + 1) * x + Qc qN * (1 * y)) && dB (qN + 1) (0 * y - 1 * x)) = true
      rw [dB_t hp0 (idv_eq (E := (Qc qN * 0 + 1) * x + Qc qN * (1 * y)) (idv_lin h' (idv_self ((qN + 1 : Nat) : Int)) 1 y) (by rw [qc]; lib_int)),
        dB_t hp0 (idv_eq (E := 0 * y - 1 * x) (idv_mul_l (-1) h') (by lib_int))]; rfl
    | inr h' =>
      left
      show (dB (qN + 1) ((Qc qN * 1 + 0) * x + Qc qN * (0 * y)) && dB (qN + 1) (1 * y - 0 * x)) = true
      rw [dB_t hp0 (idv_eq (E := (Qc qN * 1 + 0) * x + Qc qN * (0 * y)) (idv_mul_l x (idv_self ((qN + 1 : Nat) : Int))) (by rw [qc]; lib_int)),
        dB_t hp0 (idv_eq (E := 1 * y - 0 * x) h' (by lib_int))]; rfl
  both := fun x y e1 e2 => by
    obtain ⟨_, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨_, w2⟩ := LibTwoSqPiQ.and_split e2
    have d2 := dB_true u2; have d4 := dB_true w2
    exact ⟨idv_eq (idv_mul_l (-1) d4) (by unfold AX; dsimp only; lib_int), idv_eq d2 (by unfold AX; dsimp only; lib_int)⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < qN + 1 := Nat.succ_pos qN
    refine ⟨?_, ?_⟩
    · show (dB (qN + 1) ((Qc qN * 1 + 0) * x + Qc qN * (0 * y)) && dB (qN + 1) (1 * y - 0 * x)) = true
      rw [dB_t hp0 (idv_eq (E := (Qc qN * 1 + 0) * x + Qc qN * (0 * y)) (idv_mul_l (Qc qN) hx) (by lib_int)),
        dB_t hp0 (idv_eq (E := 1 * y - 0 * x) hy (by lib_int))]; rfl
    · show (dB (qN + 1) ((Qc qN * 0 + 1) * x + Qc qN * (1 * y)) && dB (qN + 1) (0 * y - 1 * x)) = true
      rw [dB_t hp0 (idv_eq (E := (Qc qN * 0 + 1) * x + Qc qN * (1 * y)) (idv_lin hx hy 1 (Qc qN)) (by lib_int)),
        dB_t hp0 (idv_eq (E := 0 * y - 1 * x) (idv_mul_l (-1) hx) (by lib_int))]; rfl

end

end LibPairSymQ

#print axioms LibPairSymQ.pairQ12
#print axioms LibPairSymQ.pairQ21

#print axioms LibPairSymQ.qc
