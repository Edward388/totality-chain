/-
  lib/RamDiag.lean — T46 shared library (G1559b): the ramified primes of the genus pair g₁ = x² + 2k·y², g₂ = 2x² + k·y²
  (k = kN + 1), both of which swap the two forms:

    ram2_diag    k odd:            RF g₁ (2n) = RF g₂ n,  RF g₂ (2n) = RF g₁ n      (I = (2, √−2k), g₂(1, 0) = 2)
    ramk_diag    k prime, k ∤ 2:   RF g₁ (kn) = RF g₂ n,  RF g₂ (kn) = RF g₁ n      ((k, √−2k), g₂(0, 1) = k)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FormRam
import lib.PairDiag
import lib.Genus20

namespace LibRamDiag
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibFormRam LibPairDiag

theorem two_P : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)

section
variable (kN : Nat)
local notation "K" => ((kN + 1 : Nat) : Int)

variable {kN} in
theorem ram2_diag (hodd : ¬ 2 ∣ kN + 1) (n : Nat) :
    RF (gd1 K) (2 * n) = RF (gd2 K) n ∧ RF (gd2 K) (2 * n) = RF (gd1 K) n := by
  refine ⟨ram_gen (gd1 K) (gd2 K) (AB12 K 1 0) (BB12 K 1 0) (p := 2) (by decide) n (gd1_bound kN) (gd2_bound kN)
    (fun x y => by unfold AB12 gd1 gd2; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold BB12 gd1 gd2; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun k u v => by unfold AB12; dsimp only; lib_int) (fun k u v => by unfold AB12; dsimp only; lib_int) (gd2_s K)
    (fun x y hF => ?_),
    ram_gen (gd2 K) (gd1 K) (AB21 K 1 0) (BB21 K 1 0) (p := 2) (by decide) n (gd2_bound kN) (gd1_bound kN)
    (fun x y => by unfold AB21 gd1 gd2; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold BB21 gd1 gd2; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun k u v => by unfold AB21; dsimp only; lib_int) (fun k u v => by unfold AB21; dsimp only; lib_int) (gd1_s K)
    (fun x y hF => ?_)⟩
  · have hs : IDv ((2 : Nat) : Int) (x * x) := idv_eq (idv_lin hF (idv_self ((2 : Nat) : Int)) 1 (-(K * (y * y))))
      (by unfold gd1; rw [LibGenus20.c2]; lib_int)
    have hx := (euclid_int two_P.2 hs).elim id id
    show (dB 2 (1 * x + K * (0 * y)) && dB 2 (2 * (1 * y) - 0 * x)) = true
    rw [dB_t (by decide) (idv_eq hx (by lib_int)),
      dB_t (by decide) (⟨y, by rw [LibGenus20.c2]; lib_int⟩ : IDv ((2 : Nat) : Int) (2 * (1 * y) - 0 * x))]; rfl
  · have hs : IDv ((2 : Nat) : Int) (K * (y * y)) := idv_eq (idv_lin hF (idv_self ((2 : Nat) : Int)) 1 (-(x * x)))
      (by unfold gd2; rw [LibGenus20.c2]; lib_int)
    have hy : IDv ((2 : Nat) : Int) y := by
      cases euclid_int two_P.2 hs with
      | inl h => exact absurd (idv_natAbs h) hodd
      | inr h => exact (euclid_int two_P.2 h).elim id id
    show (dB 2 (2 * (1 * x) + K * (0 * y)) && dB 2 (1 * y - 0 * x)) = true
    rw [dB_t (by decide) (⟨x, by rw [LibGenus20.c2]; lib_int⟩ : IDv ((2 : Nat) : Int) (2 * (1 * x) + K * (0 * y))),
      dB_t (by decide) (idv_eq hy (by lib_int))]; rfl


variable {kN} in
theorem ramk_diag (hq : LibPrimePow.Prime (kN + 1)) (hq2 : ¬ kN + 1 ∣ 2) (n : Nat) :
    RF (gd1 K) ((kN + 1) * n) = RF (gd2 K) n ∧ RF (gd2 K) ((kN + 1) * n) = RF (gd1 K) n := by
  refine ⟨ram_gen (gd1 K) (gd2 K) (AB12 K 0 1) (BB12 K 0 1) (p := kN + 1) (Nat.succ_pos kN) n (gd1_bound kN) (gd2_bound kN)
    (fun x y => by unfold AB12 gd1 gd2; dsimp only; lib_int)
    (fun x y => by unfold BB12 gd1 gd2; dsimp only; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; lib_int)
    (fun k u v => by unfold AB12; dsimp only; lib_int) (fun k u v => by unfold AB12; dsimp only; lib_int) (gd2_s K)
    (fun x y hF => ?_),
    ram_gen (gd2 K) (gd1 K) (AB21 K 0 1) (BB21 K 0 1) (p := kN + 1) (Nat.succ_pos kN) n (gd2_bound kN) (gd1_bound kN)
    (fun x y => by unfold AB21 gd1 gd2; dsimp only; lib_int)
    (fun x y => by unfold BB21 gd1 gd2; dsimp only; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; lib_int)
    (fun k u v => by unfold AB21; dsimp only; lib_int) (fun k u v => by unfold AB21; dsimp only; lib_int) (gd1_s K)
    (fun x y hF => ?_)⟩
  · have hs : IDv K (x * x) := idv_eq (idv_lin hF (idv_self K) 1 (-(2 * (y * y))))
      (by unfold gd1; lib_int)
    have hx := (euclid_int hq.2 hs).elim id id
    show (dB (kN + 1) (0 * x + K * (1 * y)) && dB (kN + 1) (2 * (0 * y) - 1 * x)) = true
    rw [dB_t (Nat.succ_pos kN) (⟨y, by lib_int⟩ : IDv K (0 * x + K * (1 * y))),
      dB_t (Nat.succ_pos kN) (idv_eq (LibNormPiC.idv_mul_l (-1) hx) (by lib_int))]; rfl
  · have hs : IDv K (2 * (x * x)) := idv_eq (idv_lin hF (idv_self K) 1 (-(y * y)))
      (by unfold gd2; lib_int)
    have hx : IDv K x := by
      cases euclid_int hq.2 hs with
      | inl h => exact absurd (idv_natAbs h) hq2
      | inr h => exact (euclid_int hq.2 h).elim id id
    show (dB (kN + 1) (2 * (0 * x) + K * (1 * y)) && dB (kN + 1) (0 * y - 1 * x)) = true
    rw [dB_t (Nat.succ_pos kN) (⟨y, by lib_int⟩ : IDv K (2 * (0 * x) + K * (1 * y))),
      dB_t (Nat.succ_pos kN) (idv_eq (LibNormPiC.idv_mul_l (-1) hx) (by lib_int))]; rfl

end

end LibRamDiag

#print axioms LibRamDiag.ram2_diag
#print axioms LibRamDiag.ramk_diag

#print axioms LibRamDiag.two_P
