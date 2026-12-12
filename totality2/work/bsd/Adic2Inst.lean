/-
  bsd/Adic2Inst.lean — T39 (goal G289e-6f): the 2-adic obstruction (bsd/Adic2) for the twelve classes (1, d) of E_42486,
  d ∈ {3, 291, 219, 21243} (tables mod 8) and d ∈ {2, 194, 146, 14162, 6, 582, 438, 42486} (tables mod 16):
  U² − n·Z² = d·V² and d·(U² + n·Z²) = W² force 2 ∣ U and 2 ∣ Z (tools/g289e6_adic2.py chose the moduli).
  Lean 4 core plus bsd/Adic2.
-/
import bsd.Adic2

set_option maxRecDepth 200000

namespace Adic2Inst
open LibGcd LibInt

theorem idvM (M : Nat) (N : Int) (h : N = Int.ofNat M * (N / Int.ofNat M)) : IDv (Int.ofNat M) N := ⟨_, h⟩

theorem tabA : Adic2.tab2 8 2 5 3 2 7 = true := rfl

theorem tabB : Adic2.tab2 16 10 14 2 12 15 = true := rfl

theorem tabC : Adic2.tab2 16 10 10 6 4 15 = true := rfl

theorem adic_3 (U V W Z : Int) (e1 : U * U - 42486 * (Z * Z) = 3 * (V * V))
    (e2 : 3 * (U * U + 42486 * (Z * Z)) = W * W) : IDv 2 U ∧ IDv 2 Z :=
  Adic2.adic2 8 4 2 5 3 2 7 42486 3 (Nat.succ_pos 7) rfl
    (idvM 8 _ rfl) (idvM 8 _ rfl) (idvM 8 _ rfl) (idvM 8 _ rfl) (idvM 8 _ rfl) tabA U V W Z e1 e2

theorem adic_291 (U V W Z : Int) (e1 : U * U - 42486 * (Z * Z) = 291 * (V * V))
    (e2 : 291 * (U * U + 42486 * (Z * Z)) = W * W) : IDv 2 U ∧ IDv 2 Z :=
  Adic2.adic2 8 4 2 5 3 2 7 42486 291 (Nat.succ_pos 7) rfl
    (idvM 8 _ rfl) (idvM 8 _ rfl) (idvM 8 _ rfl) (idvM 8 _ rfl) (idvM 8 _ rfl) tabA U V W Z e1 e2

theorem adic_219 (U V W Z : Int) (e1 : U * U - 42486 * (Z * Z) = 219 * (V * V))
    (e2 : 219 * (U * U + 42486 * (Z * Z)) = W * W) : IDv 2 U ∧ IDv 2 Z :=
  Adic2.adic2 8 4 2 5 3 2 7 42486 219 (Nat.succ_pos 7) rfl
    (idvM 8 _ rfl) (idvM 8 _ rfl) (idvM 8 _ rfl) (idvM 8 _ rfl) (idvM 8 _ rfl) tabA U V W Z e1 e2

theorem adic_21243 (U V W Z : Int) (e1 : U * U - 42486 * (Z * Z) = 21243 * (V * V))
    (e2 : 21243 * (U * U + 42486 * (Z * Z)) = W * W) : IDv 2 U ∧ IDv 2 Z :=
  Adic2.adic2 8 4 2 5 3 2 7 42486 21243 (Nat.succ_pos 7) rfl
    (idvM 8 _ rfl) (idvM 8 _ rfl) (idvM 8 _ rfl) (idvM 8 _ rfl) (idvM 8 _ rfl) tabA U V W Z e1 e2

theorem adic_2 (U V W Z : Int) (e1 : U * U - 42486 * (Z * Z) = 2 * (V * V))
    (e2 : 2 * (U * U + 42486 * (Z * Z)) = W * W) : IDv 2 U ∧ IDv 2 Z :=
  Adic2.adic2 16 8 10 14 2 12 15 42486 2 (Nat.succ_pos 15) rfl
    (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) tabB U V W Z e1 e2

theorem adic_194 (U V W Z : Int) (e1 : U * U - 42486 * (Z * Z) = 194 * (V * V))
    (e2 : 194 * (U * U + 42486 * (Z * Z)) = W * W) : IDv 2 U ∧ IDv 2 Z :=
  Adic2.adic2 16 8 10 14 2 12 15 42486 194 (Nat.succ_pos 15) rfl
    (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) tabB U V W Z e1 e2

theorem adic_146 (U V W Z : Int) (e1 : U * U - 42486 * (Z * Z) = 146 * (V * V))
    (e2 : 146 * (U * U + 42486 * (Z * Z)) = W * W) : IDv 2 U ∧ IDv 2 Z :=
  Adic2.adic2 16 8 10 14 2 12 15 42486 146 (Nat.succ_pos 15) rfl
    (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) tabB U V W Z e1 e2

theorem adic_14162 (U V W Z : Int) (e1 : U * U - 42486 * (Z * Z) = 14162 * (V * V))
    (e2 : 14162 * (U * U + 42486 * (Z * Z)) = W * W) : IDv 2 U ∧ IDv 2 Z :=
  Adic2.adic2 16 8 10 14 2 12 15 42486 14162 (Nat.succ_pos 15) rfl
    (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) tabB U V W Z e1 e2

theorem adic_6 (U V W Z : Int) (e1 : U * U - 42486 * (Z * Z) = 6 * (V * V))
    (e2 : 6 * (U * U + 42486 * (Z * Z)) = W * W) : IDv 2 U ∧ IDv 2 Z :=
  Adic2.adic2 16 8 10 10 6 4 15 42486 6 (Nat.succ_pos 15) rfl
    (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) tabC U V W Z e1 e2

theorem adic_582 (U V W Z : Int) (e1 : U * U - 42486 * (Z * Z) = 582 * (V * V))
    (e2 : 582 * (U * U + 42486 * (Z * Z)) = W * W) : IDv 2 U ∧ IDv 2 Z :=
  Adic2.adic2 16 8 10 10 6 4 15 42486 582 (Nat.succ_pos 15) rfl
    (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) tabC U V W Z e1 e2

theorem adic_438 (U V W Z : Int) (e1 : U * U - 42486 * (Z * Z) = 438 * (V * V))
    (e2 : 438 * (U * U + 42486 * (Z * Z)) = W * W) : IDv 2 U ∧ IDv 2 Z :=
  Adic2.adic2 16 8 10 10 6 4 15 42486 438 (Nat.succ_pos 15) rfl
    (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) tabC U V W Z e1 e2

theorem adic_42486 (U V W Z : Int) (e1 : U * U - 42486 * (Z * Z) = 42486 * (V * V))
    (e2 : 42486 * (U * U + 42486 * (Z * Z)) = W * W) : IDv 2 U ∧ IDv 2 Z :=
  Adic2.adic2 16 8 10 10 6 4 15 42486 42486 (Nat.succ_pos 15) rfl
    (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) (idvM 16 _ rfl) tabC U V W Z e1 e2

end Adic2Inst

#print axioms Adic2Inst.idvM

#print axioms Adic2Inst.tabA

#print axioms Adic2Inst.tabB

#print axioms Adic2Inst.tabC

#print axioms Adic2Inst.adic_3

#print axioms Adic2Inst.adic_291

#print axioms Adic2Inst.adic_219

#print axioms Adic2Inst.adic_21243

#print axioms Adic2Inst.adic_2

#print axioms Adic2Inst.adic_194

#print axioms Adic2Inst.adic_146

#print axioms Adic2Inst.adic_14162

#print axioms Adic2Inst.adic_6

#print axioms Adic2Inst.adic_582

#print axioms Adic2Inst.adic_438

#print axioms Adic2Inst.adic_42486
