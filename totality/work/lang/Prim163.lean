/-
  lang/Prim163 — T48/T50: **the primary class in ℤ[(1 + √−163)/2] through the Legendre symbol** (no residue enumeration):
  ρ(a + bθ) = a + 82b is the reduction mod √−163 (θ ≡ 82), and H163 = {z : χ₁₆₃(ρ z) = 1} (QChar.chi with p = 163).
    prime163      163 is prime (ZMod.md certificates)
    chi_m1       χ(−1) = −1 (163 ≡ 3 mod 4);  chi_neg  χ(−x) = −χ(x)
    cr_mul       ρ(xy) ≡ ρ(x)ρ(y) (mod 163)
    prim_mul, prim_cj, unit_pm, normalize, unit_one    the interface used by the Hecke files
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc163
import lang.GaussQR
import lang.CubicTwo
import lang.PencilClosed
import lang.W36Mul

set_option maxRecDepth 60000

namespace Prim163

open FTAChain DetChain LibInt Euc163 ZMod QChar
open LibRing (castZ castN)

theorem prime163 : ∀ d, Dv d (2 * 80 + 1 + 1 + 1) → d = 1 ∨ d = 2 * 80 + 1 + 1 + 1 := by
  intro d ⟨q, hq⟩
  match d with
  | 0 => exact absurd (hq.trans (Nat.mul_zero q)) (fun h => Nat.noConfusion h)
  | e + 1 =>
    match e with
    | 0 => exact Or.inl rfl
    | 1 => exact absurd (ZMod.dv_md_zero 1 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 2 => exact absurd (ZMod.dv_md_zero 2 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 3 => exact absurd (ZMod.dv_md_zero 3 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 4 => exact absurd (ZMod.dv_md_zero 4 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 5 => exact absurd (ZMod.dv_md_zero 5 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 6 => exact absurd (ZMod.dv_md_zero 6 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 7 => exact absurd (ZMod.dv_md_zero 7 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 8 => exact absurd (ZMod.dv_md_zero 8 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 9 => exact absurd (ZMod.dv_md_zero 9 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 10 => exact absurd (ZMod.dv_md_zero 10 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 11 => exact absurd (ZMod.dv_md_zero 11 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 12 => exact absurd (ZMod.dv_md_zero 12 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 13 => exact absurd (ZMod.dv_md_zero 13 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 14 => exact absurd (ZMod.dv_md_zero 14 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 15 => exact absurd (ZMod.dv_md_zero 15 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 16 => exact absurd (ZMod.dv_md_zero 16 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 17 => exact absurd (ZMod.dv_md_zero 17 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 18 => exact absurd (ZMod.dv_md_zero 18 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 19 => exact absurd (ZMod.dv_md_zero 19 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 20 => exact absurd (ZMod.dv_md_zero 20 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 21 => exact absurd (ZMod.dv_md_zero 21 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 22 => exact absurd (ZMod.dv_md_zero 22 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 23 => exact absurd (ZMod.dv_md_zero 23 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 24 => exact absurd (ZMod.dv_md_zero 24 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 25 => exact absurd (ZMod.dv_md_zero 25 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 26 => exact absurd (ZMod.dv_md_zero 26 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 27 => exact absurd (ZMod.dv_md_zero 27 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 28 => exact absurd (ZMod.dv_md_zero 28 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 29 => exact absurd (ZMod.dv_md_zero 29 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 30 => exact absurd (ZMod.dv_md_zero 30 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 31 => exact absurd (ZMod.dv_md_zero 31 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 32 => exact absurd (ZMod.dv_md_zero 32 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 33 => exact absurd (ZMod.dv_md_zero 33 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 34 => exact absurd (ZMod.dv_md_zero 34 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 35 => exact absurd (ZMod.dv_md_zero 35 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 36 => exact absurd (ZMod.dv_md_zero 36 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 37 => exact absurd (ZMod.dv_md_zero 37 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 38 => exact absurd (ZMod.dv_md_zero 38 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 39 => exact absurd (ZMod.dv_md_zero 39 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 40 => exact absurd (ZMod.dv_md_zero 40 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 41 => exact absurd (ZMod.dv_md_zero 41 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 42 => exact absurd (ZMod.dv_md_zero 42 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 43 => exact absurd (ZMod.dv_md_zero 43 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 44 => exact absurd (ZMod.dv_md_zero 44 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 45 => exact absurd (ZMod.dv_md_zero 45 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 46 => exact absurd (ZMod.dv_md_zero 46 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 47 => exact absurd (ZMod.dv_md_zero 47 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 48 => exact absurd (ZMod.dv_md_zero 48 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 49 => exact absurd (ZMod.dv_md_zero 49 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 50 => exact absurd (ZMod.dv_md_zero 50 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 51 => exact absurd (ZMod.dv_md_zero 51 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 52 => exact absurd (ZMod.dv_md_zero 52 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 53 => exact absurd (ZMod.dv_md_zero 53 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 54 => exact absurd (ZMod.dv_md_zero 54 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 55 => exact absurd (ZMod.dv_md_zero 55 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 56 => exact absurd (ZMod.dv_md_zero 56 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 57 => exact absurd (ZMod.dv_md_zero 57 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 58 => exact absurd (ZMod.dv_md_zero 58 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 59 => exact absurd (ZMod.dv_md_zero 59 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 60 => exact absurd (ZMod.dv_md_zero 60 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 61 => exact absurd (ZMod.dv_md_zero 61 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 62 => exact absurd (ZMod.dv_md_zero 62 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 63 => exact absurd (ZMod.dv_md_zero 63 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 64 => exact absurd (ZMod.dv_md_zero 64 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 65 => exact absurd (ZMod.dv_md_zero 65 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 66 => exact absurd (ZMod.dv_md_zero 66 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 67 => exact absurd (ZMod.dv_md_zero 67 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 68 => exact absurd (ZMod.dv_md_zero 68 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 69 => exact absurd (ZMod.dv_md_zero 69 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 70 => exact absurd (ZMod.dv_md_zero 70 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 71 => exact absurd (ZMod.dv_md_zero 71 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 72 => exact absurd (ZMod.dv_md_zero 72 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 73 => exact absurd (ZMod.dv_md_zero 73 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 74 => exact absurd (ZMod.dv_md_zero 74 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 75 => exact absurd (ZMod.dv_md_zero 75 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 76 => exact absurd (ZMod.dv_md_zero 76 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 77 => exact absurd (ZMod.dv_md_zero 77 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 78 => exact absurd (ZMod.dv_md_zero 78 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 79 => exact absurd (ZMod.dv_md_zero 79 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 80 => exact absurd (ZMod.dv_md_zero 80 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 81 => exact absurd (ZMod.dv_md_zero 81 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 82 => exact absurd (ZMod.dv_md_zero 82 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 83 => exact absurd (ZMod.dv_md_zero 83 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 84 => exact absurd (ZMod.dv_md_zero 84 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 85 => exact absurd (ZMod.dv_md_zero 85 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 86 => exact absurd (ZMod.dv_md_zero 86 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 87 => exact absurd (ZMod.dv_md_zero 87 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 88 => exact absurd (ZMod.dv_md_zero 88 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 89 => exact absurd (ZMod.dv_md_zero 89 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 90 => exact absurd (ZMod.dv_md_zero 90 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 91 => exact absurd (ZMod.dv_md_zero 91 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 92 => exact absurd (ZMod.dv_md_zero 92 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 93 => exact absurd (ZMod.dv_md_zero 93 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 94 => exact absurd (ZMod.dv_md_zero 94 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 95 => exact absurd (ZMod.dv_md_zero 95 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 96 => exact absurd (ZMod.dv_md_zero 96 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 97 => exact absurd (ZMod.dv_md_zero 97 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 98 => exact absurd (ZMod.dv_md_zero 98 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 99 => exact absurd (ZMod.dv_md_zero 99 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 100 => exact absurd (ZMod.dv_md_zero 100 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 101 => exact absurd (ZMod.dv_md_zero 101 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 102 => exact absurd (ZMod.dv_md_zero 102 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 103 => exact absurd (ZMod.dv_md_zero 103 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 104 => exact absurd (ZMod.dv_md_zero 104 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 105 => exact absurd (ZMod.dv_md_zero 105 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 106 => exact absurd (ZMod.dv_md_zero 106 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 107 => exact absurd (ZMod.dv_md_zero 107 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 108 => exact absurd (ZMod.dv_md_zero 108 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 109 => exact absurd (ZMod.dv_md_zero 109 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 110 => exact absurd (ZMod.dv_md_zero 110 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 111 => exact absurd (ZMod.dv_md_zero 111 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 112 => exact absurd (ZMod.dv_md_zero 112 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 113 => exact absurd (ZMod.dv_md_zero 113 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 114 => exact absurd (ZMod.dv_md_zero 114 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 115 => exact absurd (ZMod.dv_md_zero 115 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 116 => exact absurd (ZMod.dv_md_zero 116 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 117 => exact absurd (ZMod.dv_md_zero 117 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 118 => exact absurd (ZMod.dv_md_zero 118 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 119 => exact absurd (ZMod.dv_md_zero 119 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 120 => exact absurd (ZMod.dv_md_zero 120 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 121 => exact absurd (ZMod.dv_md_zero 121 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 122 => exact absurd (ZMod.dv_md_zero 122 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 123 => exact absurd (ZMod.dv_md_zero 123 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 124 => exact absurd (ZMod.dv_md_zero 124 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 125 => exact absurd (ZMod.dv_md_zero 125 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 126 => exact absurd (ZMod.dv_md_zero 126 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 127 => exact absurd (ZMod.dv_md_zero 127 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 128 => exact absurd (ZMod.dv_md_zero 128 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 129 => exact absurd (ZMod.dv_md_zero 129 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 130 => exact absurd (ZMod.dv_md_zero 130 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 131 => exact absurd (ZMod.dv_md_zero 131 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 132 => exact absurd (ZMod.dv_md_zero 132 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 133 => exact absurd (ZMod.dv_md_zero 133 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 134 => exact absurd (ZMod.dv_md_zero 134 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 135 => exact absurd (ZMod.dv_md_zero 135 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 136 => exact absurd (ZMod.dv_md_zero 136 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 137 => exact absurd (ZMod.dv_md_zero 137 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 138 => exact absurd (ZMod.dv_md_zero 138 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 139 => exact absurd (ZMod.dv_md_zero 139 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 140 => exact absurd (ZMod.dv_md_zero 140 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 141 => exact absurd (ZMod.dv_md_zero 141 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 142 => exact absurd (ZMod.dv_md_zero 142 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 143 => exact absurd (ZMod.dv_md_zero 143 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 144 => exact absurd (ZMod.dv_md_zero 144 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 145 => exact absurd (ZMod.dv_md_zero 145 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 146 => exact absurd (ZMod.dv_md_zero 146 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 147 => exact absurd (ZMod.dv_md_zero 147 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 148 => exact absurd (ZMod.dv_md_zero 148 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 149 => exact absurd (ZMod.dv_md_zero 149 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 150 => exact absurd (ZMod.dv_md_zero 150 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 151 => exact absurd (ZMod.dv_md_zero 151 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 152 => exact absurd (ZMod.dv_md_zero 152 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 153 => exact absurd (ZMod.dv_md_zero 153 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 154 => exact absurd (ZMod.dv_md_zero 154 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 155 => exact absurd (ZMod.dv_md_zero 155 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 156 => exact absurd (ZMod.dv_md_zero 156 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 157 => exact absurd (ZMod.dv_md_zero 157 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 158 => exact absurd (ZMod.dv_md_zero 158 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 159 => exact absurd (ZMod.dv_md_zero 159 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 160 => exact absurd (ZMod.dv_md_zero 160 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 161 => exact absurd (ZMod.dv_md_zero 161 163 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 162 => exact Or.inr rfl
    | e' + 163 =>
      exfalso
      cases q with
      | zero => exact Nat.noConfusion (hq.trans (Nat.zero_mul _))
      | succ q' =>
        have : 164 ≤ 163 := by
          calc 164 ≤ 164 + (e' + q' * (e' + 163 + 1)) := Nat.le_add_right _ _
            _ = (q' + 1) * (e' + 163 + 1) := by lib_nat
            _ = 163 := hq.symm
        exact Nat.not_succ_le_self 163 this

theorem pw_neg_one : ∀ k, Frobenius.pw (ZMod.ring (2 * 80 + 1 + 1)) ((ZMod.ring (2 * 80 + 1 + 1)).neg (ZMod.ring (2 * 80 + 1 + 1)).one) (2 * k + 1) = (ZMod.ring (2 * 80 + 1 + 1)).neg (ZMod.ring (2 * 80 + 1 + 1)).one
  | 0 => by show (ZMod.ring (2 * 80 + 1 + 1)).mul (ZMod.ring (2 * 80 + 1 + 1)).one ((ZMod.ring (2 * 80 + 1 + 1)).neg (ZMod.ring (2 * 80 + 1 + 1)).one) = _; lib_ring
  | k + 1 => by
    show (ZMod.ring (2 * 80 + 1 + 1)).mul ((ZMod.ring (2 * 80 + 1 + 1)).mul (Frobenius.pw (ZMod.ring (2 * 80 + 1 + 1)) ((ZMod.ring (2 * 80 + 1 + 1)).neg (ZMod.ring (2 * 80 + 1 + 1)).one) (2 * k + 1)) ((ZMod.ring (2 * 80 + 1 + 1)).neg (ZMod.ring (2 * 80 + 1 + 1)).one)) ((ZMod.ring (2 * 80 + 1 + 1)).neg (ZMod.ring (2 * 80 + 1 + 1)).one) = _
    rw [pw_neg_one k]; lib_ring

theorem chi_m1 : chi 80 ((ZMod.ring (2 * 80 + 1 + 1)).neg (ZMod.ring (2 * 80 + 1 + 1)).one) = -1 :=
  chi_neg_of 80 _ (PencilClosed.negnz 80 _ (PowerSum.one_ne_zero' (2 * 80 + 1))) (by rw [show 80 + 1 = 2 * 40 + 1 from rfl, pw_neg_one 40]; exact ne_pm 80)

theorem chi_neg (x : Zp (2 * 80 + 1 + 1)) : chi 80 ((ZMod.ring (2 * 80 + 1 + 1)).neg x) = -chi 80 x := by
  rw [show (ZMod.ring (2 * 80 + 1 + 1)).neg x = (ZMod.ring (2 * 80 + 1 + 1)).mul ((ZMod.ring (2 * 80 + 1 + 1)).neg (ZMod.ring (2 * 80 + 1 + 1)).one) x by lib_ring, chi_mul 80 prime163, chi_m1]; lib_int

def rho (z : Int × Int) : Int := z.1 + 82 * z.2

def cr (z : Int × Int) : Zp (2 * 80 + 1 + 1) := castZ (ZMod.ring (2 * 80 + 1 + 1)) (rho z)

theorem rho_mul (x y : Int × Int) : rho ((Ring163.ring163 LibInt.intR).mul x y) = rho x * rho y + -(163 * (41 * (x.2 * y.2))) := by
  show x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2) + 82 * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2) = (x.1 + 82 * x.2) * (y.1 + 82 * y.2) + -(163 * (41 * (x.2 * y.2)))
  lib_int

theorem cz163 (w : Int) : castZ (ZMod.ring (2 * 80 + 1 + 1)) (163 * w) = (ZMod.ring (2 * 80 + 1 + 1)).zero := by
  rw [HasseDavenport.castZ_mul, show castZ (ZMod.ring (2 * 80 + 1 + 1)) 163 = (ZMod.ring (2 * 80 + 1 + 1)).zero from rfl]; lib_ring

theorem cr_mul (x y : Int × Int) : cr ((Ring163.ring163 LibInt.intR).mul x y) = (ZMod.ring (2 * 80 + 1 + 1)).mul (cr x) (cr y) := by
  unfold cr; rw [rho_mul, IntCast.castZ_add, HasseDavenport.castZ_mul, HasseDavenport.castZ_neg, cz163]; lib_ring

theorem cr_neg (z : Int × Int) : cr (-z.1, -z.2) = (ZMod.ring (2 * 80 + 1 + 1)).neg (cr z) := by
  unfold cr; rw [show rho (-z.1, -z.2) = -rho z by show -z.1 + 82 * -z.2 = -(z.1 + 82 * z.2); lib_int, HasseDavenport.castZ_neg]

def Prim163 (z : Int × Int) : Prop := chi 80 (cr z) = 1

instance (z : Int × Int) : Decidable (Prim163 z) := inferInstanceAs (Decidable (_ = _))

theorem prim_mul (x y : Int × Int) (hx : Prim163 x) (hy : Prim163 y) : Prim163 ((Ring163.ring163 LibInt.intR).mul x y) := by
  show chi 80 (cr _) = 1
  rw [cr_mul, chi_mul 80 prime163, show chi 80 (cr x) = 1 from hx, show chi 80 (cr y) = 1 from hy]; rfl

theorem prim_cj (z : Int × Int) (hz : Prim163 z) : Prim163 (cj z) := by
  have e : cr (cj z) = cr z := by
    unfold cr
    rw [show rho (cj z) = rho z + 163 * -z.2 by show z.1 + z.2 + 82 * -z.2 = z.1 + 82 * z.2 + 163 * -z.2; lib_int, IntCast.castZ_add, cz163]; lib_ring
  show chi 80 (cr (cj z)) = 1; rw [e]; exact hz

theorem unit_pm (u : Int × Int) (h : en u = 1) : u = (Ring163.ring163 LibInt.intR).one ∨ u = (-1, 0) := by
  have h4 := four_nrm u
  have hn : nrm u = 1 := Int.ofNat.inj (by rw [nrm_cast, h]; rfl)
  rw [hn] at h4
  have hB : Int.natAbs u.2 * Int.natAbs u.2 = 0 := by
    cases hb : Int.natAbs u.2 * Int.natAbs u.2 with
    | zero => rfl
    | succ t => rw [hb, show Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) + 163 * (t + 1) = (Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) + 163 * t + 159) + 4 by lib_nat] at h4
                exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h4))))
  have b0 : u.2 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ hB with | inl e => exact e | inr e => exact e)
  rw [hB] at h4
  have hT : Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) = 2 * 2 := h4.symm
  have hT2 : Int.natAbs (2 * u.1 + u.2) = 2 := by
    match hx : Int.natAbs (2 * u.1 + u.2) with
    | 0 => rw [hx] at hT; exact Nat.noConfusion hT
    | 1 => rw [hx] at hT; exact Nat.noConfusion (Nat.succ.inj hT)
    | 2 => rfl
    | t + 3 => rw [hx, show (t + 3) * (t + 3) = (t * t + 6 * t + 5) + 4 by lib_nat] at hT; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hT))))
  rw [b0] at hT2
  obtain ⟨a, b⟩ := u
  show (a, b) = (1, 0) ∨ (a, b) = (-1, 0)
  have b0' : b = 0 := b0
  rcases EisEuclid.sgn (2 * a + 0) with s | s <;> rw [hT2] at s
  · exact Or.inl (Prod.ext (W36Mul.two_cancel_int a 1 (by rw [show 2 * a = 2 * a + 0 by lib_int, s]; rfl)) b0')
  · exact Or.inr (Prod.ext (W36Mul.two_cancel_int a (-1) (by rw [show 2 * a = 2 * a + 0 by lib_int, s]; rfl)) b0')

theorem neg_mul' (z : Int × Int) : (Ring163.ring163 LibInt.intR).mul (-1, 0) z = (-z.1, -z.2) :=
  Prod.ext (by show -1 * z.1 + -(0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2) = -z.1; lib_int) (by show -1 * z.2 + 0 * z.1 + 0 * z.2 = -z.2; lib_int)

/-- Generic factorization: (a + c b)(a − c' b) + D t b² = a² + ab + t b² when c = c' + 1 and D t = c c' + t, with D | a + c b. -/
theorem fac_gen (a b c c' D t q : Int) (h1 : c = c' + 1) (h2 : D * t = c * c' + t) (hq : a + c * b = D * q) :
    a * a + a * b + t * (b * b) = D * (q * (a + -(c' * b)) + t * (b * b)) := by
  calc a * a + a * b + t * (b * b) = (a + c * b) * (a + -(c' * b)) + (c * c' + t) * (b * b) + (c' + 1 + -c) * (a * b) := by lib_int
    _ = D * q * (a + -(c' * b)) + D * t * (b * b) + (c' + 1 + -c) * (a * b) := by rw [hq, h2]
    _ = D * q * (a + -(c' * b)) + D * t * (b * b) := by rw [h1]; lib_int
    _ = _ := by lib_int

theorem cr_ne (α : Int × Int) (hd : ∀ k, en α ≠ 163 * k) : cr α ≠ (ZMod.ring (2 * 80 + 1 + 1)).zero := fun h0 => by
  obtain ⟨q, hq⟩ := CubicTwo.cast_zero_gen (2 * 80 + 1 + 1) (rho α) h0
  obtain ⟨a, b⟩ := α
  exact hd _ (fac_gen a b 82 81 163 41 q rfl rfl hq)

/-- 163 ∤ N(α) ⇒ ±α ∈ H163. -/
theorem normalize (α : Int × Int) (hd : ∀ k, en α ≠ 163 * k) : ∃ u, en u = 1 ∧ Prim163 ((Ring163.ring163 LibInt.intR).mul u α) := by
  rcases GaussQR.chi_pm 80 _ (cr_ne α hd) with h | h
  · exact ⟨(Ring163.ring163 LibInt.intR).one, rfl, by rw [(Ring163.ring163 LibInt.intR).one_mul]; exact h⟩
  · refine ⟨(-1, 0), rfl, ?_⟩
    show chi 80 (cr _) = 1
    rw [neg_mul', cr_neg, chi_neg, h]; rfl

theorem unit_one (u α : Int × Int) (hu : en u = 1) (pα : Prim163 α) (pu : Prim163 ((Ring163.ring163 LibInt.intR).mul u α)) : u = (Ring163.ring163 LibInt.intR).one := by
  rcases unit_pm u hu with e0 | e0
  · exact e0
  exfalso
  rw [e0, neg_mul'] at pu
  have h1 : chi 80 (cr α) = 1 := pα
  have h2 : chi 80 (cr (-α.1, -α.2)) = 1 := pu
  rw [cr_neg, chi_neg, h1] at h2
  exact Int.noConfusion h2

end Prim163

#print axioms Prim163.prime163
#print axioms Prim163.pw_neg_one
#print axioms Prim163.chi_m1
#print axioms Prim163.chi_neg
#print axioms Prim163.rho_mul
#print axioms Prim163.cz163
#print axioms Prim163.cr_mul
#print axioms Prim163.fac_gen
#print axioms Prim163.cr_neg
#print axioms Prim163.prim_mul
#print axioms Prim163.prim_cj
#print axioms Prim163.unit_pm
#print axioms Prim163.neg_mul'
#print axioms Prim163.fac_gen
#print axioms Prim163.cr_ne
#print axioms Prim163.normalize
#print axioms Prim163.unit_one
