/-
  lang/Gauss5Conv — T43, cycle 347: q ≡ 4 (mod 5) ⟹ 5 is a square mod q (the missing direction of the law for 5).

  In C = 𝔽_q[ζ]/(Φ₅) (Gauss5): g = ζ − ζ² − ζ³ + ζ⁴ has g² = 5, and g^q = ζ^q − ζ^(2q) − ζ^(3q) + ζ^(4q). For q = 5s + 4 the exponents
  are 4, 3, 2, 1 mod 5, so g^q = g (combo4). Writing g^q = (g²)^((q−1)/2)·g = (5^((q−1)/2), 0, 0, 0)·g and comparing first
  coordinates (g₁ = −1) gives 5^((q−1)/2) = 1, i.e. χ(5) = 1.
    sq5_conv     q = 5s + 4 ⟹ χ(5) = 1
  With Gauss5.sq5_mod5 (χ(5) = 1 ⟹ q ≡ ±1) and LegendreMoment.five_div_conv (q ≡ 1 ⟹ χ(5) = 1): χ(5) = 1 ⟺ q ≡ ±1 (mod 5).
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Gauss5
import lang.Inf2e1

namespace Gauss5Conv

open FTAChain ZMod Frobenius Gauss5

variable (r : Nat)

theorem sq5_conv (hpr : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = (2 * r + 1 + 1 + 1)) (s : Nat) (h : 2 * r + 1 + 1 + 1 = 5 * s + 4) :
    QChar.chi r ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one (ring (2 * r + 1 + 1)).one)))) = 1 := by
  have h5 : (2 * r + 1 + 1 + 1) ≠ 5 := fun e => by
    have : s * 5 + 4 = 1 * 5 + 0 := by rw [show s * 5 + 4 = 5 * s + 4 by lib_nat, ← h, e]
    exact Nat.noConfusion (Inf2e1.uniq_remG 5 _ _ 4 0 (Nat.le_add_left 5 0) (Nat.le_add_left 1 4) this)
  have hG := frob_g r hpr
  rw [show 1 * (2 * r + 1 + 1 + 1) = 5 * s + 4 by rw [h]; lib_nat, show 2 * (2 * r + 1 + 1 + 1) = 5 * (2 * s + 1) + 3 by rw [h]; lib_nat,
    show 3 * (2 * r + 1 + 1 + 1) = 5 * (3 * s + 2) + 2 by rw [h]; lib_nat, show 4 * (2 * r + 1 + 1 + 1) = 5 * (4 * s + 3) + 1 by rw [h]; lib_nat,
    z_mod, z_mod, z_mod, z_mod, combo4] at hG
  -- g^q = (g²)^(r+1)·g = (5^(r+1), 0, 0, 0)·g
  rw [show (2 * r + 1 + 1 + 1) = 2 * (r + 1) + 1 by lib_nat] at hG
  have hG' : (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (gg r) (2 * (r + 1))) (gg r) = gg r := hG
  rw [← TwoPower.pwpow, show pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (gg r) 2 = (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul (gg r) (gg r) from by
      show (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one (gg r)) (gg r) = _
      rw [(Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one_mul],
    g_sq, pw_embed5, scal_mul] at hG'
  have e1 : (ring (2 * r + 1 + 1)).mul (pw (ring (2 * r + 1 + 1)) ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one (ring (2 * r + 1 + 1)).one)))) (r + 1)) ((ring (2 * r + 1 + 1)).neg (ring (2 * r + 1 + 1)).one)
      = (ring (2 * r + 1 + 1)).neg (ring (2 * r + 1 + 1)).one := congrArg Prod.fst hG'
  apply QChar.chi_one_of r _ (five_ne_zero r h5)
  generalize pw (ring (2 * r + 1 + 1)) ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one (ring (2 * r + 1 + 1)).one)))) (r + 1) = t at e1 ⊢
  calc t = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).mul t ((ring (2 * r + 1 + 1)).neg (ring (2 * r + 1 + 1)).one)) := by lib_ring
    _ = (ring (2 * r + 1 + 1)).one := by rw [e1]; lib_ring

end Gauss5Conv

#print axioms Gauss5Conv.sq5_conv
