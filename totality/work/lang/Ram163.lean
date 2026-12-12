/-
  lang/Ram163 — T50: **the ℚ(√−163) Hecke theta series vanishes at the ramified prime**: c_W(163n) = 0.
    no_prim   163 | N(z) ⇒ z ∉ H163  (N ≡ ρ² mod 163, so ρ ≡ 0 and χ(ρ) = 0 ≠ 1)
    cw163_ram   c_W(163n) = 0 for every n and every W
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Inert163

namespace Ram163

open FTAChain DetChain LibInt YMChain FiniteRecChain Euc163 HeckeMult163

/-- 163 | N(z) ⇒ z is not primary. -/
theorem no_prim (z : Int × Int) (n : Nat) (h : en z = 163 * Int.ofNat n) (hp : Prim163.Prim163 z) : False := by
  have hc : (ZMod.ring (2 * 80 + 1 + 1)).mul (Prim163.cr z) (Prim163.cr z) = (ZMod.ring (2 * 80 + 1 + 1)).zero := by
    rw [← Inert163.cast_en, h, Prim163.cz163]
  by_cases h0 : Prim163.cr z = (ZMod.ring (2 * 80 + 1 + 1)).zero
  · have : QChar.chi 80 (Prim163.cr z) = 1 := hp
    rw [h0, QChar.chi_zero] at this; exact Nat.noConfusion (Int.ofNat.inj this)
  · have := QChar.chi_sq 80 Prim163.prime163 _ h0
    rw [hc, QChar.chi_zero] at this; exact Nat.noConfusion (Int.ofNat.inj this)

/-- **c_W(163n) = 0.** -/
theorem cw163_ram (W : Int × Int → Int × Int) (n : Nat) : cw163 W (163 * n) = (Ring163.ring163 LibInt.intR).zero := by
  unfold cw163
  rw [sumK_ext (Ring163.ring163 LibInt.intR) _ (fun _ => (Ring163.ring163 LibInt.intR).zero) (fun z => by
    rw [I163_neg _ _ (fun h => no_prim z n h.1 h.2)]; lib_ring)]
  exact zsum163 _

end Ram163

#print axioms Ram163.no_prim
#print axioms Ram163.cw163_ram
