/-
  lang/Ram43 — T50: **the ℚ(√−43) Hecke theta series vanishes at the ramified prime**: c_W(43n) = 0.
    no_prim   43 | N(z) ⇒ z ∉ H43  (N ≡ ρ² mod 43, so ρ ≡ 0 and χ(ρ) = 0 ≠ 1)
    cw43_ram   c_W(43n) = 0 for every n and every W
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Inert43

namespace Ram43

open FTAChain DetChain LibInt YMChain FiniteRecChain Euc43 HeckeMult43

/-- 43 | N(z) ⇒ z is not primary. -/
theorem no_prim (z : Int × Int) (n : Nat) (h : en z = 43 * Int.ofNat n) (hp : Prim43.Prim43 z) : False := by
  have hc : (ZMod.ring (2 * 20 + 1 + 1)).mul (Prim43.cr z) (Prim43.cr z) = (ZMod.ring (2 * 20 + 1 + 1)).zero := by
    rw [← Inert43.cast_en, h, Prim43.cz43]
  by_cases h0 : Prim43.cr z = (ZMod.ring (2 * 20 + 1 + 1)).zero
  · have : QChar.chi 20 (Prim43.cr z) = 1 := hp
    rw [h0, QChar.chi_zero] at this; exact Nat.noConfusion (Int.ofNat.inj this)
  · have := QChar.chi_sq 20 Prim43.prime43 _ h0
    rw [hc, QChar.chi_zero] at this; exact Nat.noConfusion (Int.ofNat.inj this)

/-- **c_W(43n) = 0.** -/
theorem cw43_ram (W : Int × Int → Int × Int) (n : Nat) : cw43 W (43 * n) = (Ring43.ring43 LibInt.intR).zero := by
  unfold cw43
  rw [sumK_ext (Ring43.ring43 LibInt.intR) _ (fun _ => (Ring43.ring43 LibInt.intR).zero) (fun z => by
    rw [I43_neg _ _ (fun h => no_prim z n h.1 h.2)]; lib_ring)]
  exact zsum43 _

end Ram43

#print axioms Ram43.no_prim
#print axioms Ram43.cw43_ram
