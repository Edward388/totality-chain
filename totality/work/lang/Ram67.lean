/-
  lang/Ram67 — T50: **the ℚ(√−67) Hecke theta series vanishes at the ramified prime**: c_W(67n) = 0.
    no_prim   67 | N(z) ⇒ z ∉ H67  (N ≡ ρ² mod 67, so ρ ≡ 0 and χ(ρ) = 0 ≠ 1)
    cw67_ram   c_W(67n) = 0 for every n and every W
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Inert67

namespace Ram67

open FTAChain DetChain LibInt YMChain FiniteRecChain Euc67 HeckeMult67

/-- 67 | N(z) ⇒ z is not primary. -/
theorem no_prim (z : Int × Int) (n : Nat) (h : en z = 67 * Int.ofNat n) (hp : Prim67.Prim67 z) : False := by
  have hc : (ZMod.ring (2 * 32 + 1 + 1)).mul (Prim67.cr z) (Prim67.cr z) = (ZMod.ring (2 * 32 + 1 + 1)).zero := by
    rw [← Inert67.cast_en, h, Prim67.cz67]
  by_cases h0 : Prim67.cr z = (ZMod.ring (2 * 32 + 1 + 1)).zero
  · have : QChar.chi 32 (Prim67.cr z) = 1 := hp
    rw [h0, QChar.chi_zero] at this; exact Nat.noConfusion (Int.ofNat.inj this)
  · have := QChar.chi_sq 32 Prim67.prime67 _ h0
    rw [hc, QChar.chi_zero] at this; exact Nat.noConfusion (Int.ofNat.inj this)

/-- **c_W(67n) = 0.** -/
theorem cw67_ram (W : Int × Int → Int × Int) (n : Nat) : cw67 W (67 * n) = (Ring67.ring67 LibInt.intR).zero := by
  unfold cw67
  rw [sumK_ext (Ring67.ring67 LibInt.intR) _ (fun _ => (Ring67.ring67 LibInt.intR).zero) (fun z => by
    rw [I67_neg _ _ (fun h => no_prim z n h.1 h.2)]; lib_ring)]
  exact zsum67 _

end Ram67

#print axioms Ram67.no_prim
#print axioms Ram67.cw67_ram
