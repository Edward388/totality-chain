/-
  lang/RgPPAll — T51 / G4 (b1) at all n, (pp3) step (w2) at every prime: with the split/inert dichotomy (lang/Dich11),
  **Rg(p^i) = Rr χ(p) i for every prime p ≠ 11**, χ(p) = 1 for p ≡ 1, 3, 4, 5, 9 and −1 otherwise (mod 11):
    chi11    the character as a function of p
    rg_pp    Rg(p^i) = PPConv.Rr (chi11 p) i     (RgPP.rg_split / rg_inert, Dich11.res_pi / inert_hc)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.RgPP
import lang.Dich11

namespace RgPPAll

open FTAChain ZMod RMult11 FiniteRecChain

instance resDec (q : Nat) : Decidable (Sq11.Res q) := by
  unfold Sq11.Res
  exact inferInstance

def chi11 (q : Nat) : Int := if Sq11.Res q then 1 else -1

theorem rg_pp (P : Nat) (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (h11 : ¬ md 10 (P + 1 + 1) = 0)
    (i : Nat) : Rg ((P + 1 + 1) ^ i) = PPConv.Rr (chi11 (P + 1 + 1)) i := by
  rcases Dich11.dichotomy (P + 1 + 1) h11 with hres | hin
  · obtain ⟨π, hπ, pπ⟩ := Dich11.res_pi P hpr hres
    have hc : chi11 (P + 1 + 1) = 1 := ite_pos' 1 (-1) hres
    rw [hc]
    exact RgPP.rg_split P hpr π hπ pπ h11 i
  · have hc : chi11 (P + 1 + 1) = -1 := ite_neg' 1 (-1) (fun hr => Dich11.not_res _ hin hr)
    rw [hc]
    exact RgPP.rg_inert P hpr (Dich11.inert_hc _ hin) h11 i

end RgPPAll

#print axioms RgPPAll.rg_pp
