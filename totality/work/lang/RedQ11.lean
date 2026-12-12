/-
  lang/RedQ11 — T51 / G4 (b2), (E1b uniform) row 2, step (L1): **reduction mod p of the class-A form and of its
  conic**, p = 2m + 3:
    red_cj    red(c̄) = c̄ in O/p
    cz_tr     castZ(Tr z) = Tr(red z)
    cz_h2     castZ(H₂(α, β)) = H₂(red α, red β)            (H₂ = Hi(2, θ, 2), lang/IdealCnt11b.h2)
    cz_Q      castZ(Q(c)) = Q(red c)                         (Q(c) = 2 N c + Tr(c̄ θ) + 2, lang/Ideal11b.Q)
    q_lift    Q(c) = 0 in O/p ⇒ Q(lift c) = p A for an integer A
    iso2      H₂(x) = p N ⇒ H₂(red α, red β) = 0
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.RedO11
import lang.LiftC11
import lang.CountC11b
import lang.IdealCnt11b
import lib.RingTac

namespace RedQ11

open FTAChain ZMod
open LibRing (castZ)
open Euc11 (en)
open HermRed (ml cj tr)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

theorem cz_neg (a : Int) : castZ (𝔽) (-a) = (𝔽).neg (castZ (𝔽) a) := HasseDavenport.castZ_neg (𝔽) a

theorem red_cj (z : Int × Int) : RedO11.red m (cj z) = CUnique11.cO m (RedO11.red m z) := by
  obtain ⟨z1, z2⟩ := z
  show (castZ (𝔽) (z1 + z2), castZ (𝔽) (-z2)) = ((𝔽).add (castZ (𝔽) z1) (castZ (𝔽) z2), (𝔽).neg (castZ (𝔽) z2))
  rw [RedO11.cz_add, cz_neg]

theorem cz_tr (z : Int × Int) : castZ (𝔽) (tr z) = CountC11b.trO m (RedO11.red m z) := by
  obtain ⟨z1, z2⟩ := z
  show castZ (𝔽) (2 * z1 + z2) = (𝔽).add ((𝔽).mul (castZ (𝔽) 2) (castZ (𝔽) z1)) (castZ (𝔽) z2)
  rw [RedO11.cz_add, RedO11.cz_mul]

theorem red_th : RedO11.red m ((0 : Int), (1 : Int)) = CountC11b.th m :=
  Prod.ext (show castZ (𝔽) 0 = (𝔽).zero by lib_ring) (show castZ (𝔽) 1 = (𝔽).one by lib_ring)

/-- **castZ(H₂(α, β)) = H₂(red α, red β).** -/
theorem cz_h2 (x : BijCount.P4) :
    castZ (𝔽) (IdealCnt11b.h2 x) = CountC11b.h2O m (RedO11.red m x.1) (RedO11.red m x.2) := by
  show castZ (𝔽) (2 * en x.1 + tr (ml (cj x.1) (ml ((0 : Int), (1 : Int)) x.2)) + 2 * en x.2) = _
  rw [RedO11.cz_add, RedO11.cz_add, RedO11.cz_mul, RedO11.cz_mul, RedO11.red_en, RedO11.red_en, cz_tr,
    RedO11.red_ml, RedO11.red_ml, red_cj, red_th]
  rfl

/-- **castZ(Q(c)) = Q(red c).** -/
theorem cz_Q (c : Int × Int) : castZ (𝔽) (Ideal11b.Q c) = CountC11b.qO m (RedO11.red m c) := by
  show castZ (𝔽) (2 * en c + tr (ml (cj c) ((0 : Int), (1 : Int))) + 2) = _
  rw [RedO11.cz_add, RedO11.cz_add, RedO11.cz_mul, RedO11.red_en, cz_tr, RedO11.red_ml, red_cj, red_th]
  rfl

/-- **Q(c) = 0 in O/p ⇒ Q(lift c) = p A.** -/
theorem q_lift (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) (h : CountC11b.qO m c = (𝔽).zero) :
    ∃ A : Int, Ideal11b.Q (LiftC11.lift m c) = ((2 * m + 1 + 1 + 1 : Nat) : Int) * A := by
  have z : castZ (𝔽) (Ideal11b.Q (LiftC11.lift m c)) = (𝔽).zero := by
    rw [cz_Q, LiftC11.red_lift]
    exact h
  obtain ⟨q, hq⟩ := HasseDavenport.castZ_zero_dvd (2 * m + 1 + 1) _ z
  exact ⟨q, hq⟩

/-- **H₂(x) = p N ⇒ H₂(red α, red β) = 0.** -/
theorem iso2 (N : Nat) (x : BijCount.P4) (hq : IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int)) :
    CountC11b.h2O m (RedO11.red m x.1) (RedO11.red m x.2) = (𝔽).zero := by
  rw [← cz_h2 m x, hq, RedO11.cz_mul, LiftC11.cz_p]
  lib_ring

end RedQ11

#print axioms RedQ11.cz_neg
#print axioms RedQ11.red_cj
#print axioms RedQ11.cz_tr
#print axioms RedQ11.red_th
#print axioms RedQ11.cz_h2
#print axioms RedQ11.cz_Q
#print axioms RedQ11.q_lift
#print axioms RedQ11.iso2
