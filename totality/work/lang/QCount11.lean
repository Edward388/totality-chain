/-
  lang/QCount11 — T51 / G4 (b2), (E1b uniform) row 2 helper: **#{c ∈ O/p : Q(c) = 0} = p − χ(−11)**, where
  Q(c) = 2 N c + Tr(c̄ θ) + 2 (lang/CountC11b.qO).  The affine bijection c ↦ d = 2c̄ + θ̄ of O/p (p odd) has
  N d = 2 Q(c) − 1 (nrm_phi), so Q(c) = 0 ⇔ N d = −1, and the count is lang/NormCount11.count_neg_one.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CountC11b
import lang.NormCount11
import lib.RingTac

namespace QCount11

open FTAChain ZMod YMChain FiniteRecChain QChar
open LibRing (castZ)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- d = 2c̄ + θ̄. -/
def phi (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1) :=
  ((𝔽).add ((𝔽).mul (CountP.two m) ((𝔽).add c.1 c.2)) (𝔽).one, (𝔽).add ((𝔽).neg ((𝔽).mul (CountP.two m) c.2)) ((𝔽).neg (𝔽).one))

/-- c = conj((d − θ̄)/2), with h = 1/2. -/
def psi (h : Zp (2 * m + 1 + 1)) (d : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1) :=
  ((𝔽).mul h ((𝔽).add d.1 d.2), (𝔽).neg ((𝔽).mul h ((𝔽).add d.2 (𝔽).one)))

theorem nrm_phi (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :
    NormCount11.nrm m (phi m c) = (𝔽).add ((𝔽).mul (CountP.two m) (CountC11b.qO m c)) ((𝔽).neg (𝔽).one) := by
  obtain ⟨c1, c2⟩ := c
  unfold CountP.two
  show ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).one) ((𝔽).one)) ((𝔽).add c1 c2)) ((𝔽).one)) ((𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).one) ((𝔽).one)) ((𝔽).add c1 c2)) ((𝔽).one))) ((𝔽).mul ((𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).one) ((𝔽).one)) ((𝔽).add c1 c2)) ((𝔽).one)) ((𝔽).add ((𝔽).neg ((𝔽).mul ((𝔽).add ((𝔽).one) ((𝔽).one)) c2)) ((𝔽).neg ((𝔽).one))))) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).add ((𝔽).neg ((𝔽).mul ((𝔽).add ((𝔽).one) ((𝔽).one)) c2)) ((𝔽).neg ((𝔽).one))) ((𝔽).add ((𝔽).neg ((𝔽).mul ((𝔽).add ((𝔽).one) ((𝔽).one)) c2)) ((𝔽).neg ((𝔽).one))))))
    = ((𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).one) ((𝔽).one)) ((𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) ((𝔽).add ((𝔽).add ((𝔽).mul c1 c1) ((𝔽).mul c1 c2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c2 c2)))) ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) ((𝔽).add ((𝔽).mul ((𝔽).add c1 c2) ((𝔽).zero)) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).neg c2) ((𝔽).one)))))) ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).add c1 c2) ((𝔽).one)) ((𝔽).mul ((𝔽).neg c2) ((𝔽).zero))) ((𝔽).mul ((𝔽).neg c2) ((𝔽).one))))) (castZ (𝔽) 2))) ((𝔽).neg ((𝔽).one)))
  lib_ring

theorem psi_phi (h : Zp (2 * m + 1 + 1)) (hu : (𝔽).mul h (CountP.two m) = (𝔽).one) (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :
    psi m h (phi m c) = c := by
  obtain ⟨c1, c2⟩ := c
  refine Prod.ext ?_ ?_
  · show (𝔽).mul h ((𝔽).add ((𝔽).add ((𝔽).mul (CountP.two m) ((𝔽).add c1 c2)) (𝔽).one)
        ((𝔽).add ((𝔽).neg ((𝔽).mul (CountP.two m) c2)) ((𝔽).neg (𝔽).one))) = c1
    calc _ = (𝔽).mul ((𝔽).mul h (CountP.two m)) c1 := by lib_ring
      _ = c1 := by rw [hu]; lib_ring
  · show (𝔽).neg ((𝔽).mul h ((𝔽).add ((𝔽).add ((𝔽).neg ((𝔽).mul (CountP.two m) c2)) ((𝔽).neg (𝔽).one)) (𝔽).one)) = c2
    calc _ = (𝔽).mul ((𝔽).mul h (CountP.two m)) c2 := by lib_ring
      _ = c2 := by rw [hu]; lib_ring

theorem phi_psi (h : Zp (2 * m + 1 + 1)) (hu : (𝔽).mul h (CountP.two m) = (𝔽).one) (d : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :
    phi m (psi m h d) = d := by
  obtain ⟨d1, d2⟩ := d
  refine Prod.ext ?_ ?_
  · show (𝔽).add ((𝔽).mul (CountP.two m) ((𝔽).add ((𝔽).mul h ((𝔽).add d1 d2)) ((𝔽).neg ((𝔽).mul h ((𝔽).add d2 (𝔽).one))))) (𝔽).one = d1
    calc _ = (𝔽).add ((𝔽).mul ((𝔽).mul h (CountP.two m)) ((𝔽).add d1 ((𝔽).neg (𝔽).one))) (𝔽).one := by lib_ring
      _ = d1 := by rw [hu]; lib_ring
  · show (𝔽).add ((𝔽).neg ((𝔽).mul (CountP.two m) ((𝔽).neg ((𝔽).mul h ((𝔽).add d2 (𝔽).one))))) ((𝔽).neg (𝔽).one) = d2
    calc _ = (𝔽).add ((𝔽).mul ((𝔽).mul h (CountP.two m)) ((𝔽).add d2 (𝔽).one)) ((𝔽).neg (𝔽).one) := by lib_ring
      _ = d2 := by rw [hu]; lib_ring

/-- [N(φ c) = −1] = [Q(c) = 0]. -/
theorem delta_phi (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :
    delta LibInt.intR (NormCount11.nrm m (phi m c)) ((𝔽).neg (𝔽).one) = delta LibInt.intR (CountC11b.qO m c) (𝔽).zero := by
  rw [nrm_phi]
  by_cases hq : CountC11b.qO m c = (𝔽).zero
  · rw [Pairs.dg_one _ _ hq, Pairs.dg_one _ _ (by rw [hq]; lib_ring)]
  · rw [Pairs.dg_zero _ _ hq]
    refine Pairs.dg_zero _ _ (fun e => hq ?_)
    have z : (𝔽).mul (CountP.two m) (CountC11b.qO m c) = (𝔽).zero := by
      calc _ = (𝔽).add ((𝔽).add ((𝔽).mul (CountP.two m) (CountC11b.qO m c)) ((𝔽).neg (𝔽).one)) (𝔽).one := by lib_ring
        _ = (𝔽).zero := by rw [e]; lib_ring
    rcases G4Gen.mul_eq_zero m hpr _ _ z with z1 | z1
    · exact absurd z1 (CountP.two_nz m hpr)
    · exact z1

/-- **#{Q(c) = 0} = p − χ(−11).** -/
theorem count_q (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11 : CountP.eleven m ≠ (𝔽).zero) :
    sumK LibInt.intR (fun c => delta LibInt.intR (CountC11b.qO m c) (𝔽).zero) (Pairs.pL m)
      = ((2 * m + 1 + 1 + 1 : Nat) : Int) - chi m ((𝔽).neg (CountP.eleven m)) := by
  have hu : (𝔽).mul (Frobenius.pw (𝔽) (CountP.two m) (2 * m + 1)) (CountP.two m) = (𝔽).one :=
    inv_exists (2 * m + 1) hpr (CountP.two m) (CountP.two_nz m hpr)
  rw [← sumK_ext LibInt.intR _ _ (delta_phi m hpr),
    reindex LibInt.intR (Pairs.pL m) (Pairs.complete_prod m) (phi m) (psi m (Frobenius.pw (𝔽) (CountP.two m) (2 * m + 1)))
      (psi_phi m _ hu) (phi_psi m _ hu) (fun d => delta LibInt.intR (NormCount11.nrm m d) ((𝔽).neg (𝔽).one))]
  exact NormCount11.count_neg_one m hpr h11

end QCount11

#print axioms QCount11.phi
#print axioms QCount11.psi
#print axioms QCount11.nrm_phi
#print axioms QCount11.psi_phi
#print axioms QCount11.phi_psi
#print axioms QCount11.delta_phi
#print axioms QCount11.count_q
