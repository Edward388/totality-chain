/-
  lang/SplitAsm11 — T51 / G4 (b2), (E1b uniform) step (U1′) at a split prime, assembled in O/p: with a root r of
  r² − r + 3 = 0 in 𝔽_p and e (1 − 2r) = 1, the bijection Φ = (φ₁, φ₂) : O/p → 𝔽_p × 𝔽_p (lang/SplitPhi11) carries
  the count of lang/CountC11 to lang/SplitCnt11.cnt.  **Every (α, β) ≠ 0 in (O/p)² with N α + N β = 0 lies in exactly
  one of the p − 1 ideals I_c (N c = −1) and the two π-ideals {φ₁ α = φ₂ β = 0}, {φ₂ α = φ₁ β = 0}**:
    Σ_c [N c = −1] [c β = α] + [φ₁ α = 0 ∧ φ₂ β = 0] + [φ₂ α = 0 ∧ φ₁ β = 0] = 1.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.SplitCnt11
import lang.SplitPhi11
import lang.CountC11
import lib.RingTac
import lib.IntRing

namespace SplitAsm11

open FTAChain ZMod YMChain FiniteRecChain
open LibRing (castZ)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

abbrev V := Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)

def Phi (r : Zp (2 * m + 1 + 1)) (x : V m) : V m := (SplitPhi11.phi1 (𝔽) r x, SplitPhi11.phi2 (𝔽) r x)

def Psi (r e : Zp (2 * m + 1 + 1)) (d : V m) : V m :=
  ((𝔽).add d.1 ((𝔽).neg ((𝔽).mul ((𝔽).mul e ((𝔽).add d.2 ((𝔽).neg d.1))) r)), (𝔽).mul e ((𝔽).add d.2 ((𝔽).neg d.1)))

theorem psi_phi (r e : Zp (2 * m + 1 + 1)) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one)
    (x : V m) : Psi m r e (Phi m r x) = x := by
  obtain ⟨h2, h1⟩ := SplitPhi11.phi_inv (𝔽) r e he x
  exact Prod.ext h1.symm h2.symm

theorem phi_psi (r e : Zp (2 * m + 1 + 1)) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one)
    (d : V m) : Phi m r (Psi m r e d) = d := by
  obtain ⟨d1, d2⟩ := d
  refine Prod.ext ?_ ?_
  · show (𝔽).add ((𝔽).add d1 ((𝔽).neg ((𝔽).mul ((𝔽).mul e ((𝔽).add d2 ((𝔽).neg d1))) r)))
        ((𝔽).mul ((𝔽).mul e ((𝔽).add d2 ((𝔽).neg d1))) r) = d1
    lib_ring
  · show (𝔽).add ((𝔽).add d1 ((𝔽).neg ((𝔽).mul ((𝔽).mul e ((𝔽).add d2 ((𝔽).neg d1))) r)))
        ((𝔽).mul ((𝔽).mul e ((𝔽).add d2 ((𝔽).neg d1))) ((𝔽).add (𝔽).one ((𝔽).neg r))) = d2
    calc _ = (𝔽).add d1 ((𝔽).mul ((𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r))) ((𝔽).add d2 ((𝔽).neg d1))) := by lib_ring
      _ = d2 := by rw [he]; lib_ring

/-- δ is preserved by the bijection Φ. -/
theorem delta_phi (r e : Zp (2 * m + 1 + 1)) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one)
    (x y : V m) : delta LibInt.intR x y = delta LibInt.intR (Phi m r x) (Phi m r y) := by
  by_cases h : x = y
  · rw [Pairs.dg_one _ _ h, Pairs.dg_one _ _ (by rw [h])]
  · rw [Pairs.dg_zero _ _ h, Pairs.dg_zero _ _ (fun k => h (by rw [← psi_phi m r e he x, k, psi_phi m r e he y]))]

/-- each summand, in Φ-coordinates. -/
theorem term (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero)
    (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (a b c : V m) :
    (LibInt.intR).mul (CountC11.wc m c) (delta LibInt.intR (CUnique11.mO m c b) a)
      = SplitCnt11.T m (Phi m r a).1 (Phi m r a).2 (Phi m r b).1 (Phi m r b).2 (Phi m r c).1 (Phi m r c).2 := by
  have hw : CountC11.wc m c = SplitCnt11.dl m ((𝔽).add ((𝔽).mul (Phi m r c).1 (Phi m r c).2) (𝔽).one) (𝔽).zero := by
    unfold CountC11.wc
    rw [show CUnique11.nO m c = (𝔽).mul (Phi m r c).1 (Phi m r c).2 from SplitPhi11.phi_norm (𝔽) r hr c]
  have hd : delta LibInt.intR (CUnique11.mO m c b) a
      = SplitCnt11.dl m ((𝔽).mul (Phi m r c).1 (Phi m r b).1) (Phi m r a).1
        * SplitCnt11.dl m ((𝔽).mul (Phi m r c).2 (Phi m r b).2) (Phi m r a).2 := by
    rw [delta_phi m r e he, Pairs.delta_pair]
    show delta LibInt.intR (SplitPhi11.phi1 (𝔽) r (SplitPhi11.mO (𝔽) c b)) (Phi m r a).1
        * delta LibInt.intR (SplitPhi11.phi2 (𝔽) r (SplitPhi11.mO (𝔽) c b)) (Phi m r a).2 = _
    rw [SplitPhi11.phi1_mul (𝔽) r hr, SplitPhi11.phi2_mul (𝔽) r hr]
    rfl
  rw [hw, hd]
  rfl

/-- **the split count in O/p.** -/
theorem split_asm (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero)
    (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one)
    (a b : V m) (hN : (𝔽).add (CUnique11.nO m a) (CUnique11.nO m b) = (𝔽).zero)
    (hne : ¬ (a = ((𝔽).zero, (𝔽).zero) ∧ b = ((𝔽).zero, (𝔽).zero))) :
    sumK LibInt.intR (fun c => (LibInt.intR).mul (CountC11.wc m c) (delta LibInt.intR (CUnique11.mO m c b) a)) (Pairs.pL m)
      + SplitCnt11.dz m (Phi m r a).1 (Phi m r b).2 + SplitCnt11.dz m (Phi m r a).2 (Phi m r b).1 = 1 := by
  rw [sumK_ext LibInt.intR _ _ (term m r e hr he a b),
    reindex LibInt.intR (Pairs.pL m) (Pairs.complete_prod m) (Phi m r) (Psi m r e) (psi_phi m r e he) (phi_psi m r e he)
      (fun d => SplitCnt11.T m (Phi m r a).1 (Phi m r a).2 (Phi m r b).1 (Phi m r b).2 d.1 d.2)]
  unfold Pairs.pL
  rw [Pairs.sum_prodL]
  refine SplitCnt11.split_count m hpr _ _ _ _ ?_ ?_
  · rw [show (𝔽).mul (Phi m r a).1 (Phi m r a).2 = CUnique11.nO m a from (SplitPhi11.phi_norm (𝔽) r hr a).symm,
      show (𝔽).mul (Phi m r b).1 (Phi m r b).2 = CUnique11.nO m b from (SplitPhi11.phi_norm (𝔽) r hr b).symm]
    exact hN
  · intro ⟨z1, z2, z3, z4⟩
    have za : Phi m r a = ((𝔽).zero, (𝔽).zero) := Prod.ext z1 z2
    have zb : Phi m r b = ((𝔽).zero, (𝔽).zero) := Prod.ext z3 z4
    have p0 : Psi m r e ((𝔽).zero, (𝔽).zero) = ((𝔽).zero, (𝔽).zero) :=
      Prod.ext (by show (𝔽).add (𝔽).zero ((𝔽).neg ((𝔽).mul ((𝔽).mul e ((𝔽).add (𝔽).zero ((𝔽).neg (𝔽).zero))) r)) = (𝔽).zero; lib_ring)
        (by show (𝔽).mul e ((𝔽).add (𝔽).zero ((𝔽).neg (𝔽).zero)) = (𝔽).zero; lib_ring)
    exact hne ⟨by rw [← psi_phi m r e he a, za, p0], by rw [← psi_phi m r e he b, zb, p0]⟩

end SplitAsm11

#print axioms SplitAsm11.Phi
#print axioms SplitAsm11.Psi
#print axioms SplitAsm11.psi_phi
#print axioms SplitAsm11.phi_psi
#print axioms SplitAsm11.delta_phi
#print axioms SplitAsm11.term
#print axioms SplitAsm11.split_asm
