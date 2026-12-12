/-
  lang/RootLiftU — a simple root over 𝔽_ℓ[y]/(h̄) with a given inverse of the derivative lifts to an explicit root
  sequence (LGL P2d-0, T4, Tr23e-5b: the embeddings j m of the tower must be functions, so the root sequence is
  written from computed data t̄, ū only). For a prime ℓ = j + 2, h̄ = h ++ [1] over ℤ/ℓ with lift H, an integer
  polynomial g and lists t, u over ℤ/ℓ with, in 𝔽_ℓ[y]/(h̄) (τ = t(θ), υ = u(θ)),
      ḡ(τ) = 0,   ḡ'(τ) υ = 1,
  Newton's sequence from the lift of t with the lift of u as approximate inverse is a root sequence:
      RootSeq ℓ g H (rlU g t u).                                                                       (root_liftU)
  As lang/RootLift.root_lift, with u in place of C(a_0) (gu_u: g'(t) u ≡ 1 modulo (ℓ, H) through π).
    gu_u, rlU, root_liftU
  Lean 4 core plus lang/RootLift; proofs by hand (lib_ring), no axioms.
-/
import lang.RootLift

namespace RootLiftU

open DetChain
open LibPoly (ev)
open LibInt (intR)
open NumField (ZP)
open ZPRing (T polyR nz)
open PDiv (cst)
open HenselTower (liftP)
open HenselPoly (derivP henselSeq)
open AdjRootZ (iota theta)
open PolQuotZ (qRing)

section
variable (j : Nat) (h : List (ZMod.Zp (j + 1)))

/-- **g'(t) u ≡ 1 modulo (ℓ, H).** -/
theorem gu_u (g : ZP) (t u : List (ZMod.Zp (j + 1)))
    (hu : (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul
      (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((derivP (ZMod.ring (j + 1)) (g.map (IntRed.rho (j + 1)).f)).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f)
        (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (t.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)))
      (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (u.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h))
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).one) :
    Exists fun d : T => Exists fun e : T =>
      polyR.mul (ev polyR (derivP polyR (liftP g)) (nz (HenselRed.liftL (j + 1) t))) (nz (HenselRed.liftL (j + 1) u))
        = polyR.add polyR.one (polyR.add (polyR.mul (cst (Int.ofNat (j + 1 + 1))) d) (polyR.mul (nz (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) e)) := by
  have hz : RedEval.piL j h (polyR.add (polyR.mul (ev polyR (derivP polyR (liftP g)) (nz (HenselRed.liftL (j + 1) t)))
      (nz (HenselRed.liftL (j + 1) u))) (polyR.neg polyR.one)).1 = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero := by
    show (RedEval.piH j h).f (polyR.add (polyR.mul (ev polyR (derivP polyR (liftP g)) (nz (HenselRed.liftL (j + 1) t)))
      (nz (HenselRed.liftL (j + 1) u))) (polyR.neg polyR.one)) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero
    rw [(RedEval.piH j h).add, (RedEval.piH j h).mul, (RedEval.piH j h).neg, (RedEval.piH j h).one, HenselInt.deriv_lift,
      RedEval.pi_ev, RootLift.pi_t j h t, RootLift.pi_t j h u,
      ← SepUnit.derivP_map intR (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (RedEval.psi j h), RootLift.map_psi,
      SepUnit.derivP_map (ZMod.ring (j + 1)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h),
      hu]
    lib_ring
  obtain ⟨d, e, he⟩ := RedEval.ker_pi j h _ hz
  rw [CycSqf.nz_val] at he
  refine Exists.intro d (Exists.intro e ?_)
  have e2 : polyR.mul (ev polyR (derivP polyR (liftP g)) (nz (HenselRed.liftL (j + 1) t))) (nz (HenselRed.liftL (j + 1) u))
      = polyR.add polyR.one (polyR.add (polyR.mul (ev polyR (derivP polyR (liftP g)) (nz (HenselRed.liftL (j + 1) t)))
        (nz (HenselRed.liftL (j + 1) u))) (polyR.neg polyR.one)) := by
    lib_ring
  rw [e2, he]

/-- Newton's sequence from t with approximate inverse u. -/
def rlU (g : ZP) (t u : List (ZMod.Zp (j + 1))) : Nat → ZP := fun N =>
  (henselSeq polyR (liftP g) (nz (HenselRed.liftL (j + 1) u)) (nz (HenselRed.liftL (j + 1) t)) N).1

/-- **an explicit root sequence from computed data.** -/
theorem root_liftU (g : ZP) (t u : List (ZMod.Zp (j + 1)))
    (hr : ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((g.map (IntRed.rho (j + 1)).f).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f)
      (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (t.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h))
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero)
    (hu : (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul
      (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((derivP (ZMod.ring (j + 1)) (g.map (IntRed.rho (j + 1)).f)).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f)
        (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (t.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)))
      (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (u.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h))
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).one) :
    AlgClos.RootSeq (j + 1 + 1) g (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])) (rlU j g t u) :=
  match RootLift.g0_t j h g t hr, gu_u j h g t u hu with
  | ⟨c0, s0, hc⟩, ⟨d0, t0, hd⟩ =>
    HenselTower.rootSeq_hensel (j + 1 + 1) g (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])) (nz (HenselRed.liftL (j + 1) t)) _ c0 s0 d0 t0 hc hd

end

end RootLiftU

#print axioms RootLiftU.gu_u
#print axioms RootLiftU.rlU
#print axioms RootLiftU.root_liftU
