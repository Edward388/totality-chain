/-
  lang/RootLift — a simple root over 𝔽_ℓ[y]/(h̄) lifts to a root sequence in ℤ_ℓ[y]/(H) (LGL P2d-0, T4, Tr23d-1:
  the embeddings of the tower). For a prime ℓ = j + 2, h̄ = h ++ [1] over ℤ/ℓ with lift H, an integer polynomial g
  whose reduction ḡ is separable (A ḡ + C ḡ' = 1) and a polynomial t̄ over ℤ/ℓ with ḡ(t̄(θ)) = 0 in 𝔽_ℓ[y]/(h̄):
      ∃ r, RootSeq ℓ g H r.                                                                         (root_lift)
  The start is a_0 = t (the lift of t̄) in ℤ[y]; Hensel (HenselTower.rootSeq_hensel) with u = C(a_0); the two
  congruences are read through π (RedEval).
    unit_at, pi_t, map_psi, g0_t, gu_t, rl_seq, root_lift
  Lean 4 core plus lang/UnramGal; proofs by hand (lib_ring), no axioms.
-/
import lang.UnramGal

namespace RootLift

open DetChain
open LibPoly (ev)
open LibInt (intR)
open Found.Mot57 (Ext)
open Found.Mot58 (addR mulR)
open NumField (ZP)
open ZPRing (T polyR nz)
open PDiv (cst)
open HenselTower (liftP)
open HenselPoly (derivP henselSeq)
open AdjRootZ (iota theta)
open PolQuotZ (qRing)

section
variable (j : Nat) (h : List (ZMod.Zp (j + 1)))

/-- **at a root of a separable ḡ, ḡ' is a unit** with inverse C. -/
theorem unit_at (g A C : List (ZMod.Zp (j + 1)))
    (hsep : Ext (ZMod.ring (j + 1)) (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A g) (mulR (ZMod.ring (j + 1)) C (derivP (ZMod.ring (j + 1)) g))) [(ZMod.ring (j + 1)).one])
    (y : PolQuotZ.QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (hy : ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (g.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) y = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero) :
    (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((derivP (ZMod.ring (j + 1)) g).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) y) (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (C.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) y) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).one := by
  have e1 : ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A g) (mulR (ZMod.ring (j + 1)) C (derivP (ZMod.ring (j + 1)) g))).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) y = ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ([(ZMod.ring (j + 1)).one].map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) y :=
    RootScale.ev_ext (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) y _ _ (FactorRoot.map_ext (ZMod.ring (j + 1)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) _ _ hsep)
  rw [RootScale.ev_ext (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) y _ _ (FactorRoot.map_addR (ZMod.ring (j + 1)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (mulR (ZMod.ring (j + 1)) A g) (mulR (ZMod.ring (j + 1)) C (derivP (ZMod.ring (j + 1)) g))),
    RootScale.ev_addR,
    RootScale.ev_ext (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) y _ _ (FactorRoot.map_mulR (ZMod.ring (j + 1)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) g A),
    RootScale.ev_ext (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) y _ _ (FactorRoot.map_mulR (ZMod.ring (j + 1)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (derivP (ZMod.ring (j + 1)) g) C),
    RootScale.ev_mulR, RootScale.ev_mulR, hy] at e1
  have e2 : ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ([(ZMod.ring (j + 1)).one].map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) y = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).one := by
    show (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add ((iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f (ZMod.ring (j + 1)).one) ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul y (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).one
    rw [(iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).one]
    lib_ring
  rw [e2] at e1
  have e3 : (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((derivP (ZMod.ring (j + 1)) g).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) y) (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (C.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) y)
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (A.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) y) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero) ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (C.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) y) (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((derivP (ZMod.ring (j + 1)) g).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) y)) := by
    lib_ring
  rw [e3]
  exact e1

/-- π(t) = t̄(θ) for the lift t of t̄. -/
theorem pi_t (t : List (ZMod.Zp (j + 1))) :
    (RedEval.piH j h).f (nz (HenselRed.liftL (j + 1) t)) = ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (t.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) := by
  show RedEval.piL j h (nz (HenselRed.liftL (j + 1) t)).1 = _
  rw [RedEval.piL_nz]
  show ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((HenselRed.liftL (j + 1) t).map (RedEval.psi j h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) = _
  rw [UnramGal.map_lift]

theorem map_psi (g : ZP) : g.map (RedEval.psi j h).f = (g.map (IntRed.rho (j + 1)).f).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f := by
  show g.map (fun a => (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f ((IntRed.rho (j + 1)).f a)) = _
  rw [SplitField.map_map']

/-- **g(t) ≡ 0 modulo (ℓ, H).** -/
theorem g0_t (g : ZP) (t : List (ZMod.Zp (j + 1)))
    (hr : ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((g.map (IntRed.rho (j + 1)).f).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (t.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero) :
    Exists fun c : T => Exists fun s : T =>
      ev polyR (liftP g) (nz (HenselRed.liftL (j + 1) t)) = polyR.add (polyR.mul (cst (Int.ofNat (j + 1 + 1))) c) (polyR.mul (nz (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) s) := by
  have hz : RedEval.piL j h (ev polyR (liftP g) (nz (HenselRed.liftL (j + 1) t))).1 = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero := by
    show (RedEval.piH j h).f (ev polyR (liftP g) (nz (HenselRed.liftL (j + 1) t))) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero
    rw [RedEval.pi_ev, pi_t, map_psi]
    exact hr
  obtain ⟨c, s, e⟩ := RedEval.ker_pi j h _ hz
  rw [CycSqf.nz_val] at e
  exact Exists.intro c (Exists.intro s e)

/-- **g'(t) C(t) ≡ 1 modulo (ℓ, H).** -/
theorem gu_t (g : ZP) (A C t : List (ZMod.Zp (j + 1)))
    (hsep : Ext (ZMod.ring (j + 1)) (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A (g.map (IntRed.rho (j + 1)).f)) (mulR (ZMod.ring (j + 1)) C (derivP (ZMod.ring (j + 1)) (g.map (IntRed.rho (j + 1)).f)))) [(ZMod.ring (j + 1)).one])
    (hr : ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((g.map (IntRed.rho (j + 1)).f).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (t.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero) :
    Exists fun d : T => Exists fun e : T =>
      polyR.mul (ev polyR (derivP polyR (liftP g)) (nz (HenselRed.liftL (j + 1) t)))
        (ev polyR (liftP (HenselRed.liftL (j + 1) C)) (nz (HenselRed.liftL (j + 1) t)))
        = polyR.add polyR.one (polyR.add (polyR.mul (cst (Int.ofNat (j + 1 + 1))) d) (polyR.mul (nz (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) e)) := by
  have hz : RedEval.piL j h (polyR.add (polyR.mul (ev polyR (derivP polyR (liftP g)) (nz (HenselRed.liftL (j + 1) t)))
      (ev polyR (liftP (HenselRed.liftL (j + 1) C)) (nz (HenselRed.liftL (j + 1) t)))) (polyR.neg polyR.one)).1 = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero := by
    show (RedEval.piH j h).f (polyR.add (polyR.mul (ev polyR (derivP polyR (liftP g)) (nz (HenselRed.liftL (j + 1) t)))
      (ev polyR (liftP (HenselRed.liftL (j + 1) C)) (nz (HenselRed.liftL (j + 1) t)))) (polyR.neg polyR.one)) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero
    rw [(RedEval.piH j h).add, (RedEval.piH j h).mul, (RedEval.piH j h).neg, (RedEval.piH j h).one, HenselInt.deriv_lift, RedEval.pi_ev, RedEval.pi_ev, pi_t,
      ← SepUnit.derivP_map intR (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (RedEval.psi j h), UnramGal.map_lift j h, map_psi,
      SepUnit.derivP_map (ZMod.ring (j + 1)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h),
      unit_at j h (g.map (IntRed.rho (j + 1)).f) A C hsep _ hr]
    lib_ring
  obtain ⟨d, e, he⟩ := RedEval.ker_pi j h _ hz
  rw [CycSqf.nz_val] at he
  refine Exists.intro d (Exists.intro e ?_)
  have e2 : polyR.mul (ev polyR (derivP polyR (liftP g)) (nz (HenselRed.liftL (j + 1) t)))
        (ev polyR (liftP (HenselRed.liftL (j + 1) C)) (nz (HenselRed.liftL (j + 1) t)))
      = polyR.add polyR.one (polyR.add (polyR.mul (ev polyR (derivP polyR (liftP g)) (nz (HenselRed.liftL (j + 1) t)))
        (ev polyR (liftP (HenselRed.liftL (j + 1) C)) (nz (HenselRed.liftL (j + 1) t)))) (polyR.neg polyR.one)) := by
    lib_ring
  rw [e2, he]

/-- Newton's sequence from t. -/
def rl_seq (g : ZP) (C t : List (ZMod.Zp (j + 1))) : Nat → ZP := fun N =>
  (henselSeq polyR (liftP g) (ev polyR (liftP (HenselRed.liftL (j + 1) C)) (nz (HenselRed.liftL (j + 1) t)))
    (nz (HenselRed.liftL (j + 1) t)) N).1

/-- **a simple root over 𝔽_ℓ[y]/(h̄) lifts to a root sequence of g in ℤ_ℓ[y]/(H).** -/
theorem root_lift (g : ZP) (A C t : List (ZMod.Zp (j + 1)))
    (hsep : Ext (ZMod.ring (j + 1)) (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A (g.map (IntRed.rho (j + 1)).f)) (mulR (ZMod.ring (j + 1)) C (derivP (ZMod.ring (j + 1)) (g.map (IntRed.rho (j + 1)).f)))) [(ZMod.ring (j + 1)).one])
    (hr : ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((g.map (IntRed.rho (j + 1)).f).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (t.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero) :
    AlgClos.RootSeq (j + 1 + 1) g (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])) (rl_seq j g C t) :=
  match g0_t j h g t hr, gu_t j h g A C t hsep hr with
  | ⟨c0, s0, hc⟩, ⟨d0, t0, hd⟩ =>
    HenselTower.rootSeq_hensel (j + 1 + 1) g (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])) (nz (HenselRed.liftL (j + 1) t)) _ c0 s0 d0 t0 hc hd

end

end RootLift

#print axioms RootLift.unit_at
#print axioms RootLift.pi_t
#print axioms RootLift.map_psi
#print axioms RootLift.g0_t
#print axioms RootLift.gu_t
#print axioms RootLift.rl_seq
#print axioms RootLift.root_lift
