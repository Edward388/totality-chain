/-
  lang/RedEval — reduction ℤ[y] → 𝔽_ℓ[y]/(h̄) as a ring map and its kernel (LGL P2d-0, T4, Tr23c-3a).
  For ℓ = j + 2 and h̄ = h ++ [1] over ℤ/ℓ, with ψ : ℤ → ℤ/ℓ → 𝔽_ℓ[y]/(h̄) and θ the class of y,
      π(x) = x̄(θ)   is a ring map ℤ[y] → 𝔽_ℓ[y]/(h̄),                                             (piH)
      π(g(a)) = ḡ(π a),   π(y) = θ,                                                               (pi_ev, pi_Y)
      π(X) = 0  ⇒  X = ℓ c + h_ℤ s  in ℤ[y],  h_ℤ the lift of h ++ [1].                         (ker_pi)
    psi, piL, piL_peq, piL_add, piL_mul, piL_cst, piL_nz, pi_add, pi_mul, pi_neg, piH, pi_ev, pi_Y, pi_pw, ker_pi
  Lean 4 core plus lang/FrobOrbit; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobOrbit

namespace RedEval

open DetChain
open LibPoly (ev)
open LibInt (intR)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm)
open Found.Mot58 (mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open NumField (ZP PEq mulZ addZ cf)
open ZPRing (T polyR nz)
open PDiv (cst)
open HenselTower (liftP)
open AdjRootZ (iota theta)
open PolQuotZ (qRing)

section
variable (j : Nat) (h : List (ZMod.Zp (j + 1)))

/-- ℤ → ℤ/ℓ → 𝔽_ℓ[y]/(h ++ [1]). -/
def psi : RHom intR (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) :=
  SplitRing.compH (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (IntRed.rho (j + 1))

/-- x ↦ x̄(θ) on integer lists. -/
def piL (x : ZP) : PolQuotZ.QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h :=
  ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (x.map (psi j h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)

theorem piL_peq (p q : ZP) (hpq : PEq p q) : piL j h p = piL j h q := by
  have he : Ext intR p q := fun i => (KronMap.cf_eq p i).symm.trans ((hpq i).trans (KronMap.cf_eq q i))
  exact RootScale.ev_ext _ _ _ _ (FactorRoot.map_ext intR _ (psi j h) p q he)

theorem piL_add (p q : ZP) :
    piL j h (addZ p q) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add (piL j h p) (piL j h q) := by
  show ev _ ((addZ p q).map (psi j h).f) _ = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (p.map (psi j h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h))
    (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (q.map (psi j h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h))
  rw [KronMap.addZ_eq, RootScale.ev_ext _ _ _ _ (FactorRoot.map_addR intR _ (psi j h) p q), RootScale.ev_addR]

theorem piL_mul (p q : ZP) :
    piL j h (mulZ p q) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (piL j h p) (piL j h q) := by
  show ev _ ((mulZ p q).map (psi j h).f) _ = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (p.map (psi j h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h))
    (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (q.map (psi j h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h))
  rw [KronMap.mulZ_eq, RootScale.ev_ext _ _ _ _ (FactorRoot.map_mulR intR _ (psi j h) q p), RootScale.ev_mulR]

theorem piL_cst (c : Int) : piL j h [c] = (psi j h).f c := by
  show (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add ((psi j h).f c)
    ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)
      (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero) = _
  lib_ring

theorem piL_nz (p : ZP) : piL j h (nz p).1 = piL j h p := piL_peq j h _ _ (ZPDeg2.cf_trim p)

theorem pi_add (a b : T) : piL j h (polyR.add a b).1
    = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add (piL j h a.1) (piL j h b.1) :=
  (piL_nz j h _).trans (piL_add j h _ _)

theorem pi_mul (a b : T) : piL j h (polyR.mul a b).1
    = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (piL j h a.1) (piL j h b.1) :=
  (piL_nz j h _).trans (piL_mul j h _ _)

theorem pi_zero : piL j h polyR.zero.1 = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero := rfl

theorem pi_neg (a : T) : piL j h (polyR.neg a).1
    = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).neg (piL j h a.1) := by
  have e0 : polyR.add (polyR.neg a) a = polyR.zero := by lib_ring
  have e1 := pi_add j h (polyR.neg a) a
  rw [e0, pi_zero] at e1
  have e2 : piL j h (polyR.neg a).1 = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add
      ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add (piL j h (polyR.neg a).1) (piL j h a.1))
      ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).neg (piL j h a.1)) := by lib_ring
  rw [e2, ← e1]
  lib_ring

/-- **reduction ℤ[y] → 𝔽_ℓ[y]/(h ++ [1]) as a ring map.** -/
def piH : RHom polyR (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) where
  f x := piL j h x.1
  add := pi_add j h
  mul := pi_mul j h
  neg := pi_neg j h
  zero := pi_zero j h
  one := (piL_nz j h [1]).trans ((piL_cst j h 1).trans (psi j h).one)

theorem pi_cst (c : Int) : (piH j h).f (cst c) = (psi j h).f c := (piL_nz j h [c]).trans (piL_cst j h c)

/-- **π(g(a)) = ḡ(π a).** -/
theorem pi_ev (a : T) : ∀ g : ZP,
    (piH j h).f (ev polyR (liftP g) a) = ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (g.map (psi j h).f) ((piH j h).f a)
  | [] => (piH j h).zero
  | c :: g => by
    show (piH j h).f (polyR.add (cst c) (polyR.mul a (ev polyR (liftP g) a)))
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add ((psi j h).f c) ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul ((piH j h).f a) (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (g.map (psi j h).f) ((piH j h).f a)))
    rw [(piH j h).add, (piH j h).mul, pi_ev a g, pi_cst]

theorem pi_Y : (piH j h).f CycAut.Y = theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h := by
  show piL j h (nz [0, 1]).1 = _
  rw [piL_nz]
  show (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add ((psi j h).f intR.zero)
    ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)
      ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add ((psi j h).f intR.one)
        ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)
          (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero))) = _
  rw [(psi j h).zero, (psi j h).one]
  lib_ring

theorem rhom_pw {A B : Type} {KA : CRing A} {KB : CRing B} (φ : RHom KA KB) (x : A) :
    ∀ n, φ.f (Frobenius.pw KA x n) = Frobenius.pw KB (φ.f x) n
  | 0 => φ.one
  | n + 1 => by
    show φ.f (KA.mul (Frobenius.pw KA x n) x) = KB.mul (Frobenius.pw KB (φ.f x) n) (φ.f x)
    rw [φ.mul, rhom_pw φ x n]

/-- **the kernel of π is (ℓ, h_ℤ)**: π(X) = 0 ⇒ X = ℓ c + h_ℤ s in ℤ[y]. -/
theorem ker_pi (X : ZP) (hX : piL j h X = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero) :
    Exists fun c : T => Exists fun s : T =>
      nz X = polyR.add (polyR.mul (cst (Int.ofNat (j + 1 + 1))) c)
        (polyR.mul (nz (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) s) := by
  have e0 : piL j h X = ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)
      ((X.map (IntRed.rho (j + 1)).f).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f)
      (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) := by
    show ev _ (X.map (fun a => (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f ((IntRed.rho (j + 1)).f a))) _ = _
    rw [SplitField.map_map']
  rw [e0, AdjRootZ.ev_class] at hX
  have h1 := congrArg Subtype.val hX
  have h2 : PolQuotZ.red (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h
      (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (X.map (IntRed.rho (j + 1)).f))
      = PolQuotZ.red (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).zero := h1
  rw [PolQuotZ.red_short _ _ h (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).zero (Nat.zero_le _)] at h2
  have hs := PolQuotZ.red_spec (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h
    (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (X.map (IntRed.rho (j + 1)).f))
  rw [h2, show PolQuotZ.Gm (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h
    = mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h ++ [(ZMod.ring (j + 1)).one]) from rfl] at hs
  generalize (MonicDiv.divM (ZMod.ring (j + 1)) h
    (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (X.map (IntRed.rho (j + 1)).f)).1).1 = qd at hs
  have hs2 : mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (X.map (IntRed.rho (j + 1)).f)
      = mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (mulR (ZMod.ring (j + 1)) qd (h ++ [(ZMod.ring (j + 1)).one])) := by
    rw [HenselDeg.mk_mul]
    exact hs.trans (by lib_ring)
  have hpe : NumField.PEqMod (Int.ofNat (j + 1 + 1)) X
      (mulZ (HenselRed.liftL (j + 1) qd) (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) := fun i => by
    apply HenselRed.cong_of_red
    rw [HenselRed.red_cf, HenselRed.red_mul, HenselRed.lift_map, HenselRed.lift_map]
    exact ((ext_mk _ (ZpField.zTest (j + 1)) _) i).symm.trans
      ((congrArg (fun x : PolT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) => coef (ZMod.ring (j + 1)) x.1 i) hs2).trans
        ((ext_mk _ (ZpField.zTest (j + 1)) _) i))
  obtain ⟨x, hx⟩ := HenselInt.nz_mod _ _ _ hpe
  rw [CycAut.nz_mul] at hx
  refine Exists.intro x (Exists.intro (nz (HenselRed.liftL (j + 1) qd)) ?_)
  rw [hx]
  lib_ring

end

end RedEval

#print axioms RedEval.psi
#print axioms RedEval.piL
#print axioms RedEval.piL_peq
#print axioms RedEval.piL_add
#print axioms RedEval.piL_mul
#print axioms RedEval.piL_cst
#print axioms RedEval.piL_nz
#print axioms RedEval.pi_add
#print axioms RedEval.pi_mul
#print axioms RedEval.pi_zero
#print axioms RedEval.pi_neg
#print axioms RedEval.piH
#print axioms RedEval.pi_cst
#print axioms RedEval.pi_ev
#print axioms RedEval.pi_Y
#print axioms RedEval.rhom_pw
#print axioms RedEval.ker_pi
