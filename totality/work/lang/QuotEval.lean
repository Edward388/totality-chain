/-
  lang/QuotEval — the universal property of S[y]/(G) (LGL P2d-0, T4, splitting ring). For a ring map φ : S → B and
  b ∈ B with G(b) = 0 (G = h ++ [1], coefficients through φ), evaluation at b
      σ_b : S[y]/(G) → B,   class of p ↦ p(b),
  is a ring map with σ_b(θ) = b and σ_b ∘ ι = φ. Each root θ_k of G in a splitting ring gives the conjugate σ_k.
    ev_cg, sigma, sig_qred, sigH, sig_theta, sig_iota
  Lean 4 core plus lang/EvalNorm; proofs by hand (lib_ring), no axioms.
-/
import lang.EvalNorm

namespace QuotEval

open DetChain
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT mk polRing)
open FactorRoot (EV EV_mk EV_C)
open PolQuot (Cg)
open PolQuotZ (QT qRing qred red red_cg Gm)
open AdjRootZ (iota theta)
open EvalNorm (evH)

variable {S B : Type} (K : CRing S) (Z : ZTest K) (L : CRing B) (φ : RHom K L) (h : List S) (b : B)

theorem ev_G (hb : ev L ((h ++ [K.one]).map φ.f) b = L.zero) : (evH K L φ Z b).f (Gm K Z h) = L.zero :=
  (EV_mk K L φ Z b (h ++ [K.one])).trans hb

/-- evaluation is constant on classes modulo G. -/
theorem ev_cg (hb : ev L ((h ++ [K.one]).map φ.f) b = L.zero) (x y : PolT K Z) (hc : Cg (polRing K Z) (Gm K Z h) x y) :
    (evH K L φ Z b).f x = (evH K L φ Z b).f y := by
  cases hc with
  | intro s hs =>
    rw [hs, (evH K L φ Z b).add, (evH K L φ Z b).mul, ev_G K Z L φ h b hb]
    lib_ring

/-- σ_b(a) = a(b). -/
def sigma (a : QT K Z h) : B := (evH K L φ Z b).f a.1

theorem sig_qred (hb : ev L ((h ++ [K.one]).map φ.f) b = L.zero) (x : PolT K Z) : sigma K Z L φ h b (qred K Z h x) = (evH K L φ Z b).f x :=
  ev_cg K Z L φ h b hb _ _ (red_cg K Z h x)

/-- **σ_b is a ring map.** -/
def sigH (hb : ev L ((h ++ [K.one]).map φ.f) b = L.zero) : RHom (qRing K Z h) L where
  f := sigma K Z L φ h b
  add a c := (sig_qred K Z L φ h b hb _).trans ((evH K L φ Z b).add a.1 c.1)
  mul a c := (sig_qred K Z L φ h b hb _).trans ((evH K L φ Z b).mul a.1 c.1)
  neg a := (sig_qred K Z L φ h b hb _).trans ((evH K L φ Z b).neg a.1)
  zero := (sig_qred K Z L φ h b hb _).trans (evH K L φ Z b).zero
  one := (sig_qred K Z L φ h b hb _).trans (evH K L φ Z b).one

/-- **σ_b(θ) = b.** -/
theorem sig_theta (hb : ev L ((h ++ [K.one]).map φ.f) b = L.zero) : sigma K Z L φ h b (theta K Z h) = b := by
  rw [show theta K Z h = qred K Z h (mk K Z [K.zero, K.one]) from rfl, sig_qred K Z L φ h b hb]
  show EV K L φ Z b (mk K Z [K.zero, K.one]) = b
  rw [EV_mk]
  show L.add (φ.f K.zero) (L.mul b (L.add (φ.f K.one) (L.mul b L.zero))) = b
  rw [φ.zero, φ.one]
  lib_ring

/-- **σ_b ∘ ι = φ.** -/
theorem sig_iota (hb : ev L ((h ++ [K.one]).map φ.f) b = L.zero) (c : S) : sigma K Z L φ h b ((iota K Z h).f c) = φ.f c :=
  (sig_qred K Z L φ h b hb (mk K Z [c])).trans (EV_C K L φ Z b c)

end QuotEval

#print axioms QuotEval.ev_G
#print axioms QuotEval.ev_cg
#print axioms QuotEval.sig_qred
#print axioms QuotEval.sigH
#print axioms QuotEval.sig_theta
#print axioms QuotEval.sig_iota
