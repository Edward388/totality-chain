/-
  lang/EvalNorm — evaluating the Trager norm (LGL P2d-0, T4, compositum step). Let φ : K → L be a ring map of
  rings with zero tests, G = h ++ [1] monic of degree m, K0 = K[y]/(G), G' = φ(h) ++ [1], Q' = L[y]/(G') and z ∈ L.
  Evaluation x ↦ z on K[x] → L and x ↦ ι'(z) on K0[x] → Q' (coefficients through lang/QuotMap.psi) is a map of
  coordinate systems from K0[x] over K[x] (lang/PolCoord) to Q' over L (lang/NormZero.quotCS), so
      N_(Q'/L)(g(z)) = (N_(K0[x]/K[x]) g)(z),                                                  (norm_eval)
  and if the norm of g vanishes at z, g(z) ∈ Q' has no unit Bezout combination with G':     (zero_eval)
      (N g)(z) = 0,  a G' + b ĝ = c,  c c' = 1   ⇒   False   (ĝ any representative of g(z)).
    evH, coord_ev, norm_eval, zero_eval
  Lean 4 core plus lang/QuotMap, lang/NormZero and lang/NormMap; proofs by hand (lib_ring), no axioms.
-/
import lang.QuotMap
import lang.NormZero
import lang.NormMap

namespace EvalNorm

open DetChain
open DetN (len_map')
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT mk polRing)
open FactorRoot (EV EV_add EV_mul EV_C)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota theta)
open NormAbs (CoordSys normA)
open QuotMap (psi quotMapH coord_psi psi_theta)

/-- **evaluation at s through φ is a ring map** K[x] → L. -/
def evH {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (Z : ZTest K) (s : T) : RHom (polRing K Z) L where
  f := EV K L φ Z s
  add := EV_add K L φ Z s
  mul := EV_mul K L φ Z s
  neg X := by
    have e : L.add (EV K L φ Z s X) (EV K L φ Z s ((polRing K Z).neg X)) = L.zero := by
      rw [← EV_add, (polRing K Z).add_neg]
      rfl
    have e2 : EV K L φ Z s ((polRing K Z).neg X)
        = L.add (L.add (EV K L φ Z s X) (EV K L φ Z s ((polRing K Z).neg X))) (L.neg (EV K L φ Z s X)) := by
      lib_ring
    rw [e2, e, L.zero_add]
  zero := rfl
  one := (EV_C K L φ Z s K.one).trans φ.one

variable {S T : Type} (K : CRing S) (Z : ZTest K) (L : CRing T) (ZL : ZTest L) (φ : RHom K L) (h : List S)
  (Zq : ZTest (qRing K Z h)) (z : T)

/-- coord'_i of an evaluated polynomial. -/
theorem coord_ev (i : Nat) : ∀ l : List (QT K Z h),
    MulMat.coord L ZL (h.map φ.f) i (ev (qRing L ZL (h.map φ.f)) (l.map (psi K Z L ZL φ h)) ((iota L ZL (h.map φ.f)).f z))
      = ev L ((l.map (MulMat.coord K Z h i)).map φ.f) z
  | [] => MulMat.coord_zero L ZL (h.map φ.f) i
  | a :: l => by
    show MulMat.coord L ZL (h.map φ.f) i ((qRing L ZL (h.map φ.f)).add (psi K Z L ZL φ h a)
        ((qRing L ZL (h.map φ.f)).mul ((iota L ZL (h.map φ.f)).f z)
          (ev (qRing L ZL (h.map φ.f)) (l.map (psi K Z L ZL φ h)) ((iota L ZL (h.map φ.f)).f z))))
      = L.add (φ.f (MulMat.coord K Z h i a)) (L.mul z (ev L ((l.map (MulMat.coord K Z h i)).map φ.f) z))
    rw [MulMat.coord_add, MulMat.coord_scal, coord_psi, coord_ev i l]

/-- the evaluation K0[x] → Q'. -/
def evA : RHom (polRing (qRing K Z h) Zq) (qRing L ZL (h.map φ.f)) :=
  evH (qRing K Z h) (qRing L ZL (h.map φ.f)) (quotMapH K Z L ZL φ h) Zq ((iota L ZL (h.map φ.f)).f z)

/-- **N_(Q'/L)(g(z)) = (N g)(z).** -/
theorem norm_eval (g : PolT (qRing K Z h) Zq) :
    normA (NormZero.quotCS L ZL (h.map φ.f)) ((evA K Z L ZL φ h Zq z).f g)
      = (evH K L φ Z z).f (normA (PolCoord.polCS K Z h Zq) g) :=
  NormMap.norm_map (PolCoord.polCS K Z h Zq) (NormZero.quotCS L ZL (h.map φ.f)) (evH K L φ Z z)
    (evA K Z L ZL φ h Zq z)
    ((EV_C (qRing K Z h) (qRing L ZL (h.map φ.f)) (quotMapH K Z L ZL φ h) Zq _ (theta K Z h)).trans
      (psi_theta K Z L ZL φ h))
    (len_map' φ.f h)
    (fun i g => by
      show MulMat.coord L ZL (h.map φ.f) i
          (ev (qRing L ZL (h.map φ.f)) (g.1.map (psi K Z L ZL φ h)) ((iota L ZL (h.map φ.f)).f z))
        = EV K L φ Z z (mk K Z (g.1.map (MulMat.coord K Z h i)))
      rw [coord_ev, FactorRoot.EV_mk])
    g

/-- **a zero of the norm at z excludes a unit Bezout combination** of G' and any representative of g(z). -/
theorem zero_eval (h10 : L.one = L.zero → False) (g : PolT (qRing K Z h) Zq) (hz : (evH K L φ Z z).f (normA (PolCoord.polCS K Z h Zq) g) = L.zero)
    (gh a b : PolT L ZL) (hg : qred L ZL (h.map φ.f) gh = (evA K Z L ZL φ h Zq z).f g) (c c' : T)
    (hB : (polRing L ZL).add ((polRing L ZL).mul a (Gm L ZL (h.map φ.f))) ((polRing L ZL).mul b gh) = mk L ZL [c])
    (hc : L.mul c c' = L.one) : False :=
  NormZero.no_bezout L ZL (h.map φ.f) h10 gh a b c c'
    ((congrArg (normA (NormZero.quotCS L ZL (h.map φ.f))) hg).trans ((norm_eval K Z L ZL φ h Zq z g).trans hz)) hB hc

end EvalNorm

#print axioms EvalNorm.evH
#print axioms EvalNorm.coord_ev
#print axioms EvalNorm.evA
#print axioms EvalNorm.norm_eval
#print axioms EvalNorm.zero_eval
