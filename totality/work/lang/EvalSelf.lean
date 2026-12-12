/-
  lang/EvalSelf — evaluating the Trager norm at a point of the base (LGL P2d-0, T4, good shift). For a ring K with
  a zero test, G = h ++ [1], A = K[y]/(G) and s ∈ K, evaluation t ↦ ι(s) on A[t] and t ↦ s on K[t] form a map
  of coordinate systems from A[t] over K[t] (lang/PolCoord) to A over K (lang/NormZero.quotCS), so
      N_(A/K)(g(ι s)) = (N_(A[t]/K[t]) g)(s).                                                 (norm_self)
  The norm of an element depending polynomially on a parameter is a polynomial in the parameter.
    evS, coord_evS, norm_self
  Lean 4 core plus lang/EvalNorm and lang/SplitRing; proofs by hand, no axioms.
-/
import lang.EvalNorm
import lang.SplitRing

namespace EvalSelf

open DetChain
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT mk polRing)
open FactorRoot (EV EV_C)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open NormAbs (normA)
open SplitRing (idH)
open EvalNorm (evH)

variable {S : Type} (K : CRing S) (Z : ZTest K) (h : List S) (Zq : ZTest (qRing K Z h)) (s : S)

/-- evaluation A[t] → A at ι(s). -/
def evS : RHom (polRing (qRing K Z h) Zq) (qRing K Z h) :=
  evH (qRing K Z h) (qRing K Z h) (idH (qRing K Z h)) Zq ((iota K Z h).f s)

theorem coord_evS (i : Nat) : ∀ l : List (QT K Z h),
    MulMat.coord K Z h i (ev (qRing K Z h) (l.map (idH (qRing K Z h)).f) ((iota K Z h).f s))
      = ev K ((l.map (MulMat.coord K Z h i)).map (idH K).f) s
  | [] => MulMat.coord_zero K Z h i
  | a :: l => by
    show MulMat.coord K Z h i ((qRing K Z h).add a
        ((qRing K Z h).mul ((iota K Z h).f s) (ev (qRing K Z h) (l.map (idH (qRing K Z h)).f) ((iota K Z h).f s))))
      = K.add (MulMat.coord K Z h i a) (K.mul s (ev K ((l.map (MulMat.coord K Z h i)).map (idH K).f) s))
    rw [MulMat.coord_add, MulMat.coord_scal, coord_evS i l]

/-- **N_(A/K)(g(ι s)) = (N g)(s).** -/
theorem norm_self (g : PolT (qRing K Z h) Zq) :
    normA (NormZero.quotCS K Z h) ((evS K Z h Zq s).f g)
      = (evH K K (idH K) Z s).f (normA (PolCoord.polCS K Z h Zq) g) :=
  NormMap.norm_map (PolCoord.polCS K Z h Zq) (NormZero.quotCS K Z h) (evH K K (idH K) Z s)
    (evS K Z h Zq s)
    (EV_C (qRing K Z h) (qRing K Z h) (idH (qRing K Z h)) Zq _ (theta K Z h))
    rfl
    (fun i g => by
      show MulMat.coord K Z h i
          (ev (qRing K Z h) (g.1.map (idH (qRing K Z h)).f) ((iota K Z h).f s))
        = EV K K (idH K) Z s (mk K Z (g.1.map (MulMat.coord K Z h i)))
      rw [coord_evS, FactorRoot.EV_mk])
    g

end EvalSelf

#print axioms EvalSelf.evS
#print axioms EvalSelf.coord_evS
#print axioms EvalSelf.norm_self
