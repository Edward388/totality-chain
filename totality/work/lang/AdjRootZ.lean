/-
  lang/AdjRootZ — lang/AdjRoot over a commutative ring with a zero test (Trager norms, LGL P2d-0 T4): in the
  quotient S[y]/(G) of lang/PolQuotZ, G = h ++ [1] monic,
    qred_add, qred_mul, qred_neg     reduction modulo G is a ring map
    iota                             the constant embedding S → S[y]/(G) (found/Mot55.RHom)
    theta, ev_class, theta_root      θ = class of y; p(θ) = class of p; G(θ) = 0
  Lean 4 core plus lang/PolQuotZ and lang/NewtonSplit; proofs by hand (lib_ring), no axioms.
-/
import lang.PolQuotZ
import lang.NewtonSplit

namespace AdjRootZ

open DetChain (CRing)
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm)
open Found.Mot58 (negR coef_neg)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk)
open HenselDeg (mk_add mk_mul mk_cmul)
open PolQuot (cg_add cg_mul cg_neg cg_symm cg_trans cg_of_eq)
open PolQuotZ (QT qRing qred qred_eq red_cg Gm)

variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

theorem qred_add (x y : PolT K Z) :
    qred K Z h ((polRing K Z).add x y) = (qRing K Z h).add (qred K Z h x) (qred K Z h y) :=
  qred_eq K Z h _ _ (cg_add _ _ _ _ _ _ (cg_symm _ _ _ _ (red_cg K Z h x)) (cg_symm _ _ _ _ (red_cg K Z h y)))

theorem qred_mul (x y : PolT K Z) :
    qred K Z h ((polRing K Z).mul x y) = (qRing K Z h).mul (qred K Z h x) (qred K Z h y) :=
  qred_eq K Z h _ _ (cg_mul _ _ _ _ _ _ (cg_symm _ _ _ _ (red_cg K Z h x)) (cg_symm _ _ _ _ (red_cg K Z h y)))

theorem qred_neg (x : PolT K Z) :
    qred K Z h ((polRing K Z).neg x) = (qRing K Z h).neg (qred K Z h x) :=
  qred_eq K Z h _ _ (cg_neg _ _ _ _ (cg_symm _ _ _ _ (red_cg K Z h x)))

theorem ext_zero : Ext K [K.zero] [] := fun i =>
  match i with
  | 0 => rfl
  | _ + 1 => rfl

theorem ext_negc (a : R) : Ext K (negR K (mk K Z [a]).1) [K.neg a] := fun i => by
  rw [coef_neg, ext_mk K Z [a] i]
  exact (coef_neg K [a] i).symm

/-- **the constant embedding K → K[y]/(G)**. -/
def iota : RHom K (qRing K Z h) where
  f := fun c => qred K Z h (mk K Z [c])
  add := fun a b => (congrArg (qred K Z h) (mk_add K Z [a] [b])).trans (qred_add K Z h _ _)
  mul := fun a b => (congrArg (qred K Z h) (mk_cmul K Z a b)).trans (qred_mul K Z h _ _)
  neg := fun a => (congrArg (qred K Z h) (mk_eq K Z _ _ (ext_symm K _ _ (ext_negc K Z a)))).trans
    (qred_neg K Z h _)
  zero := congrArg (qred K Z h) (mk_eq K Z _ _ (ext_zero K))
  one := rfl

/-- the class of y. -/
def theta : QT K Z h := qred K Z h (mk K Z [K.zero, K.one])

/-- **evaluating at θ is reduction modulo G**. -/
theorem ev_class : ∀ p : List R,
    ev (qRing K Z h) (p.map (iota K Z h).f) (theta K Z h) = qred K Z h (mk K Z p)
  | [] => rfl
  | c :: p => by
    show (qRing K Z h).add (qred K Z h (mk K Z [c]))
        ((qRing K Z h).mul (theta K Z h) (ev (qRing K Z h) (p.map (iota K Z h).f) (theta K Z h))) = _
    rw [ev_class p]
    calc (qRing K Z h).add (qred K Z h (mk K Z [c]))
          ((qRing K Z h).mul (qred K Z h (mk K Z [K.zero, K.one])) (qred K Z h (mk K Z p)))
        = (qRing K Z h).add (qred K Z h (mk K Z [c]))
            (qred K Z h ((polRing K Z).mul (mk K Z [K.zero, K.one]) (mk K Z p))) := by
          rw [qred_mul]
      _ = qred K Z h ((polRing K Z).add (mk K Z [c])
            ((polRing K Z).mul (mk K Z [K.zero, K.one]) (mk K Z p))) := (qred_add K Z h _ _).symm
      _ = qred K Z h (mk K Z (c :: p)) := by
          rw [← mk_mul, ← mk_add]
          exact congrArg (qred K Z h) (mk_eq K Z _ _ (ext_symm K _ _ (NewtonSplit.ext_split K (c :: p))))

/-- **θ is a root of G**. -/
theorem theta_root : ev (qRing K Z h) ((h ++ [K.one]).map (iota K Z h).f) (theta K Z h) = (qRing K Z h).zero :=
  (ev_class K Z h (h ++ [K.one])).trans
    (qred_eq K Z h (Gm K Z h) (polRing K Z).zero ⟨(polRing K Z).one, by lib_ring⟩)

end AdjRootZ

#print axioms AdjRootZ.qred_add
#print axioms AdjRootZ.qred_mul
#print axioms AdjRootZ.qred_neg
#print axioms AdjRootZ.ext_zero
#print axioms AdjRootZ.ext_negc
#print axioms AdjRootZ.iota
#print axioms AdjRootZ.ev_class
#print axioms AdjRootZ.theta_root
