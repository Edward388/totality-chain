/-
  lang/AdjRoot — adjoining a root (TowerExists step T4, number-field route: the splitting field of g is built by
  adjoining roots). For a field K with a zero test (ResEuclid.FieldT) and G = h ++ [1], in the quotient ring
  K[y]/(G) of lang/PolQuot:
    qred_add, qred_mul     reduction modulo G is additive and multiplicative
    qred_neg               and commutes with negation
    iota                   the constant embedding K → K[y]/(G) as a ring map (found/Mot55.RHom)
    theta                  the class of y
    ev_class               p(θ) = class of p, for p ∈ K[x] mapped by iota
    theta_root             G(θ) = 0
  With lang/ResField.resField (G irreducible) the quotient is a field, so the root can be split off again.
  Lean 4 core plus lang/ResField and lang/NewtonSplit; proofs by hand (lib_ring), no axioms.
-/
import lang.ResField
import lang.NewtonSplit

namespace AdjRoot

open DetChain (CRing)
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm)
open Found.Mot58 (negR coef_neg)
open Found.Mot60 (PolT mk polRing mk_eq ext_mk)
open HenselDeg (mk_add mk_mul mk_cmul)
open ResEuclid (FieldT)
open PolQuot (QT qRing qred qred_eq red_cg cg_add cg_mul cg_neg cg_symm cg_trans cg_of_eq Gm)

variable {R : Type} (K : CRing R) (F : FieldT K) (h : List R)

theorem qred_add (x y : PolT K F.Z) :
    qred K F h ((polRing K F.Z).add x y) = (qRing K F h).add (qred K F h x) (qred K F h y) :=
  qred_eq K F h _ _ (cg_add _ _ _ _ _ _ (cg_symm _ _ _ _ (red_cg K F h x)) (cg_symm _ _ _ _ (red_cg K F h y)))

theorem qred_mul (x y : PolT K F.Z) :
    qred K F h ((polRing K F.Z).mul x y) = (qRing K F h).mul (qred K F h x) (qred K F h y) :=
  qred_eq K F h _ _ (cg_mul _ _ _ _ _ _ (cg_symm _ _ _ _ (red_cg K F h x)) (cg_symm _ _ _ _ (red_cg K F h y)))

theorem qred_neg (x : PolT K F.Z) :
    qred K F h ((polRing K F.Z).neg x) = (qRing K F h).neg (qred K F h x) :=
  qred_eq K F h _ _ (cg_neg _ _ _ _ (cg_symm _ _ _ _ (red_cg K F h x)))

theorem ext_zero : Ext K [K.zero] [] := fun i =>
  match i with
  | 0 => rfl
  | _ + 1 => rfl

theorem ext_negc (a : R) : Ext K (negR K (mk K F.Z [a]).1) [K.neg a] := fun i => by
  rw [coef_neg, ext_mk K F.Z [a] i]
  exact (coef_neg K [a] i).symm

/-- **the constant embedding K → K[y]/(G)**. -/
def iota : RHom K (qRing K F h) where
  f := fun c => qred K F h (mk K F.Z [c])
  add := fun a b => (congrArg (qred K F h) (mk_add K F.Z [a] [b])).trans (qred_add K F h _ _)
  mul := fun a b => (congrArg (qred K F h) (mk_cmul K F.Z a b)).trans (qred_mul K F h _ _)
  neg := fun a => (congrArg (qred K F h) (mk_eq K F.Z _ _ (ext_symm K _ _ (ext_negc K F a)))).trans
    (qred_neg K F h _)
  zero := congrArg (qred K F h) (mk_eq K F.Z _ _ (ext_zero K))
  one := rfl

/-- the class of y. -/
def theta : QT K F h := qred K F h (mk K F.Z [K.zero, K.one])

/-- **evaluating at θ is reduction modulo G**. -/
theorem ev_class : ∀ p : List R,
    ev (qRing K F h) (p.map (iota K F h).f) (theta K F h) = qred K F h (mk K F.Z p)
  | [] => rfl
  | c :: p => by
    show (qRing K F h).add (qred K F h (mk K F.Z [c]))
        ((qRing K F h).mul (theta K F h) (ev (qRing K F h) (p.map (iota K F h).f) (theta K F h))) = _
    rw [ev_class p]
    calc (qRing K F h).add (qred K F h (mk K F.Z [c]))
          ((qRing K F h).mul (qred K F h (mk K F.Z [K.zero, K.one])) (qred K F h (mk K F.Z p)))
        = (qRing K F h).add (qred K F h (mk K F.Z [c]))
            (qred K F h ((polRing K F.Z).mul (mk K F.Z [K.zero, K.one]) (mk K F.Z p))) := by
          rw [qred_mul]
      _ = qred K F h ((polRing K F.Z).add (mk K F.Z [c])
            ((polRing K F.Z).mul (mk K F.Z [K.zero, K.one]) (mk K F.Z p))) := (qred_add K F h _ _).symm
      _ = qred K F h (mk K F.Z (c :: p)) := by
          rw [← mk_mul, ← mk_add]
          exact congrArg (qred K F h) (mk_eq K F.Z _ _ (ext_symm K _ _ (NewtonSplit.ext_split K (c :: p))))

/-- **θ is a root of G**. -/
theorem theta_root : ev (qRing K F h) ((h ++ [K.one]).map (iota K F h).f) (theta K F h) = (qRing K F h).zero :=
  (ev_class K F h (h ++ [K.one])).trans
    (qred_eq K F h (Gm K F h) (polRing K F.Z).zero ⟨(polRing K F.Z).one, by lib_ring⟩)

end AdjRoot

#print axioms AdjRoot.qred_add
#print axioms AdjRoot.qred_mul
#print axioms AdjRoot.qred_neg
#print axioms AdjRoot.ext_zero
#print axioms AdjRoot.ext_negc
#print axioms AdjRoot.iota
#print axioms AdjRoot.ev_class
#print axioms AdjRoot.theta_root
