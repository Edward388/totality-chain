/-
  lib/PtVieta.lean — T46 shared library: the two outer Vieta formulas for Π_{a ∈ l} (x − a) in the
  polynomial ring Pt K of lib/PolyCRing:
    negProd l, sumL l    Π (−a) and Σ a
    cf_linT_mul0, cf_linT_mulS     coefficients of (x − a) P
    vieta_const          constant term of Π (x − a) is Π (−a)              (any commutative ring)
    vieta_sum            coefficient |l| − 1 of Π_{a ∈ l} (x − a) is −Σ a   (1 ≠ 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtSplit

namespace LibPtVieta
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtFactor LibPtRoots
  LibPtDivMonic LibPtMonicProd

variable {R : Type} [DecidableEq R] (K : CRing R)

def negProd : List R → R
  | [] => K.one
  | a :: l => K.mul (K.neg a) (negProd l)

def sumL : List R → R
  | [] => K.zero
  | a :: l => K.add a (sumL l)

theorem linT_mul (a : R) (P : Pt K) :
    (polyR K).mul (linT K a) P = (polyR K).add ((polyR K).mul (Xp K) P) ((polyR K).neg ((polyR K).mul (Cp K a) P)) := by
  rw [show linT K a = (polyR K).add (Xp K) ((polyR K).neg (Cp K a)) from rfl]; lib_ring

theorem cf_linT_mul0 (a : R) (P : Pt K) : cf K ((polyR K).mul (linT K a) P).1 0 = K.neg (K.mul a (cf K P.1 0)) := by
  rw [linT_mul, cf_addT, cf_negT, cf_XT0, cf_CmulT]; lib_ring

theorem cf_linT_mulS (a : R) (P : Pt K) (j : Nat) :
    cf K ((polyR K).mul (linT K a) P).1 (j + 1) = K.add (cf K P.1 j) (K.neg (K.mul a (cf K P.1 (j + 1)))) := by
  rw [linT_mul, cf_addT, cf_negT, cf_XTs, cf_CmulT]

/-- **Constant term of Π (x − a).** -/
theorem vieta_const : ∀ l : List R, cf K (prodLin K l).1 0 = negProd K l
  | [] => by show cf K (emb K [K.one]).1 0 = K.one; rw [val_emb]; rfl
  | a :: l => by
    show cf K ((polyR K).mul (linT K a) (prodLin K l)).1 0 = K.mul (K.neg a) (negProd K l)
    rw [cf_linT_mul0, vieta_const l]; lib_ring

/-- **Second coefficient of Π (x − a).** -/
theorem vieta_sum (h10 : K.one ≠ K.zero) (a : R) : ∀ l : List R,
    cf K (prodLin K (a :: l)).1 l.length = K.neg (sumL K (a :: l))
  | [] => by
    show cf K ((polyR K).mul (linT K a) (prodLin K [])).1 0 = K.neg (K.add a K.zero)
    have h1 : cf K (prodLin K ([] : List R)).1 0 = K.one := (monic_one K).1
    rw [cf_linT_mul0, h1]; lib_ring
  | b :: l => by
    show cf K ((polyR K).mul (linT K a) (prodLin K (b :: l))).1 (l.length + 1) = K.neg (K.add a (sumL K (b :: l)))
    have h2 : cf K (prodLin K (b :: l)).1 (l.length + 1) = K.one := (monic_prodLin K h10 (b :: l)).1
    rw [cf_linT_mulS, vieta_sum h10 b l, h2]; lib_ring

end LibPtVieta

#print axioms LibPtVieta.linT_mul
#print axioms LibPtVieta.cf_linT_mul0
#print axioms LibPtVieta.cf_linT_mulS
#print axioms LibPtVieta.vieta_const
#print axioms LibPtVieta.vieta_sum
