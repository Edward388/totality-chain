/-
  lib/PtFactor.lean — T46 shared library: division by x − a and the factor theorem in the polynomial ring
  Pt K of lib/PolyCRing, over any commutative ring with decidable equality:
    emb_cons             c + x p as an element of Pt K
    quoT a l             the quotient of l by x − a (Horner recursion)
    div_lin              emb l = (x − a) quoT a l + l(a)
    div_linT             f = (x − a) g + f(a) for f in Pt K
    factor_thm           f(a) = 0  ⇒  f = (x − a) g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtShift
import lib.PtChebDemo

namespace LibPtFactor
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyComp LibCompLaws LibPolyEv LibPtComp LibPtDer LibPtPow LibPtChebDemo

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem emb_cons (c : R) (p : List R) : emb K (c :: p) = (polyR K).add (Cp K c) ((polyR K).mul (Xp K) (emb K p)) := by
  rw [← LibPolyCRingDemo.emb_cons0]
  show emb K (c :: p) = (polyR K).add (emb K [c]) (emb K (K.zero :: p))
  rw [← emb_add]
  exact emb_ext K _ _ (fun j => by
    rw [cf_addP]
    cases j with
    | zero => show c = K.add c K.zero; lib_ring
    | succ j => show cf K p j = K.add K.zero (cf K p j); lib_ring)

/-- x − a. -/
def linT (a : R) : Pt K := (polyR K).add (Xp K) ((polyR K).neg (Cp K a))

/-- Quotient of l by x − a. -/
def quoT (a : R) : List R → Pt K
  | [] => (polyR K).zero
  | _ :: p => (polyR K).add ((polyR K).mul (Xp K) (quoT a p)) (Cp K (ev K p a))

/-- **Division by x − a.** -/
theorem div_lin (a : R) : ∀ l : List R, emb K l = (polyR K).add ((polyR K).mul (linT K a) (quoT K a l)) (Cp K (ev K l a))
  | [] => by
    show (polyR K).zero = (polyR K).add ((polyR K).mul (linT K a) (polyR K).zero) (Cp K K.zero)
    rw [Cp_zero]; lib_ring
  | c :: p => by
    rw [emb_cons, div_lin a p]
    show _ = (polyR K).add ((polyR K).mul (linT K a) ((polyR K).add ((polyR K).mul (Xp K) (quoT K a p))
      (Cp K (ev K p a)))) (Cp K (K.add c (K.mul a (ev K p a))))
    rw [Cp_add, ← Cp_mul, show linT K a = (polyR K).add (Xp K) ((polyR K).neg (Cp K a)) from rfl]
    lib_ring

theorem div_linT (a : R) (f : Pt K) : f = (polyR K).add ((polyR K).mul (linT K a) (quoT K a f.1)) (Cp K (evP K a f)) :=
  (Subtype.ext f.2.symm).trans (div_lin K a f.1)

/-- **Factor theorem.** -/
theorem factor_thm (a : R) (f : Pt K) (h : evP K a f = K.zero) : ∃ g : Pt K, f = (polyR K).mul (linT K a) g :=
  ⟨quoT K a f.1, by
    have e := div_linT K a f
    rw [h, Cp_zero] at e
    exact e.trans (by lib_ring)⟩

theorem evP_linT (a : R) : evP K a (linT K a) = K.zero := by
  show evP K a ((polyR K).add (Xp K) ((polyR K).neg (Cp K a))) = K.zero
  rw [evP_add, evP_neg, evP_X, evP_C]; lib_ring

end LibPtFactor

#print axioms LibPtFactor.emb_cons
#print axioms LibPtFactor.div_lin
#print axioms LibPtFactor.div_linT
#print axioms LibPtFactor.factor_thm
#print axioms LibPtFactor.evP_linT
