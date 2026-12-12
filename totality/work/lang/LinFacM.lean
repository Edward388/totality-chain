/-
  lang/LinFacM — monic synthetic division at the coefficient level (LGL P2d-0, T4, splitting ring). For a monic
  G = h0 :: hs ++ [1] and r in a commutative ring, the quotient of G by x − r is the monic list
      Qt r hs = qm r hs ++ [1],     Qt r [] = [1],   Qt r (b :: t) = G_b(r) :: Qt r t,
  (G_b = b :: t ++ [1]) and, as coefficient lists,
      (x − r) · Qt r hs + G(r) = G.                                                              (qt_spec)
  With r = θ a root of G in S[y]/(G) this splits off the linear factor: G = (x − θ) G1, G1 monic of degree
  m − 1 (the next step of the universal splitting ring, lang/QuotZT).
    lin, qm, Qt, qt_eq, len_qm, qt_spec
  Lean 4 core plus found/Mot58 and lib/Poly; proofs by hand (lib_ring), no axioms.
-/
import found.Mot58
import lib.Poly

namespace LinFacM

open DetChain (CRing)
open LibPoly (ev)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal coef_add coef_scal)

variable {R : Type} (K : CRing R)

/-- (x − r) · q as a coefficient list. -/
def lin (r : R) (q : List R) : List R := addR K (K.zero :: q) (scal K (K.neg r) q)

/-- the lower coefficients of the monic quotient. -/
def qm (r : R) : List R → List R
  | [] => []
  | b :: t => ev K (b :: t ++ [K.one]) r :: qm r t

/-- the monic quotient of h0 :: hs ++ [1] by x − r. -/
def Qt (r : R) : List R → List R
  | [] => [K.one]
  | b :: t => ev K (b :: t ++ [K.one]) r :: Qt r t

theorem qt_eq (r : R) : ∀ hs : List R, Qt K r hs = qm K r hs ++ [K.one]
  | [] => rfl
  | b :: t => congrArg (List.cons (ev K (b :: t ++ [K.one]) r)) (qt_eq r t)

theorem len_qm (r : R) : ∀ hs : List R, (qm K r hs).length = hs.length
  | [] => rfl
  | _ :: t => congrArg (· + 1) (len_qm r t)

/-- **(x − r) · Qt r hs + G(r) = G** for G = h0 :: hs ++ [1]. -/
theorem qt_spec (r : R) : ∀ (hs : List R) (h0 : R),
    Ext K (addR K (lin K r (Qt K r hs)) [ev K (h0 :: hs ++ [K.one]) r]) (h0 :: hs ++ [K.one])
  | [], h0 => fun i => by
    show coef K (addR K (lin K r [K.one]) [ev K [h0, K.one] r]) i = coef K [h0, K.one] i
    rw [coef_add, lin, coef_add, coef_scal]
    match i with
    | 0 =>
      show K.add (K.add K.zero (K.mul (K.neg r) K.one)) (K.add h0 (K.mul r (K.add K.one (K.mul r K.zero)))) = h0
      lib_ring
    | 1 =>
      show K.add (K.add K.one (K.mul (K.neg r) K.zero)) K.zero = K.one
      lib_ring
    | _ + 2 =>
      show K.add (K.add K.zero (K.mul (K.neg r) K.zero)) K.zero = K.zero
      lib_ring
  | b :: t, h0 => fun i => by
    rw [coef_add, lin, coef_add, coef_scal]
    match i with
    | 0 =>
      show K.add (K.add K.zero (K.mul (K.neg r) (ev K (b :: t ++ [K.one]) r)))
          (K.add h0 (K.mul r (ev K (b :: t ++ [K.one]) r))) = h0
      lib_ring
    | 1 =>
      have ih := qt_spec r t b 0
      rw [coef_add, lin, coef_add, coef_scal] at ih
      have ih' : K.add (K.add K.zero (K.mul (K.neg r) (coef K (Qt K r t) 0))) (ev K (b :: t ++ [K.one]) r) = b := ih
      show K.add (K.add (ev K (b :: t ++ [K.one]) r) (K.mul (K.neg r) (coef K (Qt K r t) 0))) K.zero = b
      have e : K.add (K.add (ev K (b :: t ++ [K.one]) r) (K.mul (K.neg r) (coef K (Qt K r t) 0))) K.zero
          = K.add (K.add K.zero (K.mul (K.neg r) (coef K (Qt K r t) 0))) (ev K (b :: t ++ [K.one]) r) := by
        lib_ring
      exact e.trans ih'
    | k + 2 =>
      have ih := qt_spec r t b (k + 1)
      rw [coef_add, lin, coef_add, coef_scal] at ih
      exact ih

end LinFacM

#print axioms LinFacM.qt_eq
#print axioms LinFacM.len_qm
#print axioms LinFacM.qt_spec
