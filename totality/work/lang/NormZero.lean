/-
  lang/NormZero — a zero of the Trager norm gives a common factor (LGL P2d-0, T4, compositum step). Over a ring L
  with a zero test and 1 ≠ 0, G = h ++ [1] monic of degree m and Q = L[y]/(G) (lang/PolQuotZ) form a
  coordinate system of rank m over L (quotCS, lang/NormAbs). If the norm of the class of g ∈ L[y] is 0, then g and
  G have no Bezout combination equal to an invertible constant:
      N(ḡ) = 0,  a G + b g = c,  c c' = 1   ⇒   False.                                      (no_bezout)
  With a field L and the extended Euclidean gcd d = a G + b g (lang/ResEuclid), d is therefore not a nonzero
  constant: G and g have a common factor of positive degree over L.
    ssum_eq, quotCS, quotCS_pw, qred_G, no_bezout
  Lean 4 core plus lang/NormUnit; proofs by hand (lib_ring), no axioms.
-/
import lang.NormUnit

namespace NormZero

open DetChain
open DetN (shc)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred qred_eq Gm)
open AdjRootZ (iota theta qred_add qred_mul)
open NormAbs (CoordSys normA)

variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

theorem ssum_eq : ∀ (t : Nat) (f : Nat → R),
    NormAbs.Ssum (qRing K Z h) (iota K Z h).f (theta K Z h) t f = MulMat.Ssum K Z h t f
  | 0, _ => rfl
  | t + 1, f => congrArg (fun u => (qRing K Z h).add ((iota K Z h).f (f 0)) ((qRing K Z h).mul (theta K Z h) u))
      (ssum_eq t (shc f))

/-- **L[y]/(G) is a coordinate system of rank m over L.** -/
def quotCS : CoordSys K (qRing K Z h) where
  ι := iota K Z h
  θ := theta K Z h
  m := h.length
  coord := MulMat.coord K Z h
  c_add := MulMat.coord_add K Z h
  c_scal := MulMat.coord_scal K Z h
  expand z := (ssum_eq K Z h h.length _).trans (MulMat.expand K Z h z)

theorem quotCS_pw (i j : Nat) (hj : j < h.length) :
    (quotCS K Z h).coord i (NormAbs.pwA (quotCS K Z h) j) = DetMulN.uv K j i :=
  NormScalar.coord_pw K Z h i j (Nat.succ_le_of_lt hj)

/-- the class of G is 0. -/
theorem qred_G : qred K Z h (Gm K Z h) = (qRing K Z h).zero :=
  qred_eq K Z h _ _ ⟨(polRing K Z).one, by
    show Gm K Z h = (polRing K Z).add (polRing K Z).zero ((polRing K Z).mul (polRing K Z).one (Gm K Z h))
    rw [(polRing K Z).one_mul, (polRing K Z).zero_add]⟩

/-- **a zero of the norm excludes a unit Bezout combination.** -/
theorem no_bezout (h10 : K.one = K.zero → False) (g a b : PolT K Z) (c c' : R)
    (hN : normA (quotCS K Z h) (qred K Z h g) = K.zero)
    (hB : (polRing K Z).add ((polRing K Z).mul a (Gm K Z h)) ((polRing K Z).mul b g) = mk K Z [c])
    (hc : K.mul c c' = K.one) : False := by
  have e1 : (qRing K Z h).mul (qred K Z h g) (qred K Z h b) = (iota K Z h).f c := by
    have e := congrArg (qred K Z h) hB
    rw [qred_add, qred_mul, qred_mul, qred_G] at e
    have e2 : (qRing K Z h).add ((qRing K Z h).mul (qred K Z h a) (qRing K Z h).zero)
        ((qRing K Z h).mul (qred K Z h b) (qred K Z h g)) = (qRing K Z h).mul (qred K Z h g) (qred K Z h b) := by
      lib_ring
    rw [← e2]
    exact e
  have e3 : (qRing K Z h).mul (qred K Z h g) ((qRing K Z h).mul (qred K Z h b) ((iota K Z h).f c'))
      = (qRing K Z h).one := by
    have e4 : (qRing K Z h).mul ((iota K Z h).f c) ((iota K Z h).f c') = (qRing K Z h).one := by
      rw [← (iota K Z h).mul, hc, (iota K Z h).one]
    rw [← e4, ← e1]
    lib_ring
  have e5 := NormUnit.norm_unit (quotCS K Z h) (quotCS_pw K Z h) (qred K Z h g) _ e3
  rw [hN, zero_mul' K] at e5
  exact h10 e5.symm

end NormZero

#print axioms NormZero.ssum_eq
#print axioms NormZero.quotCS
#print axioms NormZero.quotCS_pw
#print axioms NormZero.qred_G
#print axioms NormZero.no_bezout
