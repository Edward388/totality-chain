/-
  lang/BezTheta — the integer Bezout identity of G evaluated at θ (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward
  Tower.galois). For G = g ++ [1] and integer polynomials A, B, E with
      A G + B G′ = L^δ w₀ + L^δ L^δ L E      in ℤ[x]          (the form of lang/FacDerBez)
  reduction modulo G is a ring map ℤ[x] → Q = ℤ[y]/(G) that is evaluation at θ (lang/AdjRootZ.ev_class), and the
  derivative commutes with ring maps (lang/SepUnit.derivP_map), so the Bezout hypothesis of lang/WRootSeq holds at θ
  with A(θ), B(θ), ι(w₀), E(θ) (bez_theta). With w′ w₀ + k L = 1 in ℤ (unit_theta) and lang/CompBez.seq_of_theta,
  every b ∈ Q congruent to θ modulo L^(2δ+1) starts a root sequence of G in its layer (seq_of_poly).
    bez_theta, unit_theta, seq_of_poly
  Lean 4 core plus lang/CompBez, lang/SepUnit; proofs by hand (lib_ring), no axioms.
-/
import lang.CompBez
import lang.SepUnit
import lib.RingTac

namespace BezTheta

open DetChain LibRing LibPoly HenselPoly
open LibInt (intR)
open Found.Mot60 (mk polRing)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota theta ev_class qred_add qred_mul)
open LocDich (intZT)

section
variable (g : List Int)

/-- **the integer Bezout identity of G gives the Bezout hypothesis at θ.** -/
theorem bez_theta (L δ : Nat) (A B E : List Int) (w0 : Int)
    (hB : (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT A) (mk intR intZT (g ++ [intR.one])))
        ((polRing intR intZT).mul (mk intR intZT B) (mk intR intZT (derivP intR (g ++ [intR.one]))))
      = (polRing intR intZT).add (mk intR intZT [Int.ofNat (L ^ δ) * w0])
          ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L)]) (mk intR intZT E))) :
    (qRing intR intZT g).add ((qRing intR intZT g).mul (ev (qRing intR intZT g) (A.map (iota intR intZT g).f) (theta intR intZT g)) (ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) (theta intR intZT g))) ((qRing intR intZT g).mul (ev (qRing intR intZT g) (B.map (iota intR intZT g).f) (theta intR intZT g)) (ev (qRing intR intZT g) (derivP (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f)) (theta intR intZT g)))
      = (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f w0)) ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((qRing intR intZT g).mul (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))))) (ev (qRing intR intZT g) (E.map (iota intR intZT g).f) (theta intR intZT g))) := by
  have h := congrArg (qred intR intZT g) hB
  rw [qred_add, qred_add, qred_mul, qred_mul, qred_mul] at h
  rw [SepUnit.derivP_map intR (qRing intR intZT g) (iota intR intZT g) (g ++ [intR.one]),
    ev_class intR intZT g A, ev_class intR intZT g B, ev_class intR intZT g E, ev_class intR intZT g (g ++ [intR.one]),
    ev_class intR intZT g (derivP intR (g ++ [intR.one])), h]
  have e1 : qred intR intZT g (mk intR intZT [Int.ofNat (L ^ δ) * w0])
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f w0) :=
    (iota intR intZT g).mul _ _
  have e2 : qred intR intZT g (mk intR intZT [Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L)])
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ)))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))) :=
    ((iota intR intZT g).mul _ _).trans (congrArg ((qRing intR intZT g).mul _) ((iota intR intZT g).mul _ _))
  rw [e1, e2]
  lib_ring

/-- an integer unit relation w′ w₀ + k L = 1 in the layer. -/
theorem unit_theta (L : Nat) (w0 w' k : Int) (hw : w' * w0 + k * Int.ofNat L = 1) :
    (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f w') ((iota intR intZT g).f w0))
      ((qRing intR intZT g).mul ((iota intR intZT g).f k) ((iota intR intZT g).f (Int.ofNat L))) = (qRing intR intZT g).one := by
  have h := congrArg (iota intR intZT g).f hw
  have e1 : (iota intR intZT g).f (w' * w0 + k * Int.ofNat L)
      = (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f w') ((iota intR intZT g).f w0))
          ((qRing intR intZT g).mul ((iota intR intZT g).f k) ((iota intR intZT g).f (Int.ofNat L))) :=
    ((iota intR intZT g).add _ _).trans (congr (congrArg (qRing intR intZT g).add ((iota intR intZT g).mul _ _)) ((iota intR intZT g).mul _ _))
  rw [e1] at h
  exact h.trans (iota intR intZT g).one

/-- **from the integer Bezout identity of G: every b congruent to θ modulo L^(2δ+1) starts a root sequence.** -/
theorem seq_of_poly (L δ : Nat) (n : Nat) (hn : g.length = n + 1) (A B E : List Int) (w0 w' kk : Int)
    (hB : (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT A) (mk intR intZT (g ++ [intR.one])))
        ((polRing intR intZT).mul (mk intR intZT B) (mk intR intZT (derivP intR (g ++ [intR.one]))))
      = (polRing intR intZT).add (mk intR intZT [Int.ofNat (L ^ δ) * w0])
          ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L)]) (mk intR intZT E)))
    (hw : w' * w0 + kk * Int.ofNat L = 1) (b : QT intR intZT g) (k : Nat → Int)
    (hk : ∀ s, MulMat.coord intR intZT g s b = MulMat.coord intR intZT g s (theta intR intZT g)
      + Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L) * k s) :
    Exists fun r : Nat → List Int => AlgClos.RootSeq L (g ++ [intR.one]) (g ++ [intR.one]) r ∧ r 0 = b.1.1 :=
  CompBez.seq_of_theta g L δ n hn b _ _ _ _ ((iota intR intZT g).f w') ((iota intR intZT g).f kk) k hk
    (bez_theta g L δ A B E w0 hB) (unit_theta g L w0 w' kk hw)

end

end BezTheta

#print axioms BezTheta.bez_theta
#print axioms BezTheta.unit_theta
#print axioms BezTheta.seq_of_poly
