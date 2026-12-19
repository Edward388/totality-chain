/-
  lang/ThetaSeq — θ and every element with characteristic polynomial G are roots of G that start root sequences
  (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward Tower.galois). In Q = ℤ[y]/(G), G = g ++ [1] monic of degree n + 1:
  if charPoly (mulMatT g b) = G coefficientwise (congruence modulo 0), Cayley–Hamilton gives G(b) = ι(0) E(b) = 0
  (root_of_cp, from lang/BezAny.cp_root), so b starts a root sequence of G in its layer from the integer Bezout
  identity of G (seq_of_cp0, lang/RootAt.seq_of_root); θ itself is a root (lang/AdjRootZ.theta_root) and starts one
  (theta_seq).
    root_of_cp, seq_of_cp0, theta_seq
  Lean 4 core plus lang/RootAt; proofs by hand (lib_ring), no axioms.
-/
import lang.RootAt
import lib.RingTac

namespace ThetaSeq

open DetChain LibRing LibPoly HenselPoly
open LibInt (intR)
open NumField (PEqMod)
open GalRep (charPoly)
open Found.Mot60 (mk polRing)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open LocDich (intZT)
open CompMul (mulMatT)

section
variable (g : List Int)

/-- **characteristic polynomial G ⇒ root of G.** -/
theorem root_of_cp (n : Nat) (hn : g.length = n + 1) (b : QT intR intZT g)
    (hcp : PEqMod 0 (charPoly (n + 1) (mulMatT g b)) (g ++ [1])) :
    ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) b = (qRing intR intZT g).zero := by
  obtain ⟨E, hE⟩ := BezAny.cp_root g n hn 0 b hcp
  have e1 : ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) b
      = DetPEval.evR (qRing intR intZT g) (iota intR intZT g) b (g ++ [1]) := rfl
  have hz : (iota intR intZT g).f 0 = (qRing intR intZT g).zero := (iota intR intZT g).zero
  rw [e1, hE, hz]
  lib_ring

/-- **an element with characteristic polynomial G starts a root sequence of G.** -/
theorem seq_of_cp0 (L δ : Nat) (n : Nat) (hn : g.length = n + 1) (A B E : List Int) (w0 w' kk : Int)
    (hB : (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT A) (mk intR intZT (g ++ [intR.one])))
        ((polRing intR intZT).mul (mk intR intZT B) (mk intR intZT (derivP intR (g ++ [intR.one]))))
      = (polRing intR intZT).add (mk intR intZT [Int.ofNat (L ^ δ) * w0])
          ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L)]) (mk intR intZT E)))
    (hw : w' * w0 + kk * Int.ofNat L = 1) (b : QT intR intZT g)
    (hcp : PEqMod 0 (charPoly (n + 1) (mulMatT g b)) (g ++ [1])) :
    Exists fun r : Nat → List Int => AlgClos.RootSeq L (g ++ [intR.one]) (g ++ [intR.one]) r ∧ r 0 = b.1.1 :=
  RootAt.seq_of_root g L δ A B E w0 w' kk hB hw b (root_of_cp g n hn b hcp)

/-- **θ starts a root sequence of G.** -/
theorem theta_seq (L δ : Nat) (A B E : List Int) (w0 w' kk : Int)
    (hB : (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT A) (mk intR intZT (g ++ [intR.one])))
        ((polRing intR intZT).mul (mk intR intZT B) (mk intR intZT (derivP intR (g ++ [intR.one]))))
      = (polRing intR intZT).add (mk intR intZT [Int.ofNat (L ^ δ) * w0])
          ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L)]) (mk intR intZT E)))
    (hw : w' * w0 + kk * Int.ofNat L = 1) :
    Exists fun r : Nat → List Int => AlgClos.RootSeq L (g ++ [intR.one]) (g ++ [intR.one]) r
      ∧ r 0 = (theta intR intZT g).1.1 :=
  RootAt.seq_of_root g L δ A B E w0 w' kk hB hw (theta intR intZT g) (AdjRootZ.theta_root intR intZT g)

end

end ThetaSeq

#print axioms ThetaSeq.root_of_cp
#print axioms ThetaSeq.seq_of_cp0
#print axioms ThetaSeq.theta_seq
