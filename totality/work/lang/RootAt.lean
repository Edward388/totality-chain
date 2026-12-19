/-
  lang/RootAt — exact roots of G in its layer start root sequences (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward
  Tower.galois). In Q = ℤ[y]/(G), G = g ++ [1], if b ∈ Q is a root of G (G(b) = 0 — for instance θ, or a conjugate
  of θ lying in Q), then the approximate-root hypothesis of lang/WRootSeq.w_root holds with error 0 (hv_root), the
  integer Bezout identity of G holds at b (lang/BezAny.bez_at), and so b starts a root sequence of G in its layer
  (seq_of_root). Every root of G in Q is therefore the start of a root sequence, the form in which Tower.galois
  asks for the conjugate roots.
    hv_root, seq_of_root
  Lean 4 core plus lang/BezAny; proofs by hand (lib_ring), no axioms.
-/
import lang.BezAny
import lib.RingTac

namespace RootAt

open DetChain LibRing LibPoly HenselPoly
open LibInt (intR)
open Found.Mot60 (mk polRing)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open LocDich (intZT)

section
variable (g : List Int)

/-- an exact root satisfies the approximate-root hypothesis with error 0. -/
theorem hv_root (L δ : Nat) (b : QT intR intZT g)
    (h0 : ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) b = (qRing intR intZT g).zero) :
    ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) b = (qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((qRing intR intZT g).mul (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))))) (qRing intR intZT g).zero := by
  rw [h0]
  lib_ring

/-- **every root of G in its layer starts a root sequence of G**, from the integer Bezout identity of G. -/
theorem seq_of_root (L δ : Nat) (A B E : List Int) (w0 w' kk : Int)
    (hB : (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT A) (mk intR intZT (g ++ [intR.one])))
        ((polRing intR intZT).mul (mk intR intZT B) (mk intR intZT (derivP intR (g ++ [intR.one]))))
      = (polRing intR intZT).add (mk intR intZT [Int.ofNat (L ^ δ) * w0])
          ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L)]) (mk intR intZT E)))
    (hw : w' * w0 + kk * Int.ofNat L = 1) (b : QT intR intZT g)
    (h0 : ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) b = (qRing intR intZT g).zero) :
    Exists fun r : Nat → List Int => AlgClos.RootSeq L (g ++ [intR.one]) (g ++ [intR.one]) r ∧ r 0 = b.1.1 :=
  WRootSeq.w_root L δ g b _ _ _ _ _ ((iota intR intZT g).f w') ((iota intR intZT g).f kk) (hv_root g L δ b h0)
    (BezAny.bez_at g L δ A B E w0 b hB) (BezTheta.unit_theta g L w0 w' kk hw)

end

end RootAt

#print axioms RootAt.hv_root
#print axioms RootAt.seq_of_root
