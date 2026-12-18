/-
  lang/WRootSeq — a root sequence of the layer polynomial in its own layer from one approximate root (LGL P2d-0,
  T4, K7c, MG9d-3c-3h, toward Tower.galois). In the layer ℤ[y]/(G), G = g ++ [1], with c = ι(L^δ), l = ι(L), let x
  be a root of G modulo c² l, G(x) = c (1 (c l)) E₀, with the Bezout identity of lang/LocFirst at x,
      A G(x) + B G′(x) = c w₀ + c (1 (c l)) E₁,     w′ w₀ + k l = 1.
  Then lang/RootInit.root_seq gives Newton's sequence with the invariant at every scale L^n and
  lang/RootSeqInv.rootseq_of_inv turns it into AlgClos.RootSeq L G G r, starting at r 0 = x (w_root).
    w_root
  Lean 4 core plus lang/RootInit, lang/RootSeqInv; proofs by hand, no axioms.
-/
import lang.RootInit
import lang.RootSeqInv

namespace WRootSeq

open DetChain LibRing LibPoly HenselPoly
open LibInt (intR)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)

/-- **an approximate root of the layer polynomial with the Bezout identity lifts to a root sequence in the layer.** -/
theorem w_root (L δ : Nat) (g : List Int) (x E0 A B E1 w0 w' k : QT intR intZT g)
    (hv : ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) x = (qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((qRing intR intZT g).mul (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))))) E0)
    (hb : (qRing intR intZT g).add ((qRing intR intZT g).mul A (ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) x)) ((qRing intR intZT g).mul B (ev (qRing intR intZT g) (derivP (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f)) x))
      = (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) w0) ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((qRing intR intZT g).mul (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))))) E1))
    (hw : (qRing intR intZT g).add ((qRing intR intZT g).mul w' w0) ((qRing intR intZT g).mul k ((iota intR intZT g).f (Int.ofNat L))) = (qRing intR intZT g).one) :
    Exists fun r : Nat → List Int => AlgClos.RootSeq L (g ++ [intR.one]) (g ++ [intR.one]) r ∧ r 0 = x.1.1 :=
  ⟨_, RootSeqInv.rootseq_of_inv L δ g (g ++ [intR.one]) _ _
    (RootInit.root_seq (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) x A B E0 E1 ((iota intR intZT g).f (Int.ofNat (L ^ δ))) w0 w' k ((iota intR intZT g).f (Int.ofNat L)) (qRing intR intZT g).one hv hb hw), rfl⟩

end WRootSeq

#print axioms WRootSeq.w_root
