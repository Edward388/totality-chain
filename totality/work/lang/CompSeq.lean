/-
  lang/CompSeq — elements near θ start root sequences of G in its own layer (LGL P2d-0, T4, K7c, MG9d-3c-3h,
  toward Tower.galois). In Q = ℤ[y]/(G), G = g ++ [1] monic of degree n + 1, let b ∈ Q have coordinates
  congruent to those of θ modulo M = L^δ · (L^δ · L). By lang/CompRoot.near_root, G (b) = M · E (b), which is the
  approximate-root hypothesis of lang/WRootSeq.w_root at scale c = ι(L^δ), l = ι(L) (near_hv). With the Bezout
  identity of lang/LocFirst at b, w_root then gives a root sequence of G in its layer starting at b (near_seq).
    near_hv, near_seq
  Lean 4 core plus lang/CompRoot, lang/WRootSeq; proofs by hand (lib_ring), no axioms.
-/
import lang.CompRoot
import lang.WRootSeq
import lib.RingTac

namespace CompSeq

open DetChain LibRing LibPoly HenselPoly
open LibInt (intR)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open LocDich (intZT)

/-- **near θ modulo L^(2δ+1) ⇒ the approximate-root hypothesis of WRootSeq.w_root.** -/
theorem near_hv (L δ : Nat) (g : List Int) (n : Nat) (hn : g.length = n + 1) (b : QT intR intZT g)
    (k : Nat → Int)
    (hk : ∀ s, MulMat.coord intR intZT g s b = MulMat.coord intR intZT g s (theta intR intZT g)
      + Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L) * k s) :
    Exists fun E0 : QT intR intZT g =>
      ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) b = (qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((qRing intR intZT g).mul (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))))) E0 := by
  obtain ⟨E, hE⟩ := CompRoot.near_root g n hn (Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L)) b k hk
  refine ⟨DetPEval.evR (qRing intR intZT g) (iota intR intZT g) b E, ?_⟩
  have e1 : ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) b
      = DetPEval.evR (qRing intR intZT g) (iota intR intZT g) b (g ++ [1]) := rfl
  have e2 : (iota intR intZT g).f (Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L))
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ)))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))) :=
    ((iota intR intZT g).mul _ _).trans (congrArg ((qRing intR intZT g).mul _) ((iota intR intZT g).mul _ _))
  rw [e1, hE, e2]
  lib_ring

/-- **a root sequence of G in its layer from an element near θ with the Bezout identity.** -/
theorem near_seq (L δ : Nat) (g : List Int) (n : Nat) (hn : g.length = n + 1) (b A B E1 w0 w' k' : QT intR intZT g)
    (k : Nat → Int)
    (hk : ∀ s, MulMat.coord intR intZT g s b = MulMat.coord intR intZT g s (theta intR intZT g)
      + Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L) * k s)
    (hb : (qRing intR intZT g).add ((qRing intR intZT g).mul A (ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) b)) ((qRing intR intZT g).mul B (ev (qRing intR intZT g) (derivP (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f)) b))
      = (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) w0) ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((qRing intR intZT g).mul (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))))) E1))
    (hw : (qRing intR intZT g).add ((qRing intR intZT g).mul w' w0) ((qRing intR intZT g).mul k' ((iota intR intZT g).f (Int.ofNat L))) = (qRing intR intZT g).one) :
    Exists fun r : Nat → List Int => AlgClos.RootSeq L (g ++ [intR.one]) (g ++ [intR.one]) r ∧ r 0 = b.1.1 := by
  obtain ⟨E0, hv⟩ := near_hv L δ g n hn b k hk
  exact WRootSeq.w_root L δ g b E0 A B E1 w0 w' k' hv hb hw

end CompSeq

#print axioms CompSeq.near_hv
#print axioms CompSeq.near_seq
