/-
  lang/BezAny — every element of the layer whose characteristic polynomial is congruent to G starts a root sequence
  (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward Tower.galois: the conjugate roots). In Q = ℤ[y]/(G), G = g ++ [1]
  monic of degree n + 1, let b ∈ Q with charPoly (mulMatT g b) ≡ G (mod M) — for instance a conjugate of θ, whose
  multiplication matrix has characteristic polynomial G itself. By Cayley–Hamilton (lang/CompCH) b is a root of
  G modulo M: G (b) = M · E (b) (cp_root). Evaluation at b through ι is a ring map on ℤ[x]
  (lang/FactorRoot.EV), so the integer Bezout identity A G + B G′ = L^δ w₀ + L^δ L^δ L E holds at b (bez_at), and
  with M = L^δ L^δ L and w′ w₀ + k L = 1, lang/WRootSeq.w_root gives a root sequence of G in its layer starting
  at b (seq_of_cp).
    cp_root, bez_at, seq_of_cp
  Lean 4 core plus lang/BezTheta, lang/FactorRoot; proofs by hand (lib_ring), no axioms.
-/
import lang.BezTheta
import lang.FactorRoot
import lib.RingTac

namespace BezAny

open DetChain LibRing LibPoly HenselPoly
open LibInt (intR)
open NumField (ZP cf PEqMod addZ scZ)
open ZPDeg (cf_addZ cf_scZ)
open GalRep (charPoly)
open Found.Mot60 (mk polRing)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open LocDich (intZT)
open CompMul (mulMatT)
open FactorRoot (EV EV_mk EV_add EV_mul EV_C)

section
variable (g : List Int)

/-- **a characteristic polynomial congruent to G makes b a root of G modulo M.** -/
theorem cp_root (n : Nat) (hn : g.length = n + 1) (M : Int) (b : QT intR intZT g)
    (hcp : PEqMod M (charPoly (n + 1) (mulMatT g b)) (g ++ [1])) :
    Exists fun E : ZP => DetPEval.evR (qRing intR intZT g) (iota intR intZT g) b (g ++ [1])
      = (qRing intR intZT g).mul ((iota intR intZT g).f M) (DetPEval.evR (qRing intR intZT g) (iota intR intZT g) b E) := by
  obtain ⟨E, hE⟩ := CompRoot.split M (charPoly (n + 1) (mulMatT g b)) (g ++ [1]) hcp
  refine ⟨E, ?_⟩
  have e1 := DetPEval.evR_cf (qRing intR intZT g) (iota intR intZT g) b (g ++ [1])
    (addZ (charPoly (n + 1) (mulMatT g b)) (scZ M E)) (fun i => by
      rw [cf_addZ, cf_scZ]
      exact hE i)
  rw [e1, DetPEval.evR_addZ, DetPEval.evR_scZ, CompCH.cayley_hamilton g n b hn]
  exact (qRing intR intZT g).zero_add _

/-- **the integer Bezout identity of G evaluated at any b of the layer.** -/
theorem bez_at (L δ : Nat) (A B E : List Int) (w0 : Int) (b : QT intR intZT g)
    (hB : (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT A) (mk intR intZT (g ++ [intR.one])))
        ((polRing intR intZT).mul (mk intR intZT B) (mk intR intZT (derivP intR (g ++ [intR.one]))))
      = (polRing intR intZT).add (mk intR intZT [Int.ofNat (L ^ δ) * w0])
          ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L)]) (mk intR intZT E))) :
    (qRing intR intZT g).add ((qRing intR intZT g).mul (ev (qRing intR intZT g) (A.map (iota intR intZT g).f) b) (ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) b)) ((qRing intR intZT g).mul (ev (qRing intR intZT g) (B.map (iota intR intZT g).f) b) (ev (qRing intR intZT g) (derivP (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f)) b))
      = (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f w0)) ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((qRing intR intZT g).mul (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))))) (ev (qRing intR intZT g) (E.map (iota intR intZT g).f) b)) := by
  have h := congrArg (EV intR (qRing intR intZT g) (iota intR intZT g) intZT b) hB
  rw [EV_add, EV_add, EV_mul, EV_mul, EV_mul, EV_C, EV_C, EV_mk, EV_mk, EV_mk, EV_mk, EV_mk] at h
  rw [SepUnit.derivP_map intR (qRing intR intZT g) (iota intR intZT g) (g ++ [intR.one]), h]
  have e1 : (iota intR intZT g).f (Int.ofNat (L ^ δ) * w0)
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f w0) :=
    (iota intR intZT g).mul _ _
  have e2 : (iota intR intZT g).f (Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L))
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ)))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))) :=
    ((iota intR intZT g).mul _ _).trans (congrArg ((qRing intR intZT g).mul _) ((iota intR intZT g).mul _ _))
  rw [e1, e2]
  lib_ring

/-- **every b with charPoly ≡ G (mod L^(2δ+1)) starts a root sequence of G in its layer**, from the integer
  Bezout identity of G. -/
theorem seq_of_cp (L δ : Nat) (n : Nat) (hn : g.length = n + 1) (A B E : List Int) (w0 w' kk : Int)
    (hB : (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT A) (mk intR intZT (g ++ [intR.one])))
        ((polRing intR intZT).mul (mk intR intZT B) (mk intR intZT (derivP intR (g ++ [intR.one]))))
      = (polRing intR intZT).add (mk intR intZT [Int.ofNat (L ^ δ) * w0])
          ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L)]) (mk intR intZT E)))
    (hw : w' * w0 + kk * Int.ofNat L = 1) (b : QT intR intZT g)
    (hcp : PEqMod (Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L)) (charPoly (n + 1) (mulMatT g b)) (g ++ [1])) :
    Exists fun r : Nat → List Int => AlgClos.RootSeq L (g ++ [intR.one]) (g ++ [intR.one]) r ∧ r 0 = b.1.1 := by
  obtain ⟨E0, hE0⟩ := cp_root g n hn _ b hcp
  have e2 : (iota intR intZT g).f (Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L))
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ)))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))) :=
    ((iota intR intZT g).mul _ _).trans (congrArg ((qRing intR intZT g).mul _) ((iota intR intZT g).mul _ _))
  have hv : ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) b = (qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((qRing intR intZT g).mul (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))))) (DetPEval.evR (qRing intR intZT g) (iota intR intZT g) b E0) := by
    have e1 : ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) b
        = DetPEval.evR (qRing intR intZT g) (iota intR intZT g) b (g ++ [1]) := rfl
    rw [e1, hE0, e2]
    lib_ring
  exact WRootSeq.w_root L δ g b _ _ _ _ _ ((iota intR intZT g).f w') ((iota intR intZT g).f kk) hv
    (bez_at g L δ A B E w0 b hB) (BezTheta.unit_theta g L w0 w' kk hw)

end

end BezAny

#print axioms BezAny.cp_root
#print axioms BezAny.bez_at
#print axioms BezAny.seq_of_cp
