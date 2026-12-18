/-
  lang/RootDichV — the hypothesis hH of the level-N dichotomy from root sequences and level factorizations (LGL
  P2d-0, T4, K7c, MG9d-3c-3h, toward the roots of the layer polynomial in Tower.galois). For an AlgClos.RootSeq r
  of h over G = g ++ [1] with ℓ = j + 2, the reduced term at precision k is a root of h modulo ι(ℓ)^k in the layer
  ℤ[y]/(g) (root_ev, by lang/EqwClass.eqw_class and lang/HcompEv.hcomp_ev). If at level N the layer polynomial
  factors as h = G_N B_N + ℓ^(M N + c) E_N, evaluated at every point (M N = (cG + N + 1) + (cB + N + 1)), then at the
  sample s = r̄(idx N), idx N = M N + 1 (lang/RootSeqQ.idx),
      G_N(s) B_N(s) + ι(ℓ)^(M N + c) e = ι(ℓ)^(M N + 1) y                                        (hH_level)
  the hypothesis hH of lang/RootDichL.dich_level, which gives the dichotomy for the level factors (dich_idxV), the
  hypothesis hdich of lang/RootIdxV.pick_idx_intV.
    root_ev, hH_level, dich_idxV
  Lean 4 core plus lang/RootDichL, lang/RootSeqQ, lang/RootSeqLayer; proofs by hand (lib_ring), no axioms.
-/
import lang.RootDichL
import lang.RootSeqQ
import lang.RootSeqLayer
import lib.RingTac

namespace RootDichV

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open MonicD (MonicD)
open RootDichM (pm2)
open RootSeqQ (idx)

/-- **the term of a root sequence at precision k is a root modulo ι(ℓ)^k in the layer.** -/
theorem root_ev (g h : List Int) (j : Nat) (r : Nat → List Int)
    (hr : AlgClos.RootSeq (j + 2) h (g ++ [intR.one]) r) (k : Nat) :
    Exists fun y : QT intR intZT g =>
      ev (qRing intR intZT g) (h.map (iota intR intZT g).f) (qred intR intZT g (mk intR intZT (r k)))
        = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) k) y := by
  obtain ⟨y, hy⟩ := EqwClass.eqw_class g (GalFin.hcomp h (r k) 1) ((j + 1 + 1) ^ k) (RootSeqQ.pos_pow j k) (hr k).1
  refine ⟨qred intR intZT g y, ?_⟩
  rw [← HcompEv.hcomp_ev, hy, RootSeqLayer.iota_pow g (j + 1 + 1) k]

/-- **a root to precision M N + 1 of a level factorization gives hH.** -/
theorem hH_level (g : List Int) (j cG cB N c : Nat) (hq G B : List (QT intR intZT g)) (x e y : QT intR intZT g)
    (hfac : ev (qRing intR intZT g) hq x = (qRing intR intZT g).add
      ((qRing intR intZT g).mul (ev (qRing intR intZT g) G x) (ev (qRing intR intZT g) B x))
      ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1)))
        (cG + N + 1 + (cB + N + 1) + c)) e))
    (hroot : ev (qRing intR intZT g) hq x
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (idx cG cB N)) y) :
    (qRing intR intZT g).add
        ((qRing intR intZT g).mul (ev (qRing intR intZT g) G x) (ev (qRing intR intZT g) B x))
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1)))
          (cG + N + 1 + (cB + N + 1) + c)) e)
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1)))
          (cG + N + 1 + (cB + N + 1) + 1)) y :=
  hfac.symm.trans hroot

/-- **the dichotomy for the level factors along root sequences.** -/
theorem dich_idxV (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (f' : Nat) (hφ : MonicD intR (p ++ [intR.one]) (f' + 1)) (e' : Nat) (hdeg : (e' + 1) * (f' + 1) ≤ g.length)
    (F U V W : QT intR intZT g)
    (hG : (qRing intR intZT g).add
      (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) (e' + 1))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) F) = (qRing intR intZT g).zero)
    (hB : (qRing intR intZT g).add ((qRing intR intZT g).mul F U)
      ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) V)
      = (qRing intR intZT g).add (qRing intR intZT g).one
        ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) W))
    (h : List Int) (cG cB : Nat) (c : Nat → Nat) (G B : Nat → List (QT intR intZT g))
    (r : Nat → Nat → List Int) (l : List Nat)
    (hr : ∀ i, i ∈ l → AlgClos.RootSeq (j + 2) h (g ++ [intR.one]) (r i))
    (hfac : ∀ N x, Exists fun e : QT intR intZT g =>
      ev (qRing intR intZT g) (h.map (iota intR intZT g).f) x = (qRing intR intZT g).add
        ((qRing intR intZT g).mul (ev (qRing intR intZT g) (G N) x) (ev (qRing intR intZT g) (B N) x))
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1)))
          (cG + N + 1 + (cB + N + 1) + c N)) e)) :
    ∀ N i, i ∈ l →
      Or (Exists fun w : QT intR intZT g =>
          ev (qRing intR intZT g) (G N) (qred intR intZT g (mk intR intZT (r i (idx cG cB N))))
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (pm2 j (cG + N) + 1 + 1))) w)
        (Exists fun w : QT intR intZT g =>
          ev (qRing intR intZT g) (B N) (qred intR intZT g (mk intR intZT (r i (idx cG cB N))))
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (pm2 j (cB + N) + 1 + 1))) w) := by
  intro N i hi
  obtain ⟨e, he⟩ := hfac N (qred intR intZT g (mk intR intZT (r i (idx cG cB N))))
  obtain ⟨y, hy⟩ := root_ev g h j (r i) (hr i hi) (idx cG cB N)
  exact RootDichL.dich_level j hpr g p hI f' hφ e' hdeg F U V W hG hB cG cB N 1 (c N)
    (ev (qRing intR intZT g) (G N) (qred intR intZT g (mk intR intZT (r i (idx cG cB N)))))
    (ev (qRing intR intZT g) (B N) (qred intR intZT g (mk intR intZT (r i (idx cG cB N))))) e y
    (hH_level g j cG cB N (c N) _ (G N) (B N) _ e y he hy)

end RootDichV

#print axioms RootDichV.root_ev
#print axioms RootDichV.hH_level
#print axioms RootDichV.dich_idxV
