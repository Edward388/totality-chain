/-
  lang/WPick — the roots of the layer polynomial picked among the conjugate samples (LGL P2d-0, T4, K7c, MG9d-3c-3h,
  toward Tower.galois). Let r i be AlgClos.RootSeq root sequences of an integer polynomial H over G = g ++ [1]
  (ℓ = j + 2), take the samples s_i = class of r i k in ℤ[y]/(g) at k = (cG + 1) + (cB + 1) + a for i in a list ix,
  and let H(s) = Gw(s) B(s) + ι(ℓ)^((cG+1)+(cB+1)+c) e at every point s, for some e depending on s (for instance
  with the monic quotient as B, lang/QuotTop.cof_monic_ev). lang/RootDichV.root_ev gives H(s_i) ≡ 0 modulo ι(ℓ)^k,
  lang/RootDichL.dich_level the dichotomy, and lang/RootPick1.pick_one picks exactly deg Gw samples, approximate
  roots of Gw modulo the root bound (w_pick), under the Dedekind data of the layer, a coefficient 1 in Gw and B,
  the lengths and the pair hypotheses.
    w_pick
  Lean 4 core plus lang/RootDichV, lang/RootDichL, lang/RootPick1, lang/PairIdx; proofs by hand, no axioms.
-/
import lang.RootDichV
import lang.RootDichL
import lang.RootPick1
import lang.PairIdx

namespace WPick

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open HSplitC (AllPair)
open HSplitD (tri)
open FiltCount (filt)
open RootFix (pT)
open RootDichM (pm2)
open MonicD (MonicD)

/-- **exactly deg Gw of the conjugate samples are approximate roots of the layer polynomial Gw.** -/
theorem w_pick (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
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
    (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR intZT g)) (d cG cB a c : Nat)
    (H : List Int) (Gw B : List (QT intR intZT g))
    (hev : ∀ s : QT intR intZT g, Exists fun e : QT intR intZT g => ev (qRing intR intZT g) (H.map (iota intR intZT g).f) s
      = (qRing intR intZT g).add ((qRing intR intZT g).mul (ev (qRing intR intZT g) Gw s) (ev (qRing intR intZT g) B s))
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1)))
          (cG + 0 + 1 + (cB + 0 + 1) + c)) e))
    (r : Nat → Nat → List Int) (hr : ∀ i, AlgClos.RootSeq (j + 2) H (g ++ [intR.one]) (r i)) (ix : List Nat)
    (na nb i0 j0 : Nat)
    (hi : coef (qRing intR intZT g) Gw i0 = (qRing intR intZT g).one)
    (hj : coef (qRing intR intZT g) B j0 = (qRing intR intZT g).one)
    (ha : Gw.length = na + 1) (hb : B.length = nb + 1)
    (hab : na + nb = (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))).length)
    (hcP : Exists fun t : Nat => pm2 j (cG + 0) + 1 + 1 = (j + 2) ^ ((d + 1) ^ tri Gw.length) * t)
    (hcQ : Exists fun t : Nat => pm2 j (cB + 0) + 1 + 1 = (j + 2) ^ ((d + 1) ^ tri B.length) * t)
    (hlG : AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ ((d + 1) ^ tri Gw.length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1)))
      (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))))
    (hlB : AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ ((d + 1) ^ tri B.length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1)))
      (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a))))) :
    (filt (pT (fun _ => pm2 j (cG + 0)) g Gw 0)
        (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a))))).length = na ∧
      ∀ x, x ∈ (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))) →
        pT (fun _ => pm2 j (cG + 0)) g Gw 0 x = true →
        Exists fun e : QT intR intZT g => ev (qRing intR intZT g) Gw x
          = (qRing intR intZT g).mul ((iota intR intZT g).f
            (Int.ofNat ((j + 2) ^ ((d + 1) ^ tri Gw.length)))) e :=
  RootPick1.pick_one g hg Zq j d (pm2 j (cG + 0)) (pm2 j (cB + 0)) Gw B _ na nb i0 j0 hi hj ha hb hab
    (fun s hs => by
      obtain ⟨i, _, e⟩ := PairIdx.mem_map_inv _ s ix hs
      obtain ⟨E, hE⟩ := hev s
      obtain ⟨y, hy⟩ := RootDichV.root_ev g H j (r i) (hr i) (cG + 0 + 1 + (cB + 0 + 1) + a)
      subst e
      exact RootDichL.dich_level j hpr g p hI f' hφ e' hdeg F U V W hG hB cG cB 0 a c
        (ev (qRing intR intZT g) Gw _) (ev (qRing intR intZT g) B _) E y (hE.symm.trans hy))
    hcP hcQ hlG hlB

end WPick

#print axioms WPick.w_pick
