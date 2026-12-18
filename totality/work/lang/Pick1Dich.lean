/-
  lang/Pick1Dich — the roots of the layer polynomial among approximate roots of H, at one precision (LGL P2d-0, T4,
  K7c, MG9d-3c-3h, toward Tower.galois). In a Dedekind layer ℤ[y]/(g) (the data of lang/RootDich), let G, B, E be
  polynomials over the layer with H(s) = G(s) B(s) + ℓ^(cG+1+(cB+1)+c) E(s) at every sample s of l (for instance
  H = w b + M_n e′ of lang/LocFirst read in the layer), and let every sample be a root of H modulo
  ℓ^(cG+1+(cB+1)+a). Then lang/RootDichL.dich_level at level 0 gives the dichotomy "G(s) is a multiple of ℓ^(cG+1)
  or B(s) a multiple of ℓ^(cB+1)" and lang/RootPick1.pick_one picks exactly deg G samples, approximate roots of G
  modulo the root bound (pick_dich).
    pick_dich
  Lean 4 core plus lang/RootDichL, lang/RootPick1; proofs by hand, no axioms.
-/
import lang.RootDichL
import lang.RootPick1

namespace Pick1Dich

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open HSplitC (AllPair)
open HSplitD (tri)
open FiltCount (filt)
open RootFix (pT)
open RootDichM (pm2)
open MonicD (MonicD)

/-- **exactly deg G of the approximate roots of H = G B + ℓ^(…) E are approximate roots of G.** -/
theorem pick_dich (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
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
    (Hl G B E l : List (QT intR intZT g)) (na nb i0 j0 : Nat)
    (hi : coef (qRing intR intZT g) G i0 = (qRing intR intZT g).one)
    (hj : coef (qRing intR intZT g) B j0 = (qRing intR intZT g).one)
    (ha : G.length = na + 1) (hb : B.length = nb + 1) (hab : na + nb = l.length)
    (hev : ∀ s, s ∈ l → ev (qRing intR intZT g) Hl s
      = (qRing intR intZT g).add ((qRing intR intZT g).mul (ev (qRing intR intZT g) G s) (ev (qRing intR intZT g) B s))
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1)))
          (cG + 0 + 1 + (cB + 0 + 1) + c)) (ev (qRing intR intZT g) E s)))
    (hroot : ∀ s, s ∈ l → Exists fun y : QT intR intZT g => ev (qRing intR intZT g) Hl s
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1)))
          (cG + 0 + 1 + (cB + 0 + 1) + a)) y)
    (hcP : Exists fun t : Nat => pm2 j (cG + 0) + 1 + 1 = (j + 2) ^ ((d + 1) ^ tri G.length) * t)
    (hcQ : Exists fun t : Nat => pm2 j (cB + 0) + 1 + 1 = (j + 2) ^ ((d + 1) ^ tri B.length) * t)
    (hlG : AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ ((d + 1) ^ tri G.length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) l)
    (hlB : AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ ((d + 1) ^ tri B.length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) l) :
    (filt (pT (fun _ => pm2 j (cG + 0)) g G 0) l).length = na ∧
      ∀ x, x ∈ l → pT (fun _ => pm2 j (cG + 0)) g G 0 x = true →
        Exists fun e : QT intR intZT g => ev (qRing intR intZT g) G x
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ ((d + 1) ^ tri G.length)))) e :=
  RootPick1.pick_one g hg Zq j d (pm2 j (cG + 0)) (pm2 j (cB + 0)) G B l na nb i0 j0 hi hj ha hb hab
    (fun s hs => by
      obtain ⟨y, hy⟩ := hroot s hs
      exact RootDichL.dich_level j hpr g p hI f' hφ e' hdeg F U V W hG hB cG cB 0 a c
        (ev (qRing intR intZT g) G s) (ev (qRing intR intZT g) B s) (ev (qRing intR intZT g) E s) y
        ((hev s hs).symm.trans hy))
    hcP hcQ hlG hlB

end Pick1Dich

#print axioms Pick1Dich.pick_dich
