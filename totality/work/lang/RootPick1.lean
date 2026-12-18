/-
  lang/RootPick1 — the roots of a factor picked at one precision (LGL P2d-0, T4, K7c, MG9d-3c-3h: the conjugates
  that are approximate roots of the integer layer polynomial w of H = w b + M_n e′, toward Tower.galois). For the
  layer polynomial a single precision suffices (lang/RootInit lifts an approximate root modulo ℓ^(2δ+1)), so no
  family of precisions is needed. In the layer ℤ[y]/(g), with tests "G(s) is a multiple of p₀ + 2" and "B(s) is a
  multiple of q₀ + 2" (lang/RootFix.pT at a constant modulus), if every entry of l passes one of them
  (lang/RootDich), G and B have a coefficient 1, |G| = a + 1, |B| = b + 1, a + b = |l|, the moduli are multiples of
  the root bounds of lang/HSplitE and l is pairwise distinct up to d + 1 at those precisions, then exactly a entries
  pass the test for G, and they are approximate roots of G modulo the root bound (pick_one; lang/RootSel.count_eq
  with lang/RootFix.bound_int).
    pick_one
  Lean 4 core plus lang/RootFix; proofs by hand, no axioms.
-/
import lang.RootFix

namespace RootPick1

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open LocDich (intZT)
open HSplitC (AllPair)
open HSplitD (tri)
open FiltCount (filt)
open RootFix (pT)

/-- **the roots of G among the entries of l, picked at one precision.** -/
theorem pick_one (g : List Int) (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR intZT g)) (l' d p0 q0 : Nat)
    (G B l : List (QT intR intZT g)) (a b i j : Nat)
    (hi : coef (qRing intR intZT g) G i = (qRing intR intZT g).one)
    (hj : coef (qRing intR intZT g) B j = (qRing intR intZT g).one)
    (ha : G.length = a + 1) (hb : B.length = b + 1) (hab : a + b = l.length)
    (hdich : ∀ s, s ∈ l →
      Or (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) G s
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (p0 + 1 + 1))) w)
        (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) B s
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (q0 + 1 + 1))) w))
    (hcP : Exists fun c : Nat => p0 + 1 + 1 = (l' + 2) ^ ((d + 1) ^ tri G.length) * c)
    (hcQ : Exists fun c : Nat => q0 + 1 + 1 = (l' + 2) ^ ((d + 1) ^ tri B.length) * c)
    (hlG : AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri G.length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) l)
    (hlB : AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri B.length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) l) :
    (filt (pT (fun _ => p0) g G 0) l).length = a ∧
      ∀ x, x ∈ l → pT (fun _ => p0) g G 0 x = true →
        Exists fun e : QT intR intZT g => ev (qRing intR intZT g) G x
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri G.length)))) e := by
  refine ⟨RootSel.count_eq (pT (fun _ => p0) g G 0) (pT (fun _ => q0) g B 0) l a b
    (fun x hx hf => match hdich x hx with
      | Or.inl ⟨w, hw⟩ => False.elim (RootFix.pT_false (fun _ => p0) g G 0 x hf w hw)
      | Or.inr ⟨w, hw⟩ => by
        show DivTestK.dvK q0 g (ev (qRing intR intZT g) B x) = true
        rw [hw]
        exact DivTestK.dvK_of q0 g w)
    (RootFix.bound_int g hg Zq l' d (fun _ => p0) G i hi (fun _ => hcP) l hlG a ha 0)
    (RootFix.bound_int g hg Zq l' d (fun _ => q0) B j hj (fun _ => hcQ) l hlB b hb 0) hab, fun x _ hx => ?_⟩
  obtain ⟨c, hc⟩ := hcP
  exact RootFix.pT_root (fun _ => p0) g G _ 0 c hc x hx

end RootPick1

#print axioms RootPick1.pick_one
