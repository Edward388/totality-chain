/-
  lang/RootCntL — the root-count bound of lang/RootCnt in an integer layer ℤ[y]/(g) (LGL P2d-0, T4, K7c, MG9d-3c-3d,
  toward the roots of the layer polynomial in Tower.galois). At precision M = ℓ^((d+1)^k) with k = 0 + 1 + … +
  (|H| − 1) and a coefficient of H equal to 1, lang/HSplitE.few_roots_int excludes |H| approximate roots pairwise
  distinct up to d + 1 (no_long); so for every root test p up to M and every list pairwise distinct up to d + 1
      |filt p l| + 1 ≤ |H|                                                                       (count_int)
    no_long, count_int
  Lean 4 core plus lang/RootCnt and lang/HSplitE; proofs by hand, no axioms.
-/
import lang.RootCnt
import lang.HSplitE

namespace RootCntL

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open HSplitC (AllPair AllRoot)
open HSplitD (tri)
open FiltCount (filt)

/-- **no |H| approximate roots pairwise distinct up to d + 1 at precision ℓ^((d+1)^tri |H|).** -/
theorem no_long (g : List Int) (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR LocDich.intZT g)) (l' d : Nat)
    (H : List (QT intR LocDich.intZT g)) (i : Nat)
    (hi : coef (qRing intR LocDich.intZT g) H i = (qRing intR LocDich.intZT g).one)
    (T : List (QT intR LocDich.intZT g)) (hl : T.length = H.length)
    (hp : AllPair (qRing intR LocDich.intZT g)
      ((iota intR LocDich.intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri H.length))))
      ((iota intR LocDich.intZT g).f (Int.ofNat (d + 1))) T)
    (hr : AllRoot (qRing intR LocDich.intZT g)
      ((iota intR LocDich.intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri H.length)))) H T) : False := by
  rw [← hl] at hp hr
  exact HSplitE.few_roots_int g hg Zq l' d H T hp hr hl i hi

/-- **fewer than |H| entries of a pairwise distinct list pass a root test, in an integer layer.** -/
theorem count_int (g : List Int) (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR LocDich.intZT g)) (l' d : Nat)
    (H : List (QT intR LocDich.intZT g)) (i : Nat)
    (hi : coef (qRing intR LocDich.intZT g) H i = (qRing intR LocDich.intZT g).one)
    (p : QT intR LocDich.intZT g → Bool)
    (hpr : ∀ s, p s = true → Exists fun e : QT intR LocDich.intZT g =>
      ev (qRing intR LocDich.intZT g) H s = (qRing intR LocDich.intZT g).mul
        ((iota intR LocDich.intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri H.length)))) e)
    (l : List (QT intR LocDich.intZT g))
    (hl : AllPair (qRing intR LocDich.intZT g)
      ((iota intR LocDich.intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri H.length))))
      ((iota intR LocDich.intZT g).f (Int.ofNat (d + 1))) l) :
    (filt p l).length + 1 ≤ H.length :=
  RootCnt.count_bound (qRing intR LocDich.intZT g) _ _ H p
    (fun T hT hp hr => no_long g hg Zq l' d H i hi T hT hp hr) hpr l hl

end RootCntL

#print axioms RootCntL.no_long
#print axioms RootCntL.count_int
