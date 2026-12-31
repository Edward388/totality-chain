/-
  lib/ABoxRefine.lean — T46 shared library (refining the hole list of a range certificate):
    checkAll Hs' Hs cs   one certificate with holes Hs' for each box of Hs (lists of equal length)
    refine_holes         odd perfect L in one box of Hs, checkAll Hs' Hs cs = true  ⇒  L in one box of Hs'
    checkAll_cons, checkAll_nil, keep_hole   composition (each box checked in its own module; a box kept as it is)
  With these an earlier theorem "L lies in one of the boxes Hs" is sharpened box by box without re-checking the
  certificate that produced Hs.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ABoxHole

namespace LibABoxRefine
open LibAOddPerfectList LibAOddEuler LibABoxCheck LibABoxRange LibABoxHole

def checkAll (Hs' : List (List RB)) : List (List RB) → List HCert → Bool
  | [], [] => true
  | H :: Hs, c :: cs => checkH Hs' H c && checkAll Hs' Hs cs
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem checkAll_nil (Hs' : List (List RB)) : checkAll Hs' [] [] = true := rfl

theorem checkAll_cons {Hs' : List (List RB)} {H : List RB} {Hs : List (List RB)} {c : HCert} {cs : List HCert}
    (h1 : checkH Hs' H c = true) (h2 : checkAll Hs' Hs cs = true) : checkAll Hs' (H :: Hs) (c :: cs) = true := by
  show (checkH Hs' H c && checkAll Hs' Hs cs) = true
  rw [h1, h2]; rfl

/-- A box that is itself in the new list is refined by a single hole leaf. -/
theorem keep_hole {Hs' : List (List RB)} {H : List RB} (h : memH H Hs' = true) : checkH Hs' H HCert.hole = true := h

/-- **Refinement: L in a box of Hs, each box of Hs certified with holes Hs'  ⇒  L in a box of Hs'.** -/
theorem refine_holes (Hs' : List (List RB)) (L : List (Nat × Nat)) (hp : primesP L) (hd : distinctP L)
    (hc : LibAOddPerfectNo3.chainP L) (ha : allL admP L) (h : Perf L) :
    ∀ (Hs : List (List RB)) (cs : List HCert), checkAll Hs' Hs cs = true → anyIn L Hs → anyIn L Hs'
  | [], [], _, hin => hin.elim
  | H :: Hs, c :: cs, hk, hin => by
    obtain ⟨h1, h2⟩ := and_split hk
    cases hin with
    | inl e => exact checkH_sound Hs' L hp hd hc ha h c H h1 e
    | inr e => exact refine_holes Hs' L hp hd hc ha h Hs cs h2 e
  | [], _ :: _, hk, _ => Bool.noConfusion hk
  | _ :: _, [], hk, _ => Bool.noConfusion hk

/-- The same with the Euler form supplied (odd entries, chain). -/
theorem perfect_refine (Hs Hs' : List (List RB)) (cs : List HCert) (L : List (Nat × Nat))
    (hk : checkAll Hs' Hs cs = true) (hin : anyIn L Hs) (hp : primesP L) (hc : LibAOddPerfectNo3.chainP L)
    (ho : oddsP L) (h : Perf L) : anyIn L Hs' := by
  have hd := LibAOddPerfectNo3.chain_distinct L hc
  exact refine_holes Hs' L hp hd hc (euler_adm L (euler_form L hp hd ho h)) h Hs cs hk hin

/-- Example: two boxes, the first kept, the second closed by the (3, 5, 11, s) certificate. -/
def hA : List RB := [⟨2, some 2, 1, none⟩]
def hB : List RB := [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨22, none, 1, none⟩]

theorem test_refine : checkAll [hA] [hA, hB] [HCert.hole, HCert.base cert_3_5_11] = true :=
  checkAll_cons (keep_hole (by decide)) (checkAll_cons (base_okH cert_3_5_11_ok) (checkAll_nil _))

end LibABoxRefine

#print axioms LibABoxRefine.checkAll_cons
#print axioms LibABoxRefine.keep_hole
#print axioms LibABoxRefine.refine_holes
#print axioms LibABoxRefine.perfect_refine
#print axioms LibABoxRefine.test_refine

#print axioms LibABoxRefine.checkAll_nil
