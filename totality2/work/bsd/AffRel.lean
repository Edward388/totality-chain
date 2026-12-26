/-
  bsd/AffRel.lean — BSD goal T39F-E1c-4 -8 (the affine branch of AddRelK through the law tuples): over
  K = Q[t]/(g), g irreducible, for two affine points of E and any value R with AffAddK (canonical entries), R is
  proportional to the value of the six-term law (chord, or the opposite point) or of the nine-term law (tangent)
  at [x1, y1, 1, x2, y2, 1] (bsd/AffBr cases, bsd/AffUniq.aff_uniq).
    mem_map_ex membership in a mapped list
    xs_elt     the affine coordinates are canonical
    val_elt    values of a tuple at canonical coordinates are canonical
    aff_rel    the statement
  Lean 4 core plus bsd/AffBr, bsd/AffUniq, bsd/ValK. Proofs by hand.
-/
import bsd.AffBr
import bsd.AffUniq
import bsd.ValK

namespace AffRel
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval

theorem mem_map_ex {α β : Type} (f : α → β) {y : β} : ∀ l : List α, y ∈ l.map f → ∃ x, x ∈ l ∧ y = f x
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head _ => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨x, hx, e⟩ := mem_map_ex f l h'
      exact ⟨x, List.Mem.tail _ hx, e⟩

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

theorem xs_elt (l : List (Kt g)) : ∀ a, a ∈ l.map Subtype.val → KElt g a := fun a ha => by
  obtain ⟨x, _, e⟩ := mem_map_ex Subtype.val l ha
  rw [e]
  exact x.2

include hg hg1 in
theorem val_elt (tup : List IPoly) (xs : List QP) (h : ∀ a, a ∈ xs → KElt g a) :
    ∀ a, a ∈ valAt g tup xs → KElt g a := fun a ha => by
  obtain ⟨p, _, e⟩ := mem_map_ex (fun p => evalK g p xs) tup ha
  rw [e]
  exact ValK.evalK_K g n hg hg1 p xs h

/-- **AddRelK values in the affine branch are proportional to a law value.** -/
theorem aff_rel (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (R : List QP) (hR : ∀ a, a ∈ R → KElt g a) (hA : AffAddK g E x1.1 y1.1 x2.1 y2.1 R) :
    ∃ tup : List IPoly, (tup = [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E] ∨
        tup = [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E]) ∧
      PropK g R (valAt g tup ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val)) := by
  have hx := xs_elt g [x1, y1, CRing.one KR, x2, y2, CRing.one KR]
  cases AffSplit.x_cases g n hg hg1 x1 x2 with
  | inr hd =>
    exact ⟨_, Or.inl rfl, AffUniq.aff_uniq g n hg hg1 hnf hone E x1 y1 x2 y2 h1 h2 R _ hR
      (val_elt g n hg hg1 _ _ hx) hA (ChordAdd.aff_chord g n hg hg1 hnf E x1 y1 x2 y2 h1 h2 hd)⟩
  | inl he =>
    have hx' : x1.1 = x2.1 := congrArg Subtype.val he
    cases AffUniq.nil_cases (kadd g (kadd g (kadd g y1.1 y2.1) (kmul g (kofInt g E.a1) x2.1)) (kofInt g E.a3)) with
    | inl hs =>
      exact ⟨_, Or.inl rfl, AffUniq.aff_uniq g n hg hg1 hnf hone E x1 y1 x2 y2 h1 h2 R _ hR
        (val_elt g n hg hg1 _ _ hx) hA (AffBr.aff_O_add g n hg hg1 E x1 y1 x2 y2 h1 hx' hs)⟩
    | inr hsn =>
      exact ⟨_, Or.inr rfl, AffUniq.aff_uniq g n hg hg1 hnf hone E x1 y1 x2 y2 h1 h2 R _ hR
        (val_elt g n hg hg1 _ _ hx) hA (TanAdd.aff_tan g n hg hg1 hnf E x1 y1 x2 y2 h1 h2 hx' hsn)⟩

end

end AffRel

#print axioms AffRel.mem_map_ex
#print axioms AffRel.xs_elt
#print axioms AffRel.val_elt
#print axioms AffRel.aff_rel
