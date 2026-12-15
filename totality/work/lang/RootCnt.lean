/-
  lang/RootCnt — counting the entries of a list that pass a root test (LGL P2d-0, T4, K7c, MG9d-3c-3d, toward the
  roots of the layer polynomial in Tower.galois). Pairwise distinctness and approximate roots up to m stay true up to
  any divisor m′ of m (pair_weak, allPair_weak, allRoot_weak). If no list of H.length approximate roots of H is
  pairwise distinct up to D (the bound lang/HSplitE.few_roots_int), then for any test p whose passing entries are
  approximate roots of H
      |filt p l| + 1 ≤ H.length                                                                (count_bound)
  for every list l pairwise distinct up to D: otherwise the first H.length passing entries (lang/FiltCount.tk) would
  be such a list. These are the two bounds that lang/RootSel.count_eq needs.
    pair_weak, allPair_weak, allRoot_weak, count_bound
  Lean 4 core plus lang/FiltCount; proofs by hand (lib_ring), no axioms.
-/
import lang.FiltCount
import lib.RingTac

namespace RootCnt

open DetChain LibRing
open LibPoly (ev)
open HSplitC (PairInv AllPair AllRoot)
open FiltCount (filt tk tk_len mem_tk mem_filt allPair_filt allPair_tk allRoot_sub)

section
variable {R : Type} (K : CRing R)

/-- distinct up to m gives distinct up to every divisor m′ of m. -/
theorem pair_weak (m m' c D t : R) (hm : m = K.mul m' c) (L : List R) (h : PairInv K m D t L) :
    PairInv K m' D t L := fun s hs => by
  obtain ⟨b, E, hE⟩ := h s hs
  refine ⟨b, K.mul c E, ?_⟩
  rw [hE, hm]
  lib_ring

theorem allPair_weak (m m' c D : R) (hm : m = K.mul m' c) : ∀ T : List R, AllPair K m D T → AllPair K m' D T
  | [], _ => trivial
  | t :: T, h => ⟨pair_weak K m m' c D t hm T h.1, allPair_weak m m' c D hm T h.2⟩

/-- an approximate root up to m is one up to every divisor of m. -/
theorem allRoot_weak (m m' c : R) (hm : m = K.mul m' c) (H T : List R) (h : AllRoot K m H T) : AllRoot K m' H T :=
  fun t ht => by
    obtain ⟨e, he⟩ := h t ht
    refine ⟨K.mul c e, ?_⟩
    rw [he, hm]
    lib_ring

/-- **at most H.length − 1 entries pass a root test.** -/
theorem count_bound (m D : R) (H : List R) (p : R → Bool)
    (noLong : ∀ T : List R, T.length = H.length → AllPair K m D T → AllRoot K m H T → False)
    (hp : ∀ s, p s = true → Exists fun e : R => ev K H s = K.mul m e) (l : List R) (hl : AllPair K m D l) :
    (filt p l).length + 1 ≤ H.length :=
  match Nat.lt_or_ge (filt p l).length H.length with
  | Or.inl h => h
  | Or.inr h => False.elim (noLong (tk H.length (filt p l)) (tk_len H.length (filt p l) h)
      (allPair_tk K m D H.length (filt p l) (allPair_filt K m D p l hl))
      (fun t ht => hp t (mem_filt p t l (mem_tk t H.length (filt p l) ht)).2))

end

end RootCnt

#print axioms RootCnt.pair_weak
#print axioms RootCnt.allPair_weak
#print axioms RootCnt.allRoot_weak
#print axioms RootCnt.count_bound
