/-
  lang/GalList — the list of distinct root sequences in the form of Tower.galois (LGL P2d-0, T4, K7c, MG9d-3c-3h).
  lang/DistList states its lists by recursion (All, PairD: every entry distinct from all later ones, in both
  orders); Tower.galois asks for membership and indices. Membership in an All-list (all_mem), entries at an index
  (all_get), and pairwise distinctness at two different indices (pairD_get) give
      Exists rs, |rs| = n ∧ (∀ r ∈ rs, P r) ∧ ∀ a ≠ b, DistinctSeq (rs[a]) (rs[b])                (gal_form)
    all_mem, all_get, pairD_get, gal_form
  Lean 4 core plus lang/DistList; proofs by hand, no axioms.
-/
import lang.DistList

namespace GalList

open DistList (All PairD)

theorem all_mem {A : Type} (P : A → Prop) : ∀ l : List A, All P l → ∀ x, x ∈ l → P x
  | [], _, _, h => nomatch h
  | a :: l, hl, x, h => by
    cases h with
    | head => exact hl.1
    | tail _ h2 => exact all_mem P l hl.2 x h2

theorem all_get {A : Type} (P : A → Prop) : ∀ (l : List A), All P l → ∀ (i : Nat) (hi : i < l.length), P (l.get ⟨i, hi⟩)
  | [], _, _, hi => nomatch hi
  | _ :: _, hl, 0, _ => hl.1
  | _ :: l, hl, i + 1, hi => all_get P l hl.2 i (Nat.lt_of_succ_lt_succ hi)

/-- **entries at two different indices are distinct.** -/
theorem pairD_get (L : Nat) (G : List Int) : ∀ (rs : List (Nat → List Int)), PairD L G rs →
    ∀ (a b : Nat) (ha : a < rs.length) (hb : b < rs.length), (a = b → False) →
      AlgClos.DistinctSeq L G (rs.get ⟨a, ha⟩) (rs.get ⟨b, hb⟩)
  | [], _, _, _, ha, _, _ => nomatch ha
  | r :: rs, hD, a, b, ha, hb, hne => by
    cases a with
    | zero =>
      cases b with
      | zero => exact absurd rfl hne
      | succ b' => exact (all_get _ rs hD.1 b' (Nat.lt_of_succ_lt_succ hb)).1
    | succ a' =>
      cases b with
      | zero => exact (all_get _ rs hD.1 a' (Nat.lt_of_succ_lt_succ ha)).2
      | succ b' =>
        exact pairD_get L G rs hD.2 a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
          (fun h => hne (congrArg Nat.succ h))

/-- **the form of Tower.galois.** -/
theorem gal_form (L : Nat) (G : List Int) (P : (Nat → List Int) → Prop) (n : Nat)
    (h : Exists fun rs : List (Nat → List Int) => rs.length = n ∧ All P rs ∧ PairD L G rs) :
    Exists fun rs : List (Nat → List Int) => rs.length = n ∧ (∀ r, r ∈ rs → P r) ∧
      ∀ a b : Nat, ∀ ha : a < rs.length, ∀ hb : b < rs.length, a ≠ b →
        AlgClos.DistinctSeq L G (rs.get ⟨a, ha⟩) (rs.get ⟨b, hb⟩) :=
  h.elim fun rs hr => ⟨rs, hr.1, all_mem P rs hr.2.1, pairD_get L G rs hr.2.2⟩

end GalList

#print axioms GalList.all_mem
#print axioms GalList.all_get
#print axioms GalList.pairD_get
#print axioms GalList.gal_form
