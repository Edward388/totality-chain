/-
  lang/DistList — a list of pairwise distinct root sequences from pairwise related samples (LGL P2d-0, T4, K7c,
  MG9d-3c-3h, toward Tower.galois: deg w distinct roots of the layer polynomial). For a list T of layer samples with
  the pair relations of lang/HSplitC.AllPair at precision ℓ^(δ+1+s+δ) and constant ι(a+1), a + 1 < ℓ^(δ+1+s)
  (lang/SepBound), and for each sample a root sequence of P staying near it (Near; lang/WRootNear), induction on T
  gives a list rs of root sequences with |rs| = |T|, each near some sample, pairwise distinct in both orders
  (PairD; lang/WDistPair.w_dist_pair, the reversed relation (−b)(x′ − x) = ι(a+1) + … for the other order)
  (dist_list). Membership proofs are only built (List.Mem.head, tail), never taken apart.
    Near, All, PairD, all_imp, dist_list
  Lean 4 core plus lang/WDistPair, lang/HSplitC; proofs by hand (lib_ring), no axioms.
-/
import lang.WDistPair
import lang.HSplitC

namespace DistList

open DetChain LibRing
open LibInt (intR)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open HSplitC (AllPair PairInv)

/-- the terms of r represent x + ι(ℓ^δ) ι(ℓ) ι(ℓ^s) y. -/
def Near (g : List Int) (l' δ s : Nat) (r : Nat → List Int) (x : QT intR intZT g) : Prop :=
  ∀ N, Exists fun s0 : QT intR intZT g => r N = s0.1.1 ∧ Exists fun y : QT intR intZT g =>
    s0 = (qRing intR intZT g).add x ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ))) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1))))
      ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ s)))) y)

/-- every entry satisfies P. -/
def All {A : Type} (P : A → Prop) : List A → Prop
  | [] => True
  | a :: l => P a ∧ All P l

/-- pairwise distinct root sequences, in both orders. -/
def PairD (L : Nat) (G : List Int) : List (Nat → List Int) → Prop
  | [] => True
  | r :: rs => All (fun r' => AlgClos.DistinctSeq L G r r' ∧ AlgClos.DistinctSeq L G r' r) rs ∧ PairD L G rs

theorem all_imp {A : Type} (P P' : A → Prop) (h : ∀ a, P a → P' a) : ∀ l : List A, All P l → All P' l
  | [], _ => True.intro
  | a :: l, hl => ⟨h a hl.1, all_imp P P' h l hl.2⟩

/-- **pairwise related samples with near root sequences give pairwise distinct root sequences.** -/
theorem dist_list (g : List Int) (hg : 1 ≤ g.length) (l' δ s a : Nat) (P : List Int)
    (hbd : a + 1 < (l' + 1 + 1) ^ (δ + 1 + s)) :
    ∀ T : List (QT intR intZT g),
      AllPair (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ (δ + 1 + s + δ)))) ((iota intR intZT g).f (Int.ofNat (a + 1))) T →
      (∀ x, x ∈ T → Exists fun r : Nat → List Int => AlgClos.RootSeq (l' + 1 + 1) P (g ++ [intR.one]) r ∧ Near g l' δ s r x) →
      Exists fun rs : List (Nat → List Int) => rs.length = T.length ∧
        All (fun r => AlgClos.RootSeq (l' + 1 + 1) P (g ++ [intR.one]) r ∧ Exists fun x => x ∈ T ∧ Near g l' δ s r x) rs ∧
        PairD (l' + 1 + 1) (g ++ [intR.one]) rs
  | [], _, _ => ⟨[], rfl, True.intro, True.intro⟩
  | t :: T', hP, hN => by
    obtain ⟨rs, hl, hA, hD⟩ := dist_list g hg l' δ s a P hbd T' hP.2 (fun x hx => hN x (List.Mem.tail t hx))
    obtain ⟨r, hr, hn⟩ := hN t (List.Mem.head T')
    refine ⟨r :: rs, congrArg Nat.succ hl, ⟨⟨hr, t, List.Mem.head T', hn⟩, ?_⟩, ⟨?_, hD⟩⟩
    · exact all_imp _ _ (fun r' h => ⟨h.1, h.2.elim fun x hx => ⟨x, List.Mem.tail t hx.1, hx.2⟩⟩) rs hA
    · refine all_imp _ _ (fun r' h => h.2.elim fun x hx => ?_) rs hA
      obtain ⟨b, E, hb⟩ := hP.1 x hx.1
      have hb' : (qRing intR intZT g).mul ((qRing intR intZT g).neg b) ((qRing intR intZT g).add x ((qRing intR intZT g).neg t))
          = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (a + 1))) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ (δ + 1 + s + δ)))) E) := by
        rw [← hb]
        lib_ring
      exact ⟨WDistPair.w_dist_pair g hg l' δ s δ a t x b E r r' hn hx.2 hb hbd,
        WDistPair.w_dist_pair g hg l' δ s δ a x t ((qRing intR intZT g).neg b) E r' r hx.2 hn hb' hbd⟩

end DistList

#print axioms DistList.Near
#print axioms DistList.All
#print axioms DistList.PairD
#print axioms DistList.all_imp
#print axioms DistList.dist_list
