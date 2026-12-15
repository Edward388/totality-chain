/-
  lang/PairSample — the pair hypothesis of the root bound at the sampled precisions (LGL P2d-0, T4, K7c,
  MG9d-3c-3h, the hypotheses hlG, hlB of lang/RootIdx.pick_idx_int). Sequences indexed by i < n (as lang/ConjPair
  gives them, x i hi N) are made total (tot, tot_eq); if all distinct pairs satisfy the pair relation with one
  constant D modulo ι(a^N) (lang/PairCommon.common_dep), then at a sampled precision k N = K0 + e N the samples
  over any repetition-free index list l of indices below n satisfy AllPair modulo ι(a^K0) with D + 1
  (allPair_samples, by lang/PairIdx.allPair_pow).
    tot, tot_eq, allPair_samples
  Lean 4 core plus lang/PairIdx; proofs by hand, no axioms.
-/
import lang.PairIdx

namespace PairSample

open DetChain LibRing
open LibInt (intR)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open LocDich (intZT)
open HSplitC (AllPair)
open PairIdx (DistL)

/-- a family indexed by i < n, extended by z. -/
def tot {A : Type} (n : Nat) (x : (i : Nat) → i < n → Nat → A) (z : A) (i N : Nat) : A :=
  match Nat.decLt i n with
  | isTrue h => x i h N
  | isFalse _ => z

theorem tot_eq {A : Type} (n : Nat) (x : (i : Nat) → i < n → Nat → A) (z : A) (i N : Nat) (hi : i < n) :
    tot n x z i N = x i hi N := by
  unfold tot
  cases Nat.decLt i n with
  | isTrue _ => rfl
  | isFalse h => exact (h hi).elim

/-- **the pair hypothesis at the sampled precisions.** -/
theorem allPair_samples (g : List Int) (a K0 n D : Nat) (k e : Nat → Nat) (hk : ∀ N, k N = K0 + e N)
    (x : (i : Nat) → i < n → Nat → QT intR intZT g) (z : QT intR intZT g)
    (hrel : ∀ i i2 : Nat, ∀ hi : i < n, ∀ hi2 : i2 < n, (i = i2 → False) → ∀ N : Nat,
      Exists fun b : QT intR intZT g => Exists fun E : QT intR intZT g =>
        (qRing intR intZT g).mul b ((qRing intR intZT g).add (x i hi N) ((qRing intR intZT g).neg (x i2 hi2 N)))
          = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (D + 1)))
            ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (a ^ N))) E))
    (l : List Nat) (hd : DistL l) (hl : ∀ i, i ∈ l → i < n) (N : Nat) :
    AllPair (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (a ^ K0))) ((iota intR intZT g).f (Int.ofNat (D + 1)))
      (l.map fun i => tot n x z i (k N)) :=
  PairIdx.allPair_pow g a K0 (e N) ((iota intR intZT g).f (Int.ofNat (D + 1))) (fun i => tot n x z i (k N)) l
    (fun i i2 hi hi2 hne => by
      obtain ⟨b, E, hb⟩ := hrel i i2 (hl i hi) (hl i2 hi2) hne (k N)
      refine ⟨b, E, ?_⟩
      rw [tot_eq n x z i (k N) (hl i hi), tot_eq n x z i2 (k N) (hl i2 hi2), ← hk N]
      exact hb)
    l hd (fun i hi => hi)

end PairSample

#print axioms PairSample.tot
#print axioms PairSample.tot_eq
#print axioms PairSample.allPair_samples
