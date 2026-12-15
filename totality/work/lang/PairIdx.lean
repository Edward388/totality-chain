/-
  lang/PairIdx — the hypothesis AllPair of the root bound from pairwise relations between indexed root sequences
  (LGL P2d-0, T4, K7c, MG9d-3c-3h, the hypotheses hlG, hlB of lang/RootIdx.pick_idx_int). If for distinct indices
  i ≠ i2 of a list l0 the terms satisfy b (t_i − t_i2) = D + m E (lang/PairSeq.pair_seq at a precision), then for
  every repetition-free sublist l (DistL) the list l.map t satisfies AllPair m D (allPair_map); in the layer, a
  relation modulo ι(a^(K0+e)) gives AllPair modulo ι(a^K0) (allPair_pow, through lang/RootCnt.allPair_weak), the
  modulus of lang/RootFix.bound_int once the sampled precision passes the root bound.
    DistL, mem_map_inv, allPair_map, allPair_pow
  Lean 4 core plus lang/RootCnt, lang/RootShift, lang/RootFix; proofs by hand, no axioms.
-/
import lang.RootCnt
import lang.RootShift
import lang.RootFix

namespace PairIdx

open DetChain LibRing
open LibInt (intR)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open LocDich (intZT)
open HSplitC (PairInv AllPair)
open RootFix (iota_nat_mul)

/-- a list without repetitions. -/
def DistL : List Nat → Prop
  | [] => True
  | a :: l => (a ∈ l → False) ∧ DistL l

theorem mem_map_inv {A B : Type} (t : A → B) (s : B) : ∀ l : List A, s ∈ l.map t → Exists fun i => i ∈ l ∧ s = t i
  | [], h => nomatch h
  | a :: l, h => by
    have h2 : s ∈ t a :: l.map t := h
    cases h2 with
    | head => exact ⟨a, List.Mem.head l, rfl⟩
    | tail _ h' =>
      obtain ⟨i, hi, e⟩ := mem_map_inv t s l h'
      exact ⟨i, List.Mem.tail a hi, e⟩

section
variable {R : Type} (K : CRing R)

/-- **pairwise relations between distinct indices give AllPair.** -/
theorem allPair_map (m D : R) (t : Nat → R) (l0 : List Nat)
    (hp : ∀ i i2, i ∈ l0 → i2 ∈ l0 → (i = i2 → False) →
      Exists fun b : R => Exists fun E : R => K.mul b (K.add (t i) (K.neg (t i2))) = K.add D (K.mul m E)) :
    ∀ l : List Nat, DistL l → (∀ i, i ∈ l → i ∈ l0) → AllPair K m D (l.map t)
  | [], _, _ => trivial
  | a :: l, h, hs => by
    show PairInv K m D (t a) (l.map t) ∧ AllPair K m D (l.map t)
    refine ⟨fun s hsm => ?_, allPair_map m D t l0 hp l h.2 (fun i hi => hs i (List.Mem.tail a hi))⟩
    obtain ⟨i, hi, e⟩ := mem_map_inv t s l hsm
    rw [e]
    exact hp a i (hs a (List.Mem.head l)) (hs i (List.Mem.tail a hi)) (fun hai => h.1 (by rw [hai]; exact hi))

end

/-- **in the layer: relations modulo ι(a^(K0+e)) give AllPair modulo ι(a^K0).** -/
theorem allPair_pow (g : List Int) (a K0 e : Nat) (D : QT intR intZT g) (t : Nat → QT intR intZT g) (l0 : List Nat)
    (hp : ∀ i i2, i ∈ l0 → i2 ∈ l0 → (i = i2 → False) →
      Exists fun b : QT intR intZT g => Exists fun E : QT intR intZT g =>
        (qRing intR intZT g).mul b ((qRing intR intZT g).add (t i) ((qRing intR intZT g).neg (t i2)))
          = (qRing intR intZT g).add D ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (a ^ (K0 + e)))) E))
    (l : List Nat) (hd : DistL l) (hs : ∀ i, i ∈ l → i ∈ l0) :
    AllPair (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (a ^ K0))) D (l.map t) :=
  RootCnt.allPair_weak (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (a ^ (K0 + e))))
    ((iota intR intZT g).f (Int.ofNat (a ^ K0))) ((iota intR intZT g).f (Int.ofNat (a ^ e))) D
    (by rw [RootShift.pw_split a K0 e, iota_nat_mul]) (l.map t)
    (allPair_map (qRing intR intZT g) _ D t l0 hp l hd hs)

end PairIdx

#print axioms PairIdx.DistL
#print axioms PairIdx.mem_map_inv
#print axioms PairIdx.allPair_map
#print axioms PairIdx.allPair_pow
