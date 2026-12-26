/-
  lib/acc/AccKwWalk.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 122: the Karchmer–Wigderson
  walk for OF formulas with MOD and oracle gates. vsO G lists the variables occurring in G; a formula only reads
  them (ev_congr), and when two inputs get different values some occurring variable differs (kw_walk, by a finite
  search over the list, no excluded middle). At a MOD gate the walk must still find a differing child among all
  children, so the communication game for ACC formulas is not the binary KW game (round 122, wall W5 side).
    vsO, vsOL, ev_congr, ev_congrL, split_list, kw_walk
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccShrinkPar

namespace LibAccKwWalk
open LibAccMagLocal LibAccMagDnf2 LibAccKrwIter LibAccKrwCond LibAccKrwShrink LibAccDsTight Found.Pnp815

mutual
def vsO : OF → List Nat
  | .var i => [i]
  | .neg f => vsO f
  | .andG l => vsOL l
  | .orG l => vsOL l
  | .modG _ l => vsOL l
  | .orc l => vsOL l
def vsOL : OFL → List Nat
  | .nil => []
  | .cons f l => vsO f ++ vsOL l
end

mutual
theorem ev_congr (O : List Bool → Bool) (x y : Nat → Bool) :
    ∀ g : OF, (∀ i, i ∈ vsO g → x i = y i) → evO O x g = evO O y g
  | .var i, h => h i (List.Mem.head _)
  | .neg f, h => by
    show (!evO O x f) = (!evO O y f)
    rw [ev_congr O x y f h]
  | .andG l, h => (ev_congrL O x y l h).1
  | .orG l, h => (ev_congrL O x y l h).2.1
  | .modG m l, h => by
    show (match cntO O x m l with | 0 => false | _ + 1 => true) = (match cntO O y m l with | 0 => false | _ + 1 => true)
    rw [(ev_congrL O x y l h).2.2.1 m]
  | .orc l, h => by
    show O (valO O x l) = O (valO O y l)
    rw [(ev_congrL O x y l h).2.2.2]
theorem ev_congrL (O : List Bool → Bool) (x y : Nat → Bool) : ∀ l : OFL, (∀ i, i ∈ vsOL l → x i = y i) →
    allO O x l = allO O y l ∧ anyO O x l = anyO O y l ∧ (∀ m, cntO O x m l = cntO O y m l) ∧ valO O x l = valO O y l
  | .nil, _ => ⟨rfl, rfl, fun _ => rfl, rfl⟩
  | .cons f l, h => by
    have hf := ev_congr O x y f (fun i hi => h i (List.mem_append_left _ hi))
    have hl := ev_congrL O x y l (fun i hi => h i (List.mem_append_right _ hi))
    refine ⟨?_, ?_, fun m => ?_, ?_⟩
    · show (evO O x f && allO O x l) = (evO O y f && allO O y l)
      rw [hf, hl.1]
    · show (evO O x f || anyO O x l) = (evO O y f || anyO O y l)
      rw [hf, hl.2.1]
    · show (match evO O x f with | true => wrapM m (cntO O x m l + 1) | false => cntO O x m l) =
        (match evO O y f with | true => wrapM m (cntO O y m l + 1) | false => cntO O y m l)
      rw [hf, hl.2.2.1 m]
    · show evO O x f :: valO O x l = evO O y f :: valO O y l
      rw [hf, hl.2.2.2]
end

theorem split_list (x y : Nat → Bool) : ∀ l : List Nat, (∀ i, i ∈ l → x i = y i) ∨ ∃ i, i ∈ l ∧ x i ≠ y i
  | [] => Or.inl (fun _ h => nomatch h)
  | a :: l => match decEq (x a) (y a), split_list x y l with
    | isFalse hn, _ => Or.inr ⟨a, List.Mem.head _, hn⟩
    | isTrue _, Or.inr ⟨i, hi, hn⟩ => Or.inr ⟨i, List.Mem.tail _ hi, hn⟩
    | isTrue he, Or.inl hl => Or.inl (fun i hi => match i, hi with
      | _, List.Mem.head _ => he
      | i, List.Mem.tail _ h => hl i h)

/-- **The KW walk.** -/
theorem kw_walk (O : List Bool → Bool) (x y : Nat → Bool) (g : OF) (h : evO O x g ≠ evO O y g) :
    ∃ i, i ∈ vsO g ∧ x i ≠ y i :=
  match split_list x y (vsO g) with
  | Or.inr e => e
  | Or.inl e => absurd (ev_congr O x y g e) h

end LibAccKwWalk

#print axioms LibAccKwWalk.ev_congr
#print axioms LibAccKwWalk.ev_congrL
#print axioms LibAccKwWalk.split_list
#print axioms LibAccKwWalk.kw_walk
