/-
  ym/InjCount — T45, cycle 77 (Lad4 step 1): counting by injection.

    nodupL            no repetitions
    eraseL            remove the first occurrence
    count_inj         P duplicate-free, φ a selector, κ injective on the selected elements with values in the key
                      list ks:   |{p ∈ P : φ p}| ≤ |ks|
  Used for: on Z^d each link lies in at most 2(d−1) plaquettes (key = (other direction, side)).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Lad3

namespace InjCount

open YMChain Closure

variable {A B : Type} [DecidableEq A] [DecidableEq B]

def nodupL : List A → Prop
  | [] => True
  | a :: l => ¬ memL a l ∧ nodupL l

def eraseL (b : B) : List B → List B
  | [] => []
  | c :: l => if c = b then l else c :: eraseL b l

theorem len_erase (b : B) : ∀ l : List B, memL b l → (eraseL b l).length + 1 = l.length
  | [], h => h.elim
  | c :: l, h => by
    show (if c = b then l else c :: eraseL b l).length + 1 = l.length + 1
    by_cases e : c = b
    · rw [MaskSum.ip e]
    · rw [MaskSum.ineg e]
      cases h with
      | inl h' => exact absurd h'.symm e
      | inr h' => show (eraseL b l).length + 1 + 1 = l.length + 1; rw [len_erase b l h']

theorem mem_erase (b x : B) (hx : x ≠ b) : ∀ l : List B, memL x l → memL x (eraseL b l)
  | [], h => h.elim
  | c :: l, h => by
    show memL x (if c = b then l else c :: eraseL b l)
    by_cases e : c = b
    · rw [MaskSum.ip e]
      cases h with
      | inl h' => rw [h', e] at hx; exact absurd rfl hx
      | inr h' => exact h'
    · rw [MaskSum.ineg e]
      cases h with
      | inl h' => exact Or.inl h'
      | inr h' => exact Or.inr (mem_erase b x hx l h')

/-- **Counting by injection.** -/
theorem count_inj (φ : A → Bool) (κ : A → B) :
    ∀ (P : List A) (ks : List B), nodupL P →
      (∀ p, memL p P → φ p = true → memL (κ p) ks) →
      (∀ p p', memL p P → memL p' P → φ p = true → φ p' = true → κ p = κ p' → p = p') →
      cnt (P.map φ) ≤ ks.length
  | [], _, _, _, _ => Nat.zero_le _
  | p :: P, ks, hnd, hin, hinj => by
    show cnt (φ p :: P.map φ) ≤ ks.length
    cases e : φ p with
    | false =>
      exact count_inj φ κ P ks hnd.2 (fun q hq => hin q (Or.inr hq))
        (fun q q' hq hq' => hinj q q' (Or.inr hq) (Or.inr hq'))
    | true =>
      have hk := hin p (Or.inl rfl) e
      have ih := count_inj φ κ P (eraseL (κ p) ks) hnd.2
        (fun q hq hφ => mem_erase (κ p) (κ q) (fun h => hnd.1 (by
          rw [hinj q p (Or.inr hq) (Or.inl rfl) hφ e h] at hq; exact hq)) ks (hin q (Or.inr hq) hφ))
        (fun q q' hq hq' => hinj q q' (Or.inr hq) (Or.inr hq'))
      show cnt (P.map φ) + 1 ≤ ks.length
      rw [← len_erase (κ p) ks hk]
      exact Nat.succ_le_succ ih

end InjCount

#print axioms InjCount.len_erase
#print axioms InjCount.count_inj
