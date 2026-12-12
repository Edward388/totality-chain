/-
  T185 (Fagin: NP = ESO), part 8. found/Fg8 — when the order symbol is the
  natural order on the universe, the tuple predicates are digit-list facts:
  least = 0, greatest = n - 1, immediate successor = +1, all-greatest =
  AllMaxL, lexicographic successor = incL; quantifying over whole d-tuples
  of variables is first-order definable.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg7

namespace Found

namespace Fg

open Gt

variable (ℓ : Nat) {A : FStr} (hN : ∀ x y, x < A.n → y < A.n → (ltR ℓ A x y ↔ x < y))

include hN in
theorem isMin_nat {x : Nat} (hx : x < A.n) : IsMin ℓ A x ↔ x = 0 :=
  ⟨fun h => match x, hx with
    | 0, _ => rfl
    | k + 1, hx => absurd ((hN k (k + 1) (Nat.lt_of_succ_lt hx) hx).2 (Nat.lt_succ_self k))
        (h k (Nat.lt_of_succ_lt hx)),
   fun h y hy hl => by
    rw [h] at hl
    exact Nat.not_lt_zero y ((hN y 0 hy (h ▸ hx)).1 hl)⟩

include hN in
theorem isMax_nat {x : Nat} (hx : x < A.n) : IsMax ℓ A x ↔ x + 1 = A.n :=
  ⟨fun h => (Nat.lt_or_ge (x + 1) A.n).elim
      (fun hl => absurd ((hN x (x + 1) hx hl).2 (Nat.lt_succ_self x)) (h (x + 1) hl))
      (fun hg => Nat.le_antisymm hx hg),
   fun h y hy hl => by
    have q := (hN x y hx hy).1 hl
    rw [← h] at hy
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le q (Nat.le_of_lt_succ hy))⟩

include hN in
theorem succ1_nat {x y : Nat} (hx : x < A.n) (hy : y < A.n) : Succ1 ℓ A x y ↔ y = x + 1 :=
  ⟨fun ⟨h1, h2⟩ => by
    have q := (hN x y hx hy).1 h1
    refine (Nat.lt_or_ge (x + 1) y).elim (fun hl => ?_) (fun hg => Nat.le_antisymm hg q)
    exact (h2 (x + 1) (Nat.lt_trans hl hy) ⟨(hN x (x + 1) hx (Nat.lt_trans hl hy)).2 (Nat.lt_succ_self x),
      (hN (x + 1) y (Nat.lt_trans hl hy) hy).2 hl⟩).elim,
   fun h => by
    subst h
    exact ⟨(hN x (x + 1) hx hy).2 (Nat.lt_succ_self x), fun z hz ⟨h1, h2⟩ => by
      have q1 := (hN x z hx hz).1 h1
      have q2 := (hN z (x + 1) hz hy).1 h2
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le q2 q1)⟩⟩

include hN in
theorem allMax_nat (v : Nat → Nat) : (as : List Nat) → DigitsLt A.n (lmapG v as) →
    (AllMax ℓ A v as ↔ AllMaxL A.n (lmapG v as))
  | [], _ => ⟨fun _ => trivial, fun _ => trivial⟩
  | _ :: as, ⟨ha, hs⟩ => ⟨fun ⟨h1, h2⟩ => ⟨(isMax_nat ℓ hN ha).1 h1, (allMax_nat v as hs).1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨(isMax_nat ℓ hN ha).2 h1, (allMax_nat v as hs).2 h2⟩⟩

include hN in
theorem allMin_nat (v : Nat → Nat) : (as : List Nat) → DigitsLt A.n (lmapG v as) →
    (AllMin ℓ A v as ↔ lmapG v as = replG 0 (lenG as))
  | [], _ => ⟨fun _ => rfl, fun _ => trivial⟩
  | a :: as, ⟨ha, hs⟩ => ⟨fun ⟨h1, h2⟩ => by
        show v a :: lmapG v as = 0 :: replG 0 (lenG as)
        rw [(isMin_nat ℓ hN ha).1 h1, (allMin_nat v as hs).1 h2],
      fun h => have e := List.cons.inj h
        ⟨(isMin_nat ℓ hN ha).2 e.1, (allMin_nat v as hs).2 e.2⟩⟩

include hN in
theorem tupSucc_nat (v : Nat → Nat) : (as bs : List Nat) → lenG as = lenG bs → DigitsLt A.n (lmapG v as) →
    DigitsLt A.n (lmapG v bs) →
    (TupSucc ℓ A v as bs ↔ (¬ AllMaxL A.n (lmapG v as) ∧ lmapG v bs = incL A.n (lmapG v as)))
  | [], [], _, _, _ => ⟨fun h => h.elim, fun ⟨h, _⟩ => (h trivial).elim⟩
  | a :: as, b :: bs, hl, ⟨ha, hs⟩, ⟨hb, ht⟩ => by
    have hl' : lenG as = lenG bs := Nat.succ.inj hl
    have ih := tupSucc_nat v as bs hl' hs ht
    match decAllMax A.n (lmapG v as) with
    | isTrue hL =>
      show _ ↔ (¬ (v a + 1 = A.n ∧ AllMaxL A.n (lmapG v as)) ∧ v b :: lmapG v bs = incL A.n (v a :: lmapG v as))
      rw [incL_cons_max A.n hL]
      constructor
      · intro h
        match h with
        | .inl ⟨_, h2⟩ => exact ((ih.1 h2).1 hL).elim
        | .inr ⟨h1, _, h3⟩ =>
          have e1 := (succ1_nat ℓ hN ha hb).1 h1
          have e3 := (allMin_nat ℓ hN v bs ht).1 h3
          refine ⟨fun ⟨q, _⟩ => ?_, ?_⟩
          · rw [e1, q] at hb; exact Nat.lt_irrefl _ hb
          · rw [e1, e3, ← hl', len_lmapG]
      · intro ⟨_, h2⟩
        have e := List.cons.inj h2
        refine .inr ⟨(succ1_nat ℓ hN ha hb).2 e.1, (allMax_nat ℓ hN v as hs).2 hL, (allMin_nat ℓ hN v bs ht).2 ?_⟩
        rw [e.2, len_lmapG, hl']
    | isFalse hL =>
      show _ ↔ (¬ (v a + 1 = A.n ∧ AllMaxL A.n (lmapG v as)) ∧ v b :: lmapG v bs = incL A.n (v a :: lmapG v as))
      rw [incL_cons_nmax A.n hL]
      constructor
      · intro h
        match h with
        | .inl ⟨h1, h2⟩ =>
          have r := ih.1 h2
          refine ⟨fun ⟨_, q⟩ => hL q, ?_⟩
          rw [h1, r.2]
        | .inr ⟨_, h2, _⟩ => exact (hL ((allMax_nat ℓ hN v as hs).1 h2)).elim
      · intro ⟨_, h2⟩
        have e := List.cons.inj h2
        exact .inl ⟨e.1.symm, ih.2 ⟨hL, e.2⟩⟩

end Fg

end Found

#print axioms Found.Fg.isMin_nat
#print axioms Found.Fg.isMax_nat
#print axioms Found.Fg.succ1_nat
#print axioms Found.Fg.allMax_nat
#print axioms Found.Fg.allMin_nat
#print axioms Found.Fg.tupSucc_nat
