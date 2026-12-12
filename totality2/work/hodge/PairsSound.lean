/-
  hodge/PairsSound.lean — T41 cycle 824 (goal G535): soundness of the pair test. If allPairs m f c = true (c is a
  union of complementary pairs {x, m − x}, 0 < x < m), then c is balanced, every m. With Pairs6Small / Pairs4 this
  makes those rfl lists full classifications (balanced ⇔ union of pairs) at the listed primes.

  Lean 4 core plus hodge/Pairs6Small (allPairs), hodge/PairBal (pair_bal), hodge/BalAppend, hodge/QFamHalf
  (bal_congr). Own erase/contains reasoning (core List.perm_cons_erase and contains_iff_mem use propext).
    erase_tsum    y ∈ l (contains) ⇒ T_t(l) = ⟨ty⟩ + T_t(l.erase y), |l| = |l.erase y| + 1
    pairs_sound   the statement
-/
import hodge.Pairs6Small
import hodge.QFamHalf

namespace PairsSound
open Indecomp HalfGeneral BalAppend PairBal QFamHalf Pairs6Small GcdHand

theorem beq_nat (x y : Nat) : (x == y) = Nat.beq x y := rfl

theorem erase_tsum (m t y : Nat) : ∀ l : List Nat, l.contains y = true →
    tsum m t l = (t * y) % m + tsum m t (l.erase y) ∧ l.length = (l.erase y).length + 1
  | [], h => Bool.noConfusion h
  | x :: l, h => by
    cases e : Nat.beq x y with
    | true =>
      have xy : x = y := Nat.eq_of_beq_eq_true e
      have er : (x :: l).erase y = l := by
        show (match x == y with | true => l | false => x :: l.erase y) = l
        rw [beq_nat, e]
      rw [er, xy]; exact ⟨rfl, rfl⟩
    | false =>
      have er : (x :: l).erase y = x :: l.erase y := by
        show (match x == y with | true => l | false => x :: l.erase y) = x :: l.erase y
        rw [beq_nat, e]
      have hc : l.contains y = true := by
        have eyx : Nat.beq y x = false := by
          cases q : Nat.beq y x with
          | false => rfl
          | true => rw [Nat.eq_of_beq_eq_true q, HalfGeneral.beq_self] at e; exact Bool.noConfusion e
        have h' : (match y == x with | true => true | false => List.elem y l) = true := h
        rw [beq_nat, eyx] at h'; exact h'
      have ih := erase_tsum m t y l hc
      rw [er]
      refine ⟨?_, ?_⟩
      · show (t * x) % m + tsum m t l = (t * y) % m + ((t * x) % m + tsum m t (l.erase y))
        rw [ih.1]; lib_nat
      · show l.length + 1 = (l.erase y).length + 1 + 1
        rw [ih.2]

theorem pairs_sound (m' : Nat) : ∀ (f : Nat) (c : List Nat), (∀ x, x ∈ c → 0 < x ∧ x < m' + 1) →
    allPairs (m' + 1) f c = true → bal (m' + 1) c = true
  | 0, _, _, h => Bool.noConfusion h
  | _ + 1, [], _, _ => PairBal.bal_nil _
  | f + 1, x :: l, hr, h => by
    have h' : (l.contains (m' + 1 - x) && allPairs (m' + 1) f (l.erase (m' + 1 - x))) = true := h
    cases e : l.contains (m' + 1 - x) with
    | false => rw [e] at h'; exact Bool.noConfusion h'
    | true =>
      rw [e] at h'
      have hx := hr x (List.Mem.head _)
      have hs : x + (m' + 1 - x) = m' + 1 := by rw [Nat.add_comm]; exact sub_add' _ _ (Nat.le_of_lt hx.2)
      have hy0 : 0 < m' + 1 - x := by
        cases hc : m' + 1 - x with
        | zero => rw [hc, Nat.add_zero] at hs; rw [hs] at hx; exact absurd hx.2 (Nat.lt_irrefl _)
        | succ c => exact Nat.succ_pos c
      have P := pair_bal m' x (m' + 1 - x) hs hx.1 hy0
      -- the rest is balanced by induction; members of l.erase are members of l
      have mem_er : ∀ z, z ∈ l.erase (m' + 1 - x) → z ∈ l := fun z hz => mem_erase' z l hz
      have R := pairs_sound m' f (l.erase (m' + 1 - x)) (fun z hz => hr z (List.Mem.tail _ (mem_er z hz))) h'
      have big := bal_append _ _ _ P R
      have es := erase_tsum (m' + 1) 0 (m' + 1 - x) l e
      apply bal_congr _ _ _ _ _ big
      · intro t
        have es := erase_tsum (m' + 1) t (m' + 1 - x) l e
        show tsum (m' + 1) t ([x, m' + 1 - x] ++ l.erase (m' + 1 - x)) = (t * x) % (m' + 1) + tsum (m' + 1) t l
        rw [tsum_app, es.1]
        show (t * x) % (m' + 1) + ((t * (m' + 1 - x)) % (m' + 1) + 0) + tsum (m' + 1) t (l.erase (m' + 1 - x))
          = (t * x) % (m' + 1) + ((t * (m' + 1 - x)) % (m' + 1) + tsum (m' + 1) t (l.erase (m' + 1 - x)))
        lib_nat
      · show ([x, m' + 1 - x] ++ l.erase (m' + 1 - x)).length = l.length + 1
        rw [len_app, es.2]; show 2 + (l.erase (m' + 1 - x)).length = (l.erase (m' + 1 - x)).length + 1 + 1
        lib_nat
where
  mem_erase' (z : Nat) : ∀ (l : List Nat) {y : Nat}, z ∈ l.erase y → z ∈ l
    | [], _, h => by cases h
    | a :: l, y, h => by
      cases e : Nat.beq a y with
      | true =>
        have er : (a :: l).erase y = l := by
          show (match a == y with | true => l | false => a :: l.erase y) = l
          rw [beq_nat, e]
        rw [er] at h; exact List.Mem.tail _ h
      | false =>
        have er : (a :: l).erase y = a :: l.erase y := by
          show (match a == y with | true => l | false => a :: l.erase y) = a :: l.erase y
          rw [beq_nat, e]
        rw [er] at h
        cases h with
        | head => exact List.Mem.head _
        | tail _ h2 => exact List.Mem.tail _ (mem_erase' z l h2)

end PairsSound

#print axioms PairsSound.erase_tsum
#print axioms PairsSound.pairs_sound
