/-
  hodge/PairsSplit.lean — T41 cycle 1363 (goal G526c): three complementary pairs give a 2 + 4 split, every m.
    pair_mod        for gcd(t, m) = 1 and 0 < x < m:  ⟨tx⟩_m + ⟨t(m − x)⟩_m = m
    tsum_erase      a ∈ l ⇒ tsum(l) = ⟨ta⟩ + tsum(l.erase a);  len_erase, all_erase alongside
    pairs_tsum      a list passing allPairs (entries in (0, m)) has 2·tsum_t = length·m for every unit t
    bal_of_pairs    hence it is balanced
    has24_of_pairs  a nonempty allPairs list has a 2 + 4 split (has24): remove the first pair, the rest is pairs
    split24_of_pairs  if Pairs6.badP m = [] then every balanced character c ∈ sexts m with entries in (0, m) has a
                    2 + 4 split — so G526b (2 + 4 split for odd primes) follows from G529b (three pairs), and the
                    Kamiak certificates Pairs6 … Pairs6c give it for every odd prime p ≤ 29 (allPairs, badP copied verbatim from
                    hodge/Pairs6, a Kamiak root; instances in hodge/PairsSplitInst).

  Lean 4 core plus hodge/Split24 (has24), hodge/Conjugate (pair_gen),
  hodge/APPairGen (euclid), hodge/FamBal (all_filter, beq_refl'), hodge/ModHand, hodge/GcdHand, hodge/BalAppend.
-/
import hodge.Split24
import hodge.Conjugate
import hodge.APPairGen
import hodge.FamBal
import hodge.ModHand
import hodge.GcdHand
import hodge.BalAppend

namespace PairsSplit
open Indecomp Len6Decomp Split24

/-- the same definitions as hodge/Pairs6 (which is a Kamiak root: its rfl proofs are heavy) -/
def allPairs (m : Nat) : Nat → List Nat → Bool
  | 0, _ => false
  | _, [] => true
  | f + 1, x :: l => l.contains (m - x) && allPairs m f (l.erase (m - x))

def badP (m : Nat) : List (List Nat) := (sexts m).filter (fun c => bal m c && !allPairs m 7 c)

theorem andL : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem andR : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

theorem pair_mod (m' t x : Nat) (hg : Nat.gcd t (m' + 1) = 1) (hx0 : 0 < x) (hxm : x < m' + 1) :
    (t * x) % (m' + 1) + (t * (m' + 1 - x)) % (m' + 1) = m' + 1 := by
  have hy : (m' + 1 - x) + x = m' + 1 := GcdHand.sub_add' x (m' + 1) (Nat.le_of_lt hxm)
  generalize hyd : m' + 1 - x = y at hy ⊢
  have e : t * x + t * y = 0 + t * (m' + 1) := by rw [← hy]; lib_nat
  apply Conjugate.pair_gen m' (t * x) (t * y)
  · rw [ESChain.rem_eq_mod, e, ModHand.add_mul_mod' 0 (m' + 1) (Nat.succ_pos m') t, ModHand.mod_lt' 0 (m' + 1) (Nat.succ_pos m')]
  · intro hd
    cases hd with
    | intro q hq =>
      have ⟨k, hk⟩ := APPairGen.euclid t (m' + 1) (m' + 1) y hg ⟨q, by rw [hq]; lib_nat⟩ ⟨y, by lib_nat⟩
      cases k with
      | zero =>
        rw [hk, Nat.mul_zero, Nat.zero_add] at hy
        rw [hy] at hxm
        exact Nat.lt_irrefl _ hxm
      | succ k =>
        rw [hk] at hy
        have e2 : (m' + 1) * (k + 1) + x = (m' + 1) + ((m' + 1) * k + x) := by lib_nat
        rw [e2] at hy
        have hy' : (m' + 1) + ((m' + 1) * k + x) = (m' + 1) + 0 := hy
        have z := BalAppend.add_cancel _ _ _ hy'
        have x0 : x = 0 := Nat.eq_zero_of_add_eq_zero_left z
        rw [x0] at hx0
        exact Nat.lt_irrefl _ hx0

theorem erase_head (x : Nat) (l : List Nat) : (x :: l).erase x = l := by
  show (match x == x with | true => l | false => x :: l.erase x) = l
  rw [show (x == x) = true from FamBal.beq_refl' x]

theorem beq_symm_false (a b : Nat) (h : (a == b) = false) : (b == a) = false := by
  cases e : (b == a) with
  | false => rfl
  | true =>
    have hb : b = a := Nat.eq_of_beq_eq_true e
    rw [hb, show (a == a) = true from FamBal.beq_refl' a] at h
    exact Bool.noConfusion h

theorem contains_tail (a b : Nat) (l : List Nat) (hab : (a == b) = false) (h : (b :: l).contains a = true) :
    l.contains a = true := by
  have h' : (match a == b with | true => true | false => l.contains a) = true := h
  rw [hab] at h'; exact h'

theorem erase_tail (a b : Nat) (l : List Nat) (hab : (a == b) = false) : (b :: l).erase a = b :: l.erase a := by
  show (match b == a with | true => l | false => b :: l.erase a) = _
  rw [beq_symm_false a b hab]

theorem tsum_erase (m t a : Nat) : ∀ l : List Nat, l.contains a = true → tsum m t l = (t * a) % m + tsum m t (l.erase a)
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    cases hab : (a == b) with
    | true =>
      have e : a = b := Nat.eq_of_beq_eq_true hab
      rw [← e, erase_head]
      rfl
    | false =>
      rw [erase_tail a b l hab]
      show (t * b) % m + tsum m t l = (t * a) % m + ((t * b) % m + tsum m t (l.erase a))
      rw [tsum_erase m t a l (contains_tail a b l hab h)]
      lib_nat

theorem len_erase (a : Nat) : ∀ l : List Nat, l.contains a = true → (l.erase a).length + 1 = l.length
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    cases hab : (a == b) with
    | true =>
      have e : a = b := Nat.eq_of_beq_eq_true hab
      rw [← e, erase_head]
      rfl
    | false =>
      rw [erase_tail a b l hab]
      show (l.erase a).length + 1 + 1 = l.length + 1
      rw [len_erase a l (contains_tail a b l hab h)]

theorem all_erase (P : Nat → Bool) (a : Nat) : ∀ l : List Nat, l.all P = true → (l.erase a).all P = true
  | [], _ => rfl
  | b :: l, h => by
    have h' : (P b && l.all P) = true := h
    cases hab : (a == b) with
    | true =>
      have e : a = b := Nat.eq_of_beq_eq_true hab
      rw [← e, erase_head]
      exact andR h'
    | false =>
      rw [erase_tail a b l hab]
      show (P b && (l.erase a).all P) = true
      rw [andL h', all_erase P a l (andR h')]
      rfl

def inR (m x : Nat) : Bool := Nat.blt 0 x && Nat.blt x m

theorem pairs_tsum (m' t : Nat) (hg : Nat.gcd t (m' + 1) = 1) : ∀ (f : Nat) (l : List Nat),
    l.all (inR (m' + 1)) = true → allPairs (m' + 1) f l = true →
    tsum (m' + 1) t l + tsum (m' + 1) t l = l.length * (m' + 1)
  | 0, _, _, h => Bool.noConfusion h
  | _ + 1, [], _, _ => by show 0 + 0 = 0 * (m' + 1); rw [Nat.zero_mul]
  | f + 1, x :: l, hr, h => by
    have h' : (l.contains (m' + 1 - x) && allPairs (m' + 1) f (l.erase (m' + 1 - x))) = true := h
    have hr' : (inR (m' + 1) x && l.all (inR (m' + 1))) = true := hr
    have hx := andL hr'
    have hx0 : 0 < x := Nat.le_of_ble_eq_true (andL hx)
    have hxm : x < m' + 1 := Nat.le_of_ble_eq_true (andR hx)
    have ih := pairs_tsum m' t hg f (l.erase (m' + 1 - x)) (all_erase _ _ l (andR hr')) (andR h')
    have pm := pair_mod m' t x hg hx0 hxm
    have te := tsum_erase (m' + 1) t (m' + 1 - x) l (andL h')
    have le := len_erase (m' + 1 - x) l (andL h')
    show (t * x) % (m' + 1) + tsum (m' + 1) t l + ((t * x) % (m' + 1) + tsum (m' + 1) t l) = (l.length + 1) * (m' + 1)
    rw [te, ← le]
    generalize tsum (m' + 1) t (l.erase (m' + 1 - x)) = R at ih ⊢
    generalize (l.erase (m' + 1 - x)).length = L at ih ⊢
    generalize (t * x) % (m' + 1) = A at pm ⊢
    generalize (t * (m' + 1 - x)) % (m' + 1) = B at pm ⊢
    rw [show A + (B + R) + (A + (B + R)) = (A + B) + (A + B) + (R + R) by lib_nat, pm, ih]
    lib_nat

theorem bal_of_pairs (m' f : Nat) (l : List Nat) (hr : l.all (inR (m' + 1)) = true) (h : allPairs (m' + 1) f l = true) :
    bal (m' + 1) l = true := by
  show ((List.range (m' + 1)).filter (fun t => Nat.beq (Nat.gcd t (m' + 1)) 1)).all
    (fun t => Nat.beq (tsum (m' + 1) t l + tsum (m' + 1) t l) (l.length * (m' + 1))) = true
  apply FamBal.all_filter
  intro t ht
  show Nat.beq (tsum (m' + 1) t l + tsum (m' + 1) t l) (l.length * (m' + 1)) = true
  rw [pairs_tsum m' t (Nat.eq_of_beq_eq_true ht) f l hr h]
  exact FamBal.beq_refl' _

theorem has24_of_pairs (m' x : Nat) (l : List Nat) (hr : (x :: l).all (inR (m' + 1)) = true)
    (h : allPairs (m' + 1) 7 (x :: l) = true) : has24 (m' + 1) (x :: l) = true := by
  have h' : (l.contains (m' + 1 - x) && allPairs (m' + 1) 6 (l.erase (m' + 1 - x))) = true := h
  have hr' : (inR (m' + 1) x && l.all (inR (m' + 1))) = true := hr
  have hb := bal_of_pairs m' 6 _ (all_erase _ _ l (andR hr')) (andR h')
  show ((((x :: l).erase x).contains (m' + 1 - x) && bal (m' + 1) (((x :: l).erase x).erase (m' + 1 - x))) || _) = true
  rw [erase_head, andL h', hb]
  rfl

theorem mem_filter_gen {α : Type} (pr : α → Bool) (t : α) (hp : pr t = true) : ∀ l : List α, t ∈ l → t ∈ l.filter pr
  | [], h => nomatch h
  | x :: l, h => by
    cases hx : pr x with
    | false =>
      have e : (x :: l).filter pr = l.filter pr := by show (match pr x with | true => x :: l.filter pr | false => l.filter pr) = _; rw [hx]
      rw [e]
      cases h with
      | head => rw [hp] at hx; exact nomatch hx
      | tail _ h' => exact mem_filter_gen pr t hp l h'
    | true =>
      have e : (x :: l).filter pr = x :: l.filter pr := by show (match pr x with | true => x :: l.filter pr | false => l.filter pr) = _; rw [hx]
      rw [e]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_filter_gen pr t hp l h')

theorem split24_of_pairs (m' : Nat) (hP : badP (m' + 1) = []) (c : List Nat) (hc : c ∈ sexts (m' + 1))
    (hr : c.all (inR (m' + 1)) = true) (hne : c ≠ []) (hb : bal (m' + 1) c = true) : has24 (m' + 1) c = true := by
  have hp : allPairs (m' + 1) 7 c = true := by
    cases e : allPairs (m' + 1) 7 c with
    | true => rfl
    | false =>
      have hm : c ∈ badP (m' + 1) :=
        mem_filter_gen (fun c => bal (m' + 1) c && !allPairs (m' + 1) 7 c) c (by show (bal (m' + 1) c && !allPairs (m' + 1) 7 c) = true; rw [hb, e]; rfl) _ hc
      rw [hP] at hm
      exact absurd hm (List.not_mem_nil)
  cases c with
  | nil => exact absurd rfl hne
  | cons x l => exact has24_of_pairs m' x l hr hp

end PairsSplit

#print axioms PairsSplit.andL
#print axioms PairsSplit.andR
#print axioms PairsSplit.pair_mod
#print axioms PairsSplit.erase_head
#print axioms PairsSplit.beq_symm_false
#print axioms PairsSplit.contains_tail
#print axioms PairsSplit.erase_tail
#print axioms PairsSplit.tsum_erase
#print axioms PairsSplit.len_erase
#print axioms PairsSplit.all_erase
#print axioms PairsSplit.pairs_tsum
#print axioms PairsSplit.bal_of_pairs
#print axioms PairsSplit.has24_of_pairs
#print axioms PairsSplit.mem_filter_gen
#print axioms PairsSplit.split24_of_pairs
