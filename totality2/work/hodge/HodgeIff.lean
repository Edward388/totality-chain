/-
  hodge/HodgeIff.lean — T41 cycle 33: the converse direction at the level of exponent lists.

  Lean 4 core plus hodge/FermatFull, HodgeChain (dv_between), ESChain (rem_eq_mod).
    lsumL_append     Σ over a ++ b = Σ over a + Σ over b
    hodge_append     Shioda's inductive structure: Hodge characters of X_m^r and X_m^s concatenate to a
                     Hodge character of X_m^{r+s+2}
    all_mem          a Boolean `all` over a list gives the property for every member
    pair_sum_mod     (t(m−b)) % m + (t b) % m = m when (t b) % m ≠ 0, 0 < b < m
    pair_hodge       [b, m − b] satisfies Shioda's condition whenever every unit t has t·b ≢ 0
    pairs_hodge      every concatenation of pairs [b, m − b] is a Hodge character
  With FermatFull/FermatPrimes2 (Hodge ⇒ #b = #(m−b)): for prime m ≤ 47 a character is Hodge iff its
  count vector is symmetric, in every dimension.
-/
import hodge.FermatFull
import ESChain
import HodgeChain

namespace HodgeIff
open FTAChain FrobChain QRChain ESChain FermatPrime FermatFull HodgeChain

theorem lsumL_append (g : Nat → Nat) : ∀ a b : List Nat, lsumL g (a ++ b) = lsumL g a + lsumL g b
  | [], b => (Nat.zero_add _).symm
  | x :: a, b => by
    show g x + lsumL g (a ++ b) = g x + lsumL g a + lsumL g b
    rw [lsumL_append g a b, nadd_assoc]

theorem hodge_append (m : Nat) (a b : List Nat) (ha : HodgeList m a) (hb : HodgeList m b) :
    HodgeList m (a ++ b) := by
  intro t ht
  rw [lsumL_append, lsumL_append, ha t ht, hb t ht]

theorem all_mem {A : Type} (f : A → Bool) : ∀ l : List A, l.all f = true → ∀ x, x ∈ l → f x = true
  | [], _, x, hx => by cases hx
  | y :: l, h, x, hx => by
    have h' : (f y && l.all f) = true := h
    cases hx with
    | head => exact and_left h'
    | tail _ hx => exact all_mem f l (and_right h') x hx

/-- (t(m−b)) % m + (t b) % m = m, written with `rem` (= %). -/
theorem pair_sum_rem (m' t b : Nat) (hb : b ≤ m' + 1) (hnz : rem (m' + 1) (t * b) ≠ 0) :
    rem (m' + 1) (t * (m' + 1 - b)) + rem (m' + 1) (t * b) = m' + 1 := by
  have hsum : t * (m' + 1 - b) + t * b = t * (m' + 1) := by
    rw [← nleft_distrib, nadd_comm, add_sub_of_le' b (m' + 1) hb]
  apply dv_between (m' + 1)
  · -- divisible: r1 + r2 ≡ t(m) ≡ 0
    apply dv_of_rem_zero
    rw [rem_add_congr2 m' _ (t * (m' + 1 - b)) _ (t * b) (rem_idem m' _) (rem_idem m' _), hsum]
    exact rem_add_mul m' 0 t
  · cases Nat.eq_zero_or_pos (rem (m' + 1) (t * b)) with
    | inl h0 => exact absurd h0 hnz
    | inr hp => exact Nat.lt_of_lt_of_le hp (Nat.le_add_left _ _)
  · exact Nat.add_lt_add (rem_lt' m' _) (rem_lt' m' _)

/-- **A pair is Hodge.** -/
theorem pair_hodge (m' b : Nat) (hb : b ≤ m' + 1)
    (hnz : ∀ t, t ∈ FermatPrime.units (m' + 1) → rem (m' + 1) (t * b) ≠ 0) :
    HodgeList (m' + 1) [b, m' + 1 - b] := by
  intro t ht
  show 2 * (t * b % (m' + 1)) + (2 * (t * (m' + 1 - b) % (m' + 1)) + 0) = (m' + 1) + ((m' + 1) + 0)
  rw [← rem_eq_mod, ← rem_eq_mod]
  show 2 * rem (m' + 1) (t * b) + 2 * rem (m' + 1) (t * (m' + 1 - b)) = (m' + 1) + (m' + 1)
  rw [← nleft_distrib, nadd_comm (rem (m' + 1) (t * b)), pair_sum_rem m' t b hb (hnz t ht), Nat.two_mul]

def pairsList (m : Nat) : List Nat → List Nat
  | [] => []
  | b :: l => [b, m - b] ++ pairsList m l

/-- **Every concatenation of pairs is Hodge** (Shioda's linear-subspace characters, every dimension). -/
theorem pairs_hodge (m' : Nat) : ∀ l : List Nat,
    (∀ b, b ∈ l → b ≤ m' + 1 ∧ ∀ t, t ∈ FermatPrime.units (m' + 1) → rem (m' + 1) (t * b) ≠ 0) →
    HodgeList (m' + 1) (pairsList (m' + 1) l)
  | [], _ => fun _ _ => rfl
  | b :: l, h => hodge_append _ _ _
      (pair_hodge m' b (h b (List.Mem.head l)).1 (h b (List.Mem.head l)).2)
      (pairs_hodge m' l (fun b' hb' => h b' (List.Mem.tail b hb')))

/-- Instance: m = 7 — every unit t and every 0 < b < 7 have t·b ≢ 0, so every pair list is Hodge. -/
def nz7 : Bool := (FermatPrime.units 7).all (fun t => (List.range 7).all (fun b => Nat.beq b 0 || !(Nat.beq (rem 7 (t * b)) 0)))
set_option maxRecDepth 100000 in
theorem nz7_ok : nz7 = true := rfl

end HodgeIff

#print axioms HodgeIff.lsumL_append
#print axioms HodgeIff.hodge_append
#print axioms HodgeIff.all_mem
#print axioms HodgeIff.pair_sum_rem
#print axioms HodgeIff.pair_hodge
#print axioms HodgeIff.pairs_hodge
#print axioms HodgeIff.nz7_ok
