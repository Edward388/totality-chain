/-
  lib/SqList.lean — T46 shared library: lists of values on the first residues and the half-range of squares
  (characteristic p = k + 1 = 2m + 1, no zero divisors, 1 ≠ 0):
    lstF f m        [f (castN m), …, f (castN 0)];  len_lstF, mem_lstF, dist_lstF
    sq_inj          i < j ≤ m ⇒ (castN i)² ≠ (castN j)²
    cross           for lists A, B: a common element, or every element of B differs from every element of A
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadFixed
import lib.PtFpFix

namespace LibSqList
open DetChain LibRing LibPoly

variable {R : Type} [DecidableEq R] (K : CRing R)

def lstF (f : R → R) : Nat → List R
  | 0 => [f (castN K 0)]
  | m + 1 => f (castN K (m + 1)) :: lstF f m

omit [DecidableEq R] in
theorem len_lstF (f : R → R) : ∀ m, (lstF K f m).length = m + 1
  | 0 => rfl
  | m + 1 => by show (lstF K f m).length + 1 = m + 1 + 1; rw [len_lstF f m]

omit [DecidableEq R] in
theorem mem_lstF (f : R → R) (y : R) : ∀ m, y ∈ lstF K f m → ∃ i, i ≤ m ∧ y = f (castN K i)
  | 0, h => by
    cases h with
    | head => exact ⟨0, Nat.le_refl 0, rfl⟩
    | tail _ h' => exact nomatch h'
  | m + 1, h => by
    cases h with
    | head => exact ⟨m + 1, Nat.le_refl _, rfl⟩
    | tail _ h' => match mem_lstF f y m h' with
      | ⟨i, hi, e⟩ => exact ⟨i, Nat.le_succ_of_le hi, e⟩

omit [DecidableEq R] in
theorem dist_lstF (f : R → R) (M : Nat) (hf : ∀ i j, i < j → j ≤ M → f (castN K i) ≠ f (castN K j)) :
    ∀ m, m ≤ M → Dist (lstF K f m)
  | 0, _ => ⟨(fun _ h => nomatch h), trivial⟩
  | m + 1, hm => ⟨(fun b hb => match mem_lstF K f b m hb with
      | ⟨i, hi, e⟩ => by rw [e]; exact hf i (m + 1) (Nat.lt_succ_of_le hi) hm),
    dist_lstF f M hf m (Nat.le_of_succ_le hm)⟩

omit K in
theorem mem_or' (a : R) : ∀ l : List R, a ∈ l ∨ ∀ b, b ∈ l → b ≠ a
  | [] => Or.inr (fun _ h => nomatch h)
  | c :: l =>
    if h : c = a then Or.inl (h ▸ List.Mem.head l)
    else match mem_or' a l with
      | Or.inl hm => Or.inl (List.Mem.tail c hm)
      | Or.inr hn => Or.inr (fun b hb => by
          cases hb with
          | head => exact h
          | tail _ hb' => exact hn b hb')

omit K in
theorem cross (A : List R) : ∀ B : List R, (∃ y, y ∈ B ∧ y ∈ A) ∨ (∀ y, y ∈ B → ∀ x, x ∈ A → x ≠ y)
  | [] => Or.inr (fun _ h => nomatch h)
  | b :: B =>
    match mem_or' b A with
    | Or.inl hb => Or.inl ⟨b, List.Mem.head _, hb⟩
    | Or.inr hb => match cross A B with
      | Or.inl ⟨y, hy, hyA⟩ => Or.inl ⟨y, List.Mem.tail _ hy, hyA⟩
      | Or.inr hn => Or.inr (fun y hy x hx => by
          cases hy with
          | head => exact hb x hx
          | tail _ hy' => exact hn y hy' x hx)

omit [DecidableEq R] in
theorem sq_inj (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K) (h10 : K.one ≠ K.zero)
    (m : Nat) (hk : k = 2 * m) (i j : Nat) (hij : i < j) (hj : j ≤ m) :
    K.mul (castN K i) (castN K i) ≠ K.mul (castN K j) (castN K j) := by
  intro e
  have hjk : j < k + 1 := by
    rw [hk]; exact Nat.lt_succ_of_le (Nat.le_trans hj (show m ≤ 2 * m by lib_nat_le))
  match Nat.le.dest (Nat.succ_le_of_lt hij) with
  | ⟨d, hd⟩ =>
    have hj' : j = i + (d + 1) := by rw [← hd]; lib_nat
    have hprod : K.mul (K.add (castN K j) (K.neg (castN K i))) (castN K (i + j)) = K.zero := by
      rw [LibBinom.castN_add]
      calc K.mul (K.add (castN K j) (K.neg (castN K i))) (K.add (castN K i) (castN K j))
          = K.add (K.mul (castN K j) (castN K j)) (K.neg (K.mul (castN K i) (castN K i))) := by
            generalize castN K i = u; generalize castN K j = v; lib_ring
        _ = K.zero := by rw [← e]; generalize K.mul (castN K i) (castN K i) = u; lib_ring
    cases hK _ _ hprod with
    | inl h1 =>
      apply LibCastNChar.castN_inj K k hc hp h10 i d (by rw [← hj']; exact hjk)
      rw [← hj']
      calc castN K i = K.add (castN K i) (K.add (castN K j) (K.neg (castN K i))) := by rw [h1]; lib_ring
        _ = castN K j := by generalize castN K i = u; generalize castN K j = v; lib_ring
    | inr h2 =>
      apply LibCastNChar.castN_ne K k hc hp h10 (i + j)
        (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le i) hij) (Nat.le_add_left j i))
      · rw [hk]
        exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (Nat.add_lt_add_right hij j))
          (Nat.le_trans (Nat.add_le_add hj hj) (show m + m ≤ 2 * m by lib_nat_le)))
      · exact h2

end LibSqList

#print axioms LibSqList.len_lstF
#print axioms LibSqList.mem_lstF
#print axioms LibSqList.dist_lstF
#print axioms LibSqList.mem_or'
#print axioms LibSqList.cross
#print axioms LibSqList.sq_inj
