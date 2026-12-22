/-
  lib/acc/AccNatProof.lean — T46 shared library, P vs NP cell 5' (round 7, 7a of work/PNP_MAG.md): the natural-proofs
  barrier as a counting statement. A property P of truth tables (List Bool) is
    useful against a family tt : Nat → List Bool (keys < K; e.g. the tables of an ACC0 pseudorandom function family)
      when P (tt key) = false for every key < K,
    large when at least D of the 2^N tables of length N satisfy P.
    nat_dist   a useful and large P is a test that accepts no key table and at least D random tables: it distinguishes
               the family from random with advantage D / 2^N (cntP P (map tt keys) = 0, D ≤ cntP P allTables)
    useful_of_lb  every P that certifies "no ACC0 formula of size ≤ s computes this table" is useful against any family
               whose tables have such formulas
  So, if ACC0 has pseudorandom functions of size s (no efficient test has advantage D/2^N), a lower bound against
  ACC0 size s cannot come from a large, efficiently testable property (GoodW proofs must be non-natural).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSelfMag

namespace LibAccNatProof
open LibAccNechCount LibAccNechED

def cntP (P : List Bool → Bool) : List (List Bool) → Nat
  | [] => 0
  | t :: l => cond (P t) 1 0 + cntP P l

theorem cnt_zero (P : List Bool → Bool) : ∀ l : List (List Bool), (∀ t, LibAccMcsp.Mem t l → P t = false) → cntP P l = 0
  | [], _ => rfl
  | t :: l, h => by
    show cond (P t) 1 0 + cntP P l = 0
    rw [h t (Or.inl rfl), cnt_zero P l (fun s hs => h s (Or.inr hs))]; rfl

theorem cnt_le (P : List Bool → Bool) : ∀ l : List (List Bool), cntP P l ≤ l.length
  | [] => Nat.le_refl 0
  | t :: l => by
    show cond (P t) 1 0 + cntP P l ≤ l.length + 1
    rw [Nat.add_comm]
    exact Nat.add_le_add (cnt_le P l) (by cases P t <;> decide)

/-- **Natural property ⇒ distinguisher.** -/
theorem nat_dist (P : List Bool → Bool) (tt : Nat → List Bool) (K N D : Nat)
    (useful : ∀ key, key < K → P (tt key) = false) (large : D ≤ cntP P (allB N)) :
    cntP P (LibAccMcsp.mapB tt (rng K)) = 0 ∧ D ≤ cntP P (allB N) ∧ cntP P (allB N) ≤ 2 ^ N := by
  refine ⟨cnt_zero P _ (fun t ht => ?_), large, ?_⟩
  · match LibAccMcsp.mem_map_inv tt t _ ht with
    | ⟨key, hk, ek⟩ => rw [ek]; exact useful key (LibAccCoEdCnf.rngM_lt K key hk)
  · have h := cnt_le P (allB N); rw [len_allB] at h; exact h

/-- **Lower-bound properties are useful.** -/
theorem useful_of_lb (P : List Bool → Bool) (Easy : List Bool → Prop) (tt : Nat → List Bool) (K : Nat)
    (sound : ∀ t, P t = true → ¬ Easy t) (easy : ∀ key, key < K → Easy (tt key)) :
    ∀ key, key < K → P (tt key) = false := fun key hk => by
  cases h : P (tt key) with
  | false => rfl
  | true => exact absurd (easy key hk) (sound _ h)

end LibAccNatProof

#print axioms LibAccNatProof.cnt_zero
#print axioms LibAccNatProof.cnt_le
#print axioms LibAccNatProof.nat_dist
#print axioms LibAccNatProof.useful_of_lb
