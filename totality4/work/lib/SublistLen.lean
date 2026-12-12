/-
  lib/SublistLen.lean — T46 shared library: lengths of sublists and the cast of naturals into an ordered ring.

    sublist_len    S ⊑ l ⇒ |S| ≤ |l|                         (Nat.le, by hand)
    castN_add_     castN (m + n) = castN m + castN n          (any commutative ring)
    castN_le_add   castN m ≤ castN (m + d)                     (ordered ring)
    castN_mono     m ≤ n ⇒ castN m ≤ castN n
    castN_sub      S ⊑ l ⇒ castN |S| ≤ castN |l|
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumPowMean

namespace LibSublistLen
open DetChain LibRing YMChain LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

theorem sublist_len {A : Type} {S l : List A} (h : List.Sublist S l) : S.length ≤ l.length := by
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons _ _ ih => exact Nat.le_succ_of_le ih
  | cons_cons _ _ ih => exact Nat.succ_le_succ ih

theorem castN_add_ (m : Nat) : ∀ n : Nat, castN K (m + n) = K.add (castN K m) (castN K n)
  | 0 => by show castN K m = K.add (castN K m) K.zero; lib_ring
  | n + 1 => by
    show K.add K.one (castN K (m + n)) = K.add (castN K m) (K.add K.one (castN K n))
    rw [castN_add_ m n]; lib_ring

theorem castN_le_add (m d : Nat) : O.le (castN K m) (castN K (m + d)) := by
  rw [castN_add_ K m d]
  exact congr_le K O (by lib_ring) rfl
    (O.add_le_add _ _ _ _ (O.le_refl (castN K m)) (LibPsumPowMean.castN_nn K O d))

theorem castN_mono {m n : Nat} (h : m ≤ n) : O.le (castN K m) (castN K n) := by
  induction h with
  | refl => exact O.le_refl _
  | step _ ih => exact O.le_trans _ _ _ ih (castN_le_add K O _ 1)

theorem castN_sub {A : Type} {S l : List A} (h : List.Sublist S l) : O.le (castN K S.length) (castN K l.length) :=
  castN_mono K O (sublist_len h)

end LibSublistLen

#print axioms LibSublistLen.sublist_len
#print axioms LibSublistLen.castN_add_
#print axioms LibSublistLen.castN_le_add
#print axioms LibSublistLen.castN_mono
#print axioms LibSublistLen.castN_sub
