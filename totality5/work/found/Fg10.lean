/-
  T185 (Fagin: NP = ESO), part 10. found/Fg10 — reading the encoding of a
  structure by position: the unary block, the separators at the block
  offsets, the bit of R_i at the r-th tuple, and blanks after the end.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg9

namespace Found

namespace Fg

open Gt

theorem len_appG {X : Type} : (l l' : List X) → lenG (appG l l') = lenG l + lenG l'
  | [], l' => (Nat.zero_add _).symm
  | _ :: l, l' => by
    show lenG (appG l l') + 1 = lenG l + 1 + lenG l'
    rw [len_appG l l', Nat.add_right_comm]

theorem wAt_app_lt : (l l' : List Nat) → ∀ p, p < lenG l → wAt (appG l l') p = wAt l p
  | [], _, p, h => absurd h (Nat.not_lt_zero p)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, l', p + 1, h => wAt_app_lt l l' p (Nat.lt_of_succ_lt_succ h)

theorem wAt_app_ge : (l l' : List Nat) → ∀ j, wAt (appG l l') (j + lenG l) = wAt l' j
  | [], _, j => rfl
  | _ :: l, l', j => by
    show wAt (appG l l') (j + lenG l) = wAt l' j
    exact wAt_app_ge l l' j

theorem wAt_repl (x : Nat) : (d : Nat) → ∀ p, p < d → wAt (replG x d) p = x
  | 0, p, h => absurd h (Nat.not_lt_zero p)
  | _ + 1, 0, _ => rfl
  | d + 1, p + 1, h => wAt_repl x d p (Nat.lt_of_succ_lt_succ h)

theorem wAt_beyond : (l : List Nat) → ∀ p, lenG l ≤ p → wAt l p = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, p + 1, h => wAt_beyond l p (Nat.le_of_succ_le_succ h)

theorem len_upFrom : (k N : Nat) → lenG (upFrom k N) = N
  | _, 0 => rfl
  | k, N + 1 => congrArg (· + 1) (len_upFrom (k + 1) N)

theorem wAt_map_up (f : Nat → Nat) : (k N : Nat) → ∀ j, j < N → wAt (lmapG f (upFrom k N)) j = f (k + j)
  | _, 0, j, h => absurd h (Nat.not_lt_zero j)
  | k, N + 1, 0, _ => by rw [Nat.add_zero]; rfl
  | k, N + 1, j + 1, h => by
    show wAt (lmapG f (upFrom (k + 1) N)) j = f (k + (j + 1))
    rw [wAt_map_up f (k + 1) N j (Nat.lt_of_succ_lt_succ h), Nat.add_assoc, Nat.add_comm 1 j]

theorem relBits_eq (A : FStr) (i a : Nat) :
    relBits A i a = lmapG (fun j => bitOf (A.rel i (iterL A.n a j))) (upFrom 0 (A.n ^ a)) :=
  lmap_lmap _ _ _

theorem len_relBits (A : FStr) (i a : Nat) : lenG (relBits A i a) = A.n ^ a := by
  rw [relBits_eq, len_lmapG, len_upFrom]

theorem wAt_relBits (A : FStr) (i a r : Nat) (hr : r < A.n ^ a) :
    wAt (relBits A i a) r = bitOf (A.rel i (iterL A.n a r)) := by
  rw [relBits_eq, wAt_map_up _ 0 _ r hr, Nat.zero_add]

/-- the block offsets of the encoding -/
def offE (n : Nat) (ar : Nat → Nat) : Nat → Nat
  | 0 => n
  | i + 1 => offE n ar i + 1 + n ^ ar i

theorem len_relsEnc (ar : Nat → Nat) (A : FStr) : (i : Nat) → lenG (relsEnc ar A i) + A.n = offE A.n ar i
  | 0 => Nat.zero_add _
  | i + 1 => by
    show lenG (appG (relsEnc ar A i) (4 :: relBits A i (ar i))) + A.n = offE A.n ar i + 1 + A.n ^ ar i
    rw [len_appG, ← len_relsEnc ar A i]
    show lenG (relsEnc ar A i) + (lenG (relBits A i (ar i)) + 1) + A.n = lenG (relsEnc ar A i) + A.n + 1 + A.n ^ ar i
    rw [len_relBits, Nat.add_right_comm _ _ A.n, Nat.add_assoc (lenG (relsEnc ar A i) + A.n), Nat.add_comm (A.n ^ ar i) 1]

theorem len_relsEnc_mono (ar : Nat → Nat) (A : FStr) (i : Nat) : (M : Nat) → i ≤ M →
    lenG (relsEnc ar A i) ≤ lenG (relsEnc ar A M)
  | 0, h => by rw [Nat.le_antisymm h (Nat.zero_le _)]; exact Nat.le_refl _
  | M + 1, h => match Nat.decEq i (M + 1) with
    | isTrue e => by rw [e]; exact Nat.le_refl _
    | isFalse ne => by
      have q := len_relsEnc_mono ar A i M (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h ne))
      show _ ≤ lenG (appG (relsEnc ar A M) (4 :: relBits A M (ar M)))
      rw [len_appG]
      exact Nat.le_trans q (Nat.le_add_right _ _)

theorem relsEnc_block (ar : Nat → Nat) (A : FStr) : (M : Nat) → ∀ i, i < M → ∀ j, j < lenG (4 :: relBits A i (ar i)) →
    wAt (relsEnc ar A M) (j + lenG (relsEnc ar A i)) = wAt (4 :: relBits A i (ar i)) j
  | 0, i, h, _, _ => absurd h (Nat.not_lt_zero i)
  | M + 1, i, h, j, hj => by
    show wAt (appG (relsEnc ar A M) (4 :: relBits A M (ar M))) (j + lenG (relsEnc ar A i)) = _
    match Nat.decEq i M with
    | isTrue e =>
      subst e
      exact wAt_app_ge _ _ j
    | isFalse ne =>
      have hi : i < M := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne
      have hlt : j + lenG (relsEnc ar A i) < lenG (relsEnc ar A M) := by
        have q := len_relsEnc_mono ar A (i + 1) M hi
        have e : lenG (relsEnc ar A (i + 1)) = lenG (relsEnc ar A i) + lenG (4 :: relBits A i (ar i)) := len_appG _ _
        rw [e, Nat.add_comm (lenG (relsEnc ar A i))] at q
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hj _) q
      rw [wAt_app_lt _ _ _ hlt]
      exact relsEnc_block ar A M i hi j hj

variable (m : Nat) (ar : Nat → Nat) (A : FStr)

theorem wAt_enc_unary {p : Nat} (hp : p < A.n) : wAt (enc m ar A) p = 3 := by
  show wAt (appG (replG 3 A.n) (relsEnc ar A m)) p = 3
  rw [wAt_app_lt _ _ p (by rw [len_replG]; exact hp)]
  exact wAt_repl 3 A.n p hp

theorem wAt_enc_shift (j : Nat) : wAt (enc m ar A) (j + A.n) = wAt (relsEnc ar A m) j := by
  show wAt (appG (replG 3 A.n) (relsEnc ar A m)) (j + A.n) = _
  have q := wAt_app_ge (replG 3 A.n) (relsEnc ar A m) j
  rw [len_replG] at q
  exact q

theorem wAt_enc_sep {i : Nat} (hi : i < m) : wAt (enc m ar A) (offE A.n ar i) = 4 := by
  rw [← len_relsEnc ar A i, wAt_enc_shift]
  have q := relsEnc_block ar A m i hi 0 (Nat.zero_lt_succ _)
  rw [Nat.zero_add] at q
  exact q

theorem wAt_enc_bit {i r : Nat} (hi : i < m) (hr : r < A.n ^ ar i) :
    wAt (enc m ar A) (offE A.n ar i + 1 + r) = bitOf (A.rel i (iterL A.n (ar i) r)) := by
  rw [← len_relsEnc ar A i]
  have e : lenG (relsEnc ar A i) + A.n + 1 + r = (r + 1 + lenG (relsEnc ar A i)) + A.n := by
    rw [Nat.add_right_comm _ A.n 1, Nat.add_right_comm _ A.n r, Nat.add_assoc (lenG (relsEnc ar A i)) 1 r,
      Nat.add_comm (lenG (relsEnc ar A i)) (1 + r), Nat.add_comm 1 r]
  rw [e, wAt_enc_shift, relsEnc_block ar A m i hi (r + 1) (Nat.succ_lt_succ (by rw [len_relBits]; exact hr))]
  exact wAt_relBits A i (ar i) r hr

theorem wAt_enc_end {p : Nat} (hp : offE A.n ar m ≤ p) : wAt (enc m ar A) p = 0 := by
  apply wAt_beyond
  show lenG (appG (replG 3 A.n) (relsEnc ar A m)) ≤ p
  rw [len_appG, len_replG, Nat.add_comm, len_relsEnc]
  exact hp

end Fg

end Found

#print axioms Found.Fg.wAt_app_ge
#print axioms Found.Fg.wAt_relBits
#print axioms Found.Fg.len_relsEnc
#print axioms Found.Fg.wAt_enc_unary
#print axioms Found.Fg.wAt_enc_sep
#print axioms Found.Fg.wAt_enc_bit
#print axioms Found.Fg.wAt_enc_end
#print axioms Found.Fg.len_appG
#print axioms Found.Fg.wAt_app_lt
#print axioms Found.Fg.wAt_repl
#print axioms Found.Fg.wAt_beyond
#print axioms Found.Fg.len_upFrom
#print axioms Found.Fg.wAt_map_up
#print axioms Found.Fg.relBits_eq
#print axioms Found.Fg.len_relBits
#print axioms Found.Fg.len_relsEnc_mono
#print axioms Found.Fg.relsEnc_block
#print axioms Found.Fg.wAt_enc_shift
