/-
  lib/acc/AccChunk.lean — T46 shared library, P vs NP cell 5' (round 739). **Removing a chunk from a list.**
  rm L a t deletes the t entries at positions a .. a + t - 1. Its entries are entries of L (rm_mem), it stays
  duplicate-free (rm_nd), it has length |L| - t when a + t <= |L| (rm_len), and two chunks [a, a + t1), [b, b + t2)
  with a + t1 <= b together keep every entry: each entry of L survives in one of the two (rm_cover).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSelSum
namespace LibAccChunk
set_option autoImplicit false
open LibAccFacetList (memB nd)

def rm : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | x :: L, a + 1, t => x :: rm L a t
  | _ :: L, 0, t + 1 => rm L 0 t
  | x :: L, 0, 0 => x :: L

theorem rm_mem (y : Nat) : ∀ (L : List Nat) (a t : Nat), memB (rm L a t) y = true → memB L y = true
  | [], _, _, h => h
  | x :: L, a + 1, t, h => by
    have h' : (Nat.beq y x || memB (rm L a t) y) = true := h
    show (Nat.beq y x || memB L y) = true
    cases e : Nat.beq y x
    · rw [e, Bool.false_or] at h'; rw [Bool.false_or]; exact rm_mem y L a t h'
    · rfl
  | x :: L, 0, t + 1, h => by
    show (Nat.beq y x || memB L y) = true
    rw [rm_mem y L 0 t h, Bool.or_true]
  | _ :: _, 0, 0, h => h

theorem rm_nd : ∀ (L : List Nat) (a t : Nat), nd L = true → nd (rm L a t) = true
  | [], _, _, _ => rfl
  | x :: L, a + 1, t, h => by
    have h' : (!memB L x && nd L) = true := h
    show (!memB (rm L a t) x && nd (rm L a t)) = true
    cases e : memB L x
    · rw [e] at h'
      cases f : memB (rm L a t) x
      · rw [rm_nd L a t h']; rfl
      · rw [rm_mem x L a t f] at e; exact Bool.noConfusion e
    · rw [e] at h'; exact Bool.noConfusion h'
  | x :: L, 0, t + 1, h => by
    have h' : (!memB L x && nd L) = true := h
    cases e : nd L
    · rw [e, Bool.and_false] at h'; exact Bool.noConfusion h'
    · exact rm_nd L 0 t e
  | _ :: _, 0, 0, h => h

theorem rm_len : ∀ (L : List Nat) (a t : Nat), a + t ≤ L.length → (rm L a t).length + t = L.length
  | [], a, t, h => by
    have z : a + t = 0 := Nat.le_antisymm h (Nat.zero_le _)
    have zt : t = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left t a) (Nat.le_of_eq z)) (Nat.zero_le _)
    rw [zt]; rfl
  | x :: L, a + 1, t, h => by
    show (rm L a t).length + 1 + t = L.length + 1
    rw [Nat.add_right_comm, rm_len L a t (Nat.le_of_succ_le_succ (by rw [Nat.add_right_comm] at h; exact h))]
  | _ :: L, 0, t + 1, h => by
    show (rm L 0 t).length + (t + 1) = L.length + 1
    rw [← Nat.add_assoc, rm_len L 0 t (Nat.le_of_succ_le_succ h)]
  | _ :: _, 0, 0, _ => rfl

/-- **Two disjoint chunks: every entry survives in one of the two remainders.** -/
theorem rm_cover (y : Nat) : ∀ (L : List Nat) (a t1 b t2 : Nat), a + t1 ≤ b → memB L y = true →
    (memB (rm L a t1) y || memB (rm L b t2) y) = true
  | [], _, _, _, _, _, h => Bool.noConfusion h
  | _ :: _, a + 1, t1, 0, _, hab, _ => absurd (Nat.le_trans (Nat.le_add_right (a + 1) t1) hab) (Nat.not_succ_le_zero a)
  | x :: L, a + 1, t1, b + 1, t2, hab, hy => by
    have hy' : (Nat.beq y x || memB L y) = true := hy
    show ((Nat.beq y x || memB (rm L a t1) y) || (Nat.beq y x || memB (rm L b t2) y)) = true
    cases e : Nat.beq y x
    · rw [e, Bool.false_or] at hy'
      rw [Bool.false_or, Bool.false_or]
      exact rm_cover y L a t1 b t2 (Nat.le_of_succ_le_succ (by rw [Nat.add_right_comm] at hab; exact hab)) hy'
    · rfl
  | _ :: _, 0, t1 + 1, 0, _, hab, _ => absurd (Nat.le_trans (Nat.le_add_left (t1 + 1) 0) hab) (Nat.not_succ_le_zero t1)
  | x :: L, 0, t1 + 1, b + 1, t2, hab, hy => by
    have hy' : (Nat.beq y x || memB L y) = true := hy
    show (memB (rm L 0 t1) y || (Nat.beq y x || memB (rm L b t2) y)) = true
    cases e : Nat.beq y x
    · rw [e, Bool.false_or] at hy'
      rw [Bool.false_or]
      exact rm_cover y L 0 t1 b t2 (by rw [Nat.zero_add] at hab ⊢; exact Nat.le_of_succ_le_succ hab) hy'
    · rw [Bool.true_or, Bool.or_true]
  | x :: L, 0, 0, b, t2, _, hy => by
    show (memB (x :: L) y || memB (rm (x :: L) b t2) y) = true
    rw [hy]; rfl

end LibAccChunk

#print axioms LibAccChunk.rm
#print axioms LibAccChunk.rm_mem
#print axioms LibAccChunk.rm_nd
#print axioms LibAccChunk.rm_len
#print axioms LibAccChunk.rm_cover
