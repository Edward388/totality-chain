/-
  lang/SimpCup1F — SC_MAP step S4b, piece (b1): the faces of the pieces of u ∪₁ v are pieces of faces. For a face
  del σ k of σ and the pieces F_i, M_i of lang/SimpCup1 (front and middle with q + 1 middle vertices):
      k ≤ i:            F_i^q(del σ k) = del (F_(i+1)^q σ) k                      (a face of a piece of δu ∪₁ v)
      i < k ≤ i + q:    F_i^q(del σ k) = del (F_i^q σ) (i+1) = del (F_(i+1)^q σ) (i+1) = F_i^(q+1) σ
                        M_i^q(del σ k) = del (M_i^(q+1) σ) (k − i)                (a face of a piece of u ∪₁ δv)
      k > i + q:        F_i^q(del σ (j + i+q+1)) = del (F_i^q σ) (j + 1 + i + 1)
  These identify the terms of δ(u ∪₁ v) with terms of δu ∪₁ v and u ∪₁ δv; the remaining ones (k = i, i + q at the
  ends of the middle piece) give u ∪ v and v ∪ u.
    del_app_lo, del_app_hi, len_take      deleting in a concatenation; length of a front segment
    face_lo, face_in, face_in', face_in_q, face_hi
  Lean 4 core plus lang/SimpCup1; proofs by hand, no axioms.
-/
import lang.SimpCup1

namespace SimpCup1F

open SimpCup SimpCob SimpCup1

section
variable {α : Type}

theorem del_app_lo : ∀ (A B : List α) (k : Nat), k < A.length → del (A ++ B) k = del A k ++ B
  | [], _, k, h => absurd h (Nat.not_lt_zero k)
  | _ :: _, _, 0, _ => rfl
  | a :: A, B, k + 1, h => congrArg (List.cons a) (del_app_lo A B k (Nat.lt_of_succ_lt_succ h))

theorem del_app_hi (B : List α) (j : Nat) : ∀ A : List α, del (A ++ B) (j + A.length) = A ++ del B j
  | [] => rfl
  | a :: A => congrArg (List.cons a) (del_app_hi B j A)

theorem len_take : ∀ (n : Nat) (σ : List α), n ≤ σ.length → (σ.take n).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, _ :: σ, h => congrArg Nat.succ (len_take n σ (Nat.le_of_succ_le_succ h))

theorem iq (i q : Nat) : i + 1 + q = i + q + 1 := succ_add' i q

/-- k ≤ i: the face of the front piece of index i is a face of the front piece of index i + 1. -/
theorem face_lo (i q k : Nat) (σ : List α) (h : k < i + 1) (hl : i + 2 ≤ σ.length) :
    front i q (del σ k) = del (front (i + 1) q σ) k := by
  rw [front_lo i q k σ h]
  show _ = del (σ.take (i + 2) ++ σ.drop (i + 1 + q)) k
  rw [iq, del_app_lo _ _ k (by rw [len_take (i + 2) σ hl]; exact Nat.lt_succ_of_lt h)]

/-- i < k ≤ i + q: the front piece loses v_(i+q). -/
theorem face_in (i q t : Nat) (σ : List α) (h : t < q) (hl : i + 1 ≤ σ.length) :
    front i q (del σ (t + (i + 1))) = del (front i q σ) (i + 1) := by
  rw [front_in i q t σ h]
  show _ = del (σ.take (i + 1) ++ σ.drop (i + q)) (i + 1)
  have e := del_app_hi (σ.drop (i + q)) 0 (σ.take (i + 1))
  rw [len_take (i + 1) σ hl, nzero_add] at e
  rw [e, del_drop0]

/-- i < k ≤ i + q: equally, the front piece of index i + 1 loses v_(i+1). -/
theorem face_in' (i q t : Nat) (σ : List α) (h : t < q) (hl : i + 2 ≤ σ.length) :
    front i q (del σ (t + (i + 1))) = del (front (i + 1) q σ) (i + 1) := by
  rw [front_in i q t σ h]
  show _ = del (σ.take (i + 2) ++ σ.drop (i + 1 + q)) (i + 1)
  rw [iq, del_app_lo _ _ (i + 1) (by rw [len_take (i + 2) σ hl]; exact Nat.lt_succ_self _), del_take]

/-- i < k ≤ i + q: the front piece is the front piece for a middle piece of q + 2 vertices. -/
theorem face_in_q (i q t : Nat) (σ : List α) (h : t < q) :
    front i q (del σ (t + (i + 1))) = front i (q + 1) σ :=
  front_in i q t σ h

/-- i < k ≤ i + q: the middle piece is a face of the middle piece with q + 2 vertices. -/
theorem mid_face (i q t : Nat) (σ : List α) (h : t < q) :
    mid i q (del σ (t + (i + 1))) = del (mid i (q + 1) σ) (t + 1) :=
  mid_in i q t σ h

/-- k > i + q: the front piece loses that vertex in its back part. -/
theorem face_hi (i q j : Nat) (σ : List α) (hl : i + 1 ≤ σ.length) :
    front i q (del σ (j + (i + q + 1))) = del (front i q σ) ((j + 1) + (i + 1)) := by
  rw [front_hi i q j σ]
  show _ = del (σ.take (i + 1) ++ σ.drop (i + q)) ((j + 1) + (i + 1))
  have e := del_app_hi (σ.drop (i + q)) (j + 1) (σ.take (i + 1))
  rw [len_take (i + 1) σ hl] at e
  rw [e]

end

end SimpCup1F

#print axioms SimpCup1F.del_app_lo
#print axioms SimpCup1F.del_app_hi
#print axioms SimpCup1F.len_take
#print axioms SimpCup1F.iq
#print axioms SimpCup1F.face_lo
#print axioms SimpCup1F.face_in
#print axioms SimpCup1F.face_in'
#print axioms SimpCup1F.face_in_q
#print axioms SimpCup1F.mid_face
#print axioms SimpCup1F.face_hi
