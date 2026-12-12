/-
  lang/SimpCup1E — SC_MAP step S4b, piece (b2b-1): the end faces in the cup-1 coboundary formula. After the three
  ranges of lang/SimpCup1S are matched, δu ∪₁ v keeps the faces i, i + 1 of its front pieces F_i and u ∪₁ δv keeps the
  end faces 0, q + 1 of its middle pieces M_i^(q+1). These are again pieces:
      ∂_(i+1) F_i^q σ = F_i^(q+1) σ          ∂_(i+1) F_(i+1)^q σ = F_i^(q+1) σ      (they cancel in pairs)
      ∂_0 M_i^(q+1) σ = M_(i+1)^q σ           ∂_(q+1) M_i^(q+1) σ = M_i^q σ
  and at the two ends they give the cup products (|σ| = p + q + 1):
      ∂_0 F_0^q σ = drop q σ,  M_0^q σ = take (q+1) σ        (v ∪ u)
      ∂_(p+1) F_p^q σ = take (p+1) σ,  M_p^q σ = drop p σ    (u ∪ v)
    hi_end, lo_end, mid0, midq, end0_front, end0_mid, endp_front, endp_mid
  Lean 4 core plus lang/SimpCup1S; proofs by hand, no axioms.
-/
import lang.SimpCup1S

namespace SimpCup1E

open SimpCup SimpCob SimpCup1 SimpCup1F

section
variable {α : Type}

theorem drop_drop1 : ∀ (i : Nat) (σ : List α), (σ.drop i).drop 1 = σ.drop (i + 1)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | i + 1, _ :: σ => drop_drop1 i σ

/-- the face after vertex i of F_i^q is F_i^(q+1). -/
theorem hi_end (i q : Nat) (σ : List α) (hl : i + 1 ≤ σ.length) : del (front i q σ) (i + 1) = front i (q + 1) σ := by
  show del (σ.take (i + 1) ++ σ.drop (i + q)) (i + 1) = σ.take (i + 1) ++ σ.drop (i + q + 1)
  have e := del_app_hi (σ.drop (i + q)) 0 (σ.take (i + 1))
  rw [len_take (i + 1) σ hl, nzero_add] at e
  rw [e, del_drop0]

/-- the face at vertex i + 1 of F_(i+1)^q is also F_i^(q+1). -/
theorem lo_end (i q : Nat) (σ : List α) (hl : i + 2 ≤ σ.length) :
    del (front (i + 1) q σ) (i + 1) = front i (q + 1) σ := by
  show del (σ.take (i + 2) ++ σ.drop (i + 1 + q)) (i + 1) = σ.take (i + 1) ++ σ.drop (i + q + 1)
  rw [iq, del_app_lo _ _ (i + 1) (by rw [len_take (i + 2) σ hl]; exact Nat.lt_succ_self _), del_take]

/-- the first face of M_i^(q+1) is M_(i+1)^q. -/
theorem mid0 (i q : Nat) (σ : List α) : del (mid i (q + 1) σ) 0 = mid (i + 1) q σ := by
  show del ((σ.drop i).take (q + 2)) 0 = (σ.drop (i + 1)).take (q + 1)
  rw [← drop_drop1 i σ]
  exact d0 (q + 1) (σ.drop i)
where
  d0 : ∀ (n : Nat) (l : List α), del (l.take (n + 1)) 0 = (l.drop 1).take n
    | _, [] => by
      show ([] : List α) = (([] : List α).drop 1).take _
      exact (take_nil' _).symm
    | _, _ :: _ => rfl

/-- the last face of M_i^(q+1) is M_i^q. -/
theorem midq (i q : Nat) (σ : List α) : del (mid i (q + 1) σ) (q + 1) = mid i q σ :=
  del_take (q + 1) (σ.drop i)

/-- v ∪ u end: ∂_0 F_0^q σ = drop q σ. -/
theorem end0_front (q : Nat) (σ : List α) (hl : 1 ≤ σ.length) : del (front 0 q σ) 0 = σ.drop q := by
  show del (σ.take 1 ++ σ.drop (0 + q)) 0 = σ.drop q
  rw [nzero_add]
  match σ, hl with
  | _ :: _, _ => rfl

/-- v ∪ u end: M_0^q σ = take (q+1) σ. -/
theorem end0_mid (q : Nat) (σ : List α) : mid 0 q σ = σ.take (q + 1) := rfl

theorem drop_len : ∀ (σ : List α) (n : Nat), σ.length ≤ n → σ.drop n = []
  | [], n, _ => drop_nil' n
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: σ, n + 1, h => drop_len σ n (Nat.le_of_succ_le_succ h)

theorem take_len' : ∀ (σ : List α) (n : Nat), σ.length ≤ n → σ.take n = σ
  | [], n, _ => take_nil' n
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x :: σ, n + 1, h => congrArg (List.cons x) (take_len' σ n (Nat.le_of_succ_le_succ h))

theorem len_drop : ∀ (n : Nat) (σ : List α) (m : Nat), σ.length = n + m → (σ.drop n).length = m
  | 0, _, m, h => h.trans (nzero_add m)
  | n + 1, σ, m, h =>
    match σ, h with
    | [], h => Nat.noConfusion (h.trans (SimpCup.succ_add' n m))
    | _ :: σ, h => len_drop n σ m (Nat.succ.inj (h.trans (SimpCup.succ_add' n m)))

/-- u ∪ v end: ∂_(p+1) F_p^q σ = take (p+1) σ when |σ| = p + q + 1. -/
theorem endp_front (p q : Nat) (σ : List α) (hl : σ.length = p + q + 1) :
    del (front p q σ) (p + 1) = σ.take (p + 1) := by
  rw [hi_end p q σ (by rw [hl]; exact Nat.succ_le_succ (Nat.le_add_right p q))]
  show σ.take (p + 1) ++ σ.drop (p + q + 1) = σ.take (p + 1)
  rw [drop_len σ (p + q + 1) (by rw [hl]; exact Nat.le_refl _), LibSum.app_nil]

/-- u ∪ v end: M_p^q σ = drop p σ when |σ| = p + q + 1. -/
theorem endp_mid (p q : Nat) (σ : List α) (hl : σ.length = p + q + 1) : mid p q σ = σ.drop p :=
  take_len' (σ.drop p) (q + 1) (Nat.le_of_eq (len_drop p σ (q + 1) hl))

end

end SimpCup1E

#print axioms SimpCup1E.drop_drop1
#print axioms SimpCup1E.hi_end
#print axioms SimpCup1E.lo_end
#print axioms SimpCup1E.mid0
#print axioms SimpCup1E.midq
#print axioms SimpCup1E.end0_front
#print axioms SimpCup1E.end0_mid
#print axioms SimpCup1E.drop_len
#print axioms SimpCup1E.take_len'
#print axioms SimpCup1E.len_drop
#print axioms SimpCup1E.endp_front
#print axioms SimpCup1E.endp_mid
