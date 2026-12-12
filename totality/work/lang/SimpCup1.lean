/-
  lang/SimpCup1 — SC_MAP step S4b (graded commutativity by Steenrod's cup-1 product), piece (a): the definition and
  the faces of its two pieces. For a p-cochain u and a q-cochain v, on a simplex σ = (v0, …, v_(p+q−1)),
      (u ∪₁ v)(σ) = Σ_(i<p) (−1)^((p−i)(q+1)) u(F_i σ) v(M_i σ),
      F_i σ = (v0, …, vi, v_(i+q), …),   M_i σ = (vi, …, v_(i+q)),
  with the sign written (−1)^(p(q+1)) (−1)^(i(q+1)) (no subtraction). The coboundary formula
      δ(u ∪₁ v) = (−1)^(p+q+1) u∪v + (−1)^(pq+p+q) v∪u + δu ∪₁ v + (−1)^p u ∪₁ δv
  was checked numerically (work/data/sc/cup1_test3.py, p, q ≤ 5); its proof expands δ over the faces del σ k, which
  fall before vertex i, strictly inside the middle piece, or after vertex i + q:
    front_lo, mid_lo       k ≤ i:        F_i(del σ k) = del (take (i+2) σ) k ++ drop (i+q+1) σ,  M_i(del σ k) = M_(i+1) σ
    front_in, mid_in       i < k ≤ i+q:  F_i(del σ k) = take (i+1) σ ++ drop (i+q+1) σ,  M_i(del σ k) = del (M_i' σ) (k − i)
    front_hi, mid_hi       k > i+q:      F_i(del σ k) = take (i+1) σ ++ del (drop (i+q) σ) (k − i − q),  M_i(del σ k) = M_i σ
  Lean 4 core plus lang/SimpCob; proofs by hand, no axioms.
-/
import lang.SimpCob

namespace SimpCup1

open DetChain LibSum SimpCup SimpCob

section
variable {α : Type}

/-- the front piece (v0, …, vi, v_(i+q), …). -/
def front (i q : Nat) (σ : List α) : List α := σ.take (i + 1) ++ σ.drop (i + q)

/-- the middle piece (vi, …, v_(i+q)). -/
def mid (i q : Nat) (σ : List α) : List α := (σ.drop i).take (q + 1)

theorem lt_add_r : ∀ (a b : Nat), a < a + b + 1
  | a, 0 => Nat.lt_succ_self a
  | a, b + 1 => Nat.lt_succ_of_lt (lt_add_r a b)

theorem lt_of_lt_add {k a : Nat} (b : Nat) (h : k < a + 1) : k < a + b + 1 :=
  Nat.lt_of_lt_of_le h (Nat.succ_le_succ (Nat.le_add_right a b))

theorem add_lt_l {t q : Nat} (h : t < q) : ∀ i : Nat, i + t < i + q
  | 0 => by rw [nzero_add, nzero_add]; exact h
  | i + 1 => by
    rw [SimpCup.succ_add' i t, SimpCup.succ_add' i q]
    exact Nat.succ_lt_succ (add_lt_l h i)

theorem nadd_assoc (a b : Nat) : ∀ c : Nat, a + b + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (nadd_assoc a b c)

/-- a face before vertex i + 1: the front piece loses that vertex. -/
theorem front_lo (i q k : Nat) (σ : List α) (h : k < i + 1) :
    front i q (del σ k) = del (σ.take (i + 2)) k ++ σ.drop (i + q + 1) := by
  show (del σ k).take (i + 1) ++ (del σ k).drop (i + q) = _
  rw [take_del i k σ h, drop_del (i + q) k σ (lt_of_lt_add q h)]

/-- a face before vertex i + 1: the middle piece moves one vertex to the right. -/
theorem mid_lo (i q k : Nat) (σ : List α) (h : k < i + 1) : mid i q (del σ k) = mid (i + 1) q σ := by
  show ((del σ k).drop i).take (q + 1) = (σ.drop (i + 1)).take (q + 1)
  rw [drop_del i k σ h]

/-- a face strictly after vertex i and up to i + q: the front piece is untouched. -/
theorem front_in (i q t : Nat) (σ : List α) (h : t < q) :
    front i q (del σ (t + (i + 1))) = σ.take (i + 1) ++ σ.drop (i + q + 1) := by
  show (del σ (t + (i + 1))).take (i + 1) ++ (del σ (t + (i + 1))).drop (i + q) = _
  have hk : t + (i + 1) < i + q + 1 := by
    show (t + i) + 1 < (i + q) + 1
    rw [nadd_comm t i]
    exact Nat.succ_lt_succ (add_lt_l h i)
  rw [take_del_hi t i σ, drop_del (i + q) (t + (i + 1)) σ hk]

/-- a face strictly after vertex i and up to i + q: the middle piece loses vertex t + 1 (counted from vi). -/
theorem mid_in (i q t : Nat) (σ : List α) (h : t < q) :
    mid i q (del σ (t + (i + 1))) = del ((σ.drop i).take (q + 2)) (t + 1) := by
  show ((del σ (t + (i + 1))).drop i).take (q + 1) = _
  rw [drop_del_hi t i σ, take_del q (t + 1) (σ.drop i) (Nat.succ_lt_succ h)]

/-- a face after vertex i + q: the front piece loses it in its back part. -/
theorem front_hi (i q j : Nat) (σ : List α) :
    front i q (del σ (j + (i + q + 1))) = σ.take (i + 1) ++ del (σ.drop (i + q)) (j + 1) := by
  show (del σ (j + (i + q + 1))).take (i + 1) ++ (del σ (j + (i + q + 1))).drop (i + q) = _
  have e : j + (i + q + 1) = (j + q) + (i + 1) :=
    congrArg Nat.succ ((congrArg (fun x => j + x) (nadd_comm i q)).trans (nadd_assoc j q i).symm)
  rw [drop_del_hi j (i + q) σ, e, take_del_hi (j + q) i σ]

/-- a face after vertex i + q: the middle piece is untouched. -/
theorem mid_hi (i q j : Nat) (σ : List α) : mid i q (del σ (j + (i + q + 1))) = mid i q σ := by
  show ((del σ (j + (i + q + 1))).drop i).take (q + 1) = (σ.drop i).take (q + 1)
  have e : j + (i + q + 1) = (j + q) + (i + 1) :=
    congrArg Nat.succ ((congrArg (fun x => j + x) (nadd_comm i q)).trans (nadd_assoc j q i).symm)
  rw [e, drop_del_hi (j + q) i σ]
  have e2 : j + q + 1 = j + (q + 1) := rfl
  rw [e2, take_del_hi j q (σ.drop i)]

end

variable {R : Type} (K : CRing R)

/-- **Steenrod's cup-1 product** of a p-cochain u and a q-cochain v. -/
def cup1 (p q : Nat) (u v : List Nat → R) : List Nat → R := fun σ =>
  K.mul (sg K (p * (q + 1)))
    (sum (toSemi K) (fun i => K.mul (sg K (i * (q + 1))) (K.mul (u (front i q σ)) (v (mid i q σ)))) (rng p))

/-- u ∪₁ v vanishes for p = 0. -/
theorem cup1_zero (q : Nat) (u v : List Nat → R) (σ : List Nat) : cup1 K 0 q u v σ = K.zero := by
  show K.mul (sg K (0 * (q + 1))) K.zero = K.zero
  exact mul_zero K _

end SimpCup1

#print axioms SimpCup1.lt_add_r
#print axioms SimpCup1.lt_of_lt_add
#print axioms SimpCup1.add_lt_l
#print axioms SimpCup1.nadd_assoc
#print axioms SimpCup1.front_lo
#print axioms SimpCup1.mid_lo
#print axioms SimpCup1.front_in
#print axioms SimpCup1.mid_in
#print axioms SimpCup1.front_hi
#print axioms SimpCup1.mid_hi
#print axioms SimpCup1.cup1_zero
