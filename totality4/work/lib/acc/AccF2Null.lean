/-
  lib/acc/AccF2Null.lean — T46 shared library, P vs NP cell 5' (round 1380, ladder Z4a for zs4_z2). Gaussian elimination
  over GF(2), stated as a dimension bound for null spaces: for any rows R 0, ..., R (B-1) in {0,1}^N there are k vectors
  V 0, ..., V (k-1), independent below N (LibAccF2Perp.Indep), all orthogonal to every row, with N <= k + B (null_basis).
  Induction on B: start from the unit vectors; for a new row r pick a vector V j0 with odd product against r, replace each
  other V m by V m xor (V m . r) V j0 and drop V j0 (the last vector is moved into its slot). Point-update lemmas for the
  inner product (dot_upd_c, dot_upd_f) carry the reindexing. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF2OrthDim
namespace LibAccF2Null
set_option autoImplicit false
open LibAccF2Enum (upd dot dot_agree upd_lt upd_self)
open LibAccF2Perp (comb dot_xor dot_and dot_congr2 Indep search search_t search_f)
open LibAccF2OrthDim (dot_comm dotz)

theorem beq_ff {i j : Nat} (h : i ≠ j) : Nat.beq i j = false := by
  cases e : Nat.beq i j with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

/-- the inner product only looks below k in its second argument. -/
theorem dot_agree2 (c : Nat → Bool) : ∀ k (f g : Nat → Bool), (∀ j, j < k → f j = g j) → dot k c f = dot k c g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    show xor (dot k c f) (c k && f k) = xor (dot k c g) (c k && g k)
    rw [dot_agree2 c k f g (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem dot_upd_c (b : Bool) (c f : Nat → Bool) (p : Nat) : ∀ k, p < k →
    dot k (upd p b c) f = xor (dot k c f) (xor b (c p) && f p)
  | 0, h => absurd h (Nat.not_lt_zero p)
  | k + 1, h => by
    show xor (dot k (upd p b c) f) (upd p b c k && f k) = xor (xor (dot k c f) (c k && f k)) (xor b (c p) && f p)
    cases Nat.lt_or_ge p k with
    | inl hl =>
      rw [dot_upd_c b c f p k hl]
      have e : upd p b c k = c k := by
        show cond (Nat.beq k p) b (c k) = c k
        rw [beq_ff (Nat.ne_of_gt hl)]; rfl
      rw [e]
      generalize dot k c f = d; generalize c k = x; generalize (xor b (c p) && f p) = y; generalize f k = z
      cases d <;> cases x <;> cases y <;> cases z <;> rfl
    | inr hg =>
      have hp : p = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst hp
      rw [dot_agree f p (upd p b c) c (fun i hi => upd_lt p b c i hi), upd_self]
      generalize dot p c f = d; generalize c p = x; generalize f p = z
      cases d <;> cases x <;> cases b <;> cases z <;> rfl

theorem dot_upd_f (b : Bool) (c f : Nat → Bool) (p : Nat) : ∀ k, p < k →
    dot k c (upd p b f) = xor (dot k c f) (c p && xor b (f p))
  | 0, h => absurd h (Nat.not_lt_zero p)
  | k + 1, h => by
    show xor (dot k c (upd p b f)) (c k && upd p b f k) = xor (xor (dot k c f) (c k && f k)) (c p && xor b (f p))
    cases Nat.lt_or_ge p k with
    | inl hl =>
      rw [dot_upd_f b c f p k hl]
      have e : upd p b f k = f k := by
        show cond (Nat.beq k p) b (f k) = f k
        rw [beq_ff (Nat.ne_of_gt hl)]; rfl
      rw [e]
      generalize dot k c f = d; generalize c k = x; generalize (c p && xor b (f p)) = y; generalize f k = z
      cases d <;> cases x <;> cases y <;> cases z <;> rfl
    | inr hg =>
      have hp : p = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst hp
      rw [dot_agree2 c p (upd p b f) f (fun i hi => upd_lt p b f i hi), upd_self]
      generalize dot p c f = d; generalize c p = x; generalize f p = z
      cases d <;> cases x <;> cases b <;> cases z <;> rfl

/-- dot against a unit vector: zero when the coordinate is not below M. -/
theorem dot_unit0 (c : Nat → Bool) (i : Nat) : ∀ M, M ≤ i → dot M c (fun j => Nat.beq i j) = false
  | 0, _ => rfl
  | M + 1, h => by
    show xor (dot M c (fun j => Nat.beq i j)) (c M && Nat.beq i M) = false
    rw [dot_unit0 c i M (Nat.le_of_succ_le h), beq_ff (Nat.ne_of_gt h)]
    cases c M <;> rfl

/-- dot against a unit vector reads one coordinate. -/
theorem dot_unit (c : Nat → Bool) (i : Nat) : ∀ M, i < M → dot M c (fun j => Nat.beq i j) = c i
  | 0, h => absurd h (Nat.not_lt_zero i)
  | M + 1, h => by
    show xor (dot M c (fun j => Nat.beq i j)) (c M && Nat.beq i M) = c i
    cases Nat.lt_or_ge i M with
    | inl hl =>
      rw [dot_unit c i M hl, beq_ff (Nat.ne_of_lt hl)]
      cases c i <;> cases c M <;> rfl
    | inr hg =>
      have hi : i = M := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst hi
      rw [dot_unit0 c i i (Nat.le_refl i), LibAccF2Enum.beq_self i]
      cases c i <;> rfl

theorem dot_and_r (c w : Nat → Bool) (s : Bool) : ∀ k, dot k c (fun j => w j && s) = (dot k c w && s)
  | 0 => rfl
  | k + 1 => by
    show xor (dot k c (fun j => w j && s)) (c k && (w k && s)) = (xor (dot k c w) (c k && w k) && s)
    rw [dot_and_r c w s k]
    generalize dot k c w = d; cases d <;> cases c k <;> cases w k <;> cases s <;> rfl

theorem dot_first_xor (x y w : Nat → Bool) (N : Nat) :
    dot N (fun i => xor (x i) (y i)) w = xor (dot N x w) (dot N y w) := by
  rw [dot_comm _ w N, dot_xor w x y N, dot_comm w x N, dot_comm w y N]

theorem dot_first_and (t : Bool) (y w : Nat → Bool) (N : Nat) : dot N (fun i => t && y i) w = (t && dot N y w) := by
  rw [dot_comm _ w N, dot_and w t y N, dot_comm w y N]

/-- the reindexing map: slot j0 receives the last vector k'. -/
def sg (j0 k' j : Nat) : Nat := cond (Nat.beq j j0) k' j

theorem sg_lt (j0 k' j : Nat) (hj : j < k') : sg j0 k' j < k' + 1 := by
  show cond (Nat.beq j j0) k' j < k' + 1
  cases Nat.beq j j0 with
  | true => exact Nat.lt_succ_self k'
  | false => exact Nat.lt_succ_of_lt hj

/-- one elimination step. -/
def elim (V : Nat → Nat → Bool) (a : Nat → Bool) (j0 k' : Nat) : Nat → Nat → Bool :=
  fun j i => xor (V (sg j0 k' j) i) (a (sg j0 k' j) && V j0 i)

theorem comb_elim (k' : Nat) (c : Nat → Bool) (V : Nat → Nat → Bool) (a : Nat → Bool) (j0 i : Nat) :
    comb k' c (elim V a j0 k') i =
      xor (dot k' c (fun j => V (sg j0 k' j) i)) (dot k' c (fun j => a (sg j0 k' j)) && V j0 i) := by
  show dot k' c (fun j => xor (V (sg j0 k' j) i) (a (sg j0 k' j) && V j0 i)) = _
  rw [dot_xor c _ _ k', dot_and_r c (fun j => a (sg j0 k' j)) (V j0 i) k']

theorem elim_indep (N k' : Nat) (V : Nat → Nat → Bool) (a : Nat → Bool) (j0 : Nat) (hj0 : j0 < k' + 1)
    (hI : Indep N (k' + 1) V) : Indep N k' (elim V a j0 k') := by
  intro c hc
  cases Nat.lt_or_ge j0 k' with
  | inl hl =>
    have hz : ∀ i, i < N →
        comb (k' + 1) (upd k' (c j0) (upd j0 (dot k' c (fun j => a (sg j0 k' j))) c)) V i = false := fun i hi => by
      have h1 := hc i hi
      rw [comb_elim] at h1
      have e2 : dot k' c (fun j => V (sg j0 k' j) i) = dot k' c (upd j0 (V k' i) (fun m => V m i)) :=
        dot_congr2 c _ _ k' (fun j => by
          show V (cond (Nat.beq j j0) k' j) i = cond (Nat.beq j j0) (V k' i) (V j i)
          cases Nat.beq j j0 <;> rfl)
      rw [e2, dot_upd_f (V k' i) c (fun m => V m i) j0 k' hl] at h1
      show xor (dot k' (upd k' (c j0) (upd j0 (dot k' c (fun j => a (sg j0 k' j))) c)) (fun m => V m i))
          (upd k' (c j0) (upd j0 (dot k' c (fun j => a (sg j0 k' j))) c) k' && V k' i) = false
      rw [upd_self, dot_agree (fun m => V m i) k' _ (upd j0 (dot k' c (fun j => a (sg j0 k' j))) c)
        (fun m hm => upd_lt k' _ _ m hm), dot_upd_c _ c (fun m => V m i) j0 k' hl]
      revert h1
      generalize dot k' c (fun m => V m i) = D
      generalize dot k' c (fun j => a (sg j0 k' j)) = X
      generalize c j0 = y; generalize V j0 i = u; generalize V k' i = v
      cases D <;> cases X <;> cases y <;> cases u <;> cases v <;> exact id
    have hc' := hI _ hz
    intro j hj
    cases e : Nat.beq j j0 with
    | true =>
      have hjj : j = j0 := Nat.eq_of_beq_eq_true e
      subst hjj
      have := hc' k' (Nat.lt_succ_self k')
      rw [upd_self] at this; exact this
    | false =>
      have := hc' j (Nat.lt_succ_of_lt hj)
      rw [upd_lt k' _ _ j hj] at this
      have e3 : upd j0 (dot k' c (fun j => a (sg j0 k' j))) c j = c j := by
        show cond (Nat.beq j j0) _ (c j) = c j
        rw [e]; rfl
      rw [e3] at this; exact this
  | inr hg =>
    have hjk : j0 = k' := Nat.le_antisymm (Nat.le_of_lt_succ hj0) hg
    subst hjk
    have hz : ∀ i, i < N → comb (j0 + 1) (upd j0 (dot j0 c (fun j => a (sg j0 j0 j))) c) V i = false := fun i hi => by
      have h1 := hc i hi
      rw [comb_elim] at h1
      have e2 : dot j0 c (fun j => V (sg j0 j0 j) i) = dot j0 c (fun m => V m i) :=
        dot_agree2 c j0 _ _ (fun j hj => by
          show V (cond (Nat.beq j j0) j0 j) i = V j i
          rw [beq_ff (Nat.ne_of_lt hj)]; rfl)
      rw [e2] at h1
      show xor (dot j0 (upd j0 (dot j0 c (fun j => a (sg j0 j0 j))) c) (fun m => V m i))
          (upd j0 (dot j0 c (fun j => a (sg j0 j0 j))) c j0 && V j0 i) = false
      rw [upd_self, dot_agree (fun m => V m i) j0 _ c (fun m hm => upd_lt j0 _ _ m hm)]
      exact h1
    have hc' := hI _ hz
    intro j hj
    have := hc' j (Nat.lt_succ_of_lt hj)
    rw [upd_lt j0 _ _ j hj] at this; exact this

/-- **null_basis**: the null space of B rows has N - B independent vectors. -/
theorem null_basis (N : Nat) (R : Nat → Nat → Bool) : ∀ B, Exists fun k => Exists fun V : Nat → Nat → Bool =>
    N ≤ k + B ∧ Indep N k V ∧ ∀ j, j < k → ∀ t, t < B → dot N (V j) (R t) = false
  | 0 => ⟨N, fun j i => Nat.beq i j, Nat.le_refl _,
      fun c hc j hj => (dot_unit c j N hj).symm.trans (hc j hj),
      fun _ _ t ht => absurd ht (Nat.not_lt_zero t)⟩
  | B + 1 => by
    have ⟨k, V, hk, hI, hN⟩ := null_basis N R B
    cases hs : search k (fun m => dot N (V m) (R B)) with
    | false =>
      refine ⟨k, V, Nat.le_trans hk (Nat.le_succ _), hI, ?_⟩
      intro j hj t ht
      cases Nat.lt_or_ge t B with
      | inl hl => exact hN j hj t hl
      | inr hg =>
        have htB : t = B := Nat.le_antisymm (Nat.le_of_lt_succ ht) hg
        rw [htB]; exact search_f k _ hs j hj
    | true =>
      have ⟨j0, hj0, ha⟩ := search_t k _ hs
      cases k with
      | zero => exact absurd hj0 (Nat.not_lt_zero _)
      | succ k' =>
        have e : k' + 1 + B = k' + (B + 1) := by lib_nat
        refine ⟨k', elim V (fun m => dot N (V m) (R B)) j0 k', e ▸ hk, elim_indep N k' V _ j0 hj0 hI, ?_⟩
        intro j hj t ht
        show dot N (fun i => xor (V (sg j0 k' j) i) (dot N (V (sg j0 k' j)) (R B) && V j0 i)) (R t) = false
        rw [dot_first_xor, dot_first_and]
        cases Nat.lt_or_ge t B with
        | inl hl => rw [hN _ (sg_lt j0 k' j hj) t hl, hN j0 hj0 t hl]; cases dot N (V (sg j0 k' j)) (R B) <;> rfl
        | inr hg =>
          have htB : t = B := Nat.le_antisymm (Nat.le_of_lt_succ ht) hg
          rw [htB, ha]
          cases dot N (V (sg j0 k' j)) (R B) <;> rfl

end LibAccF2Null

#print axioms LibAccF2Null.null_basis
#print axioms LibAccF2Null.elim_indep
#print axioms LibAccF2Null.comb_elim
#print axioms LibAccF2Null.dot_upd_c
#print axioms LibAccF2Null.dot_upd_f
#print axioms LibAccF2Null.dot_unit
#print axioms LibAccF2Null.dot_unit0
#print axioms LibAccF2Null.dot_agree2
#print axioms LibAccF2Null.dot_and_r
#print axioms LibAccF2Null.dot_first_xor
#print axioms LibAccF2Null.dot_first_and
#print axioms LibAccF2Null.sg_lt
#print axioms LibAccF2Null.beq_ff
