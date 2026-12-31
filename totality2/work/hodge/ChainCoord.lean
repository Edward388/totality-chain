/-
  hodge/ChainCoord.lean — HODGE goal HC-T1d-2c-8c2c-3c (the coordinates of a staircase point as overlaps): for a
  chain with nondecreasing first and second factor keys vs, ws (equal lengths), different consecutive vertices and
  nonnegative weights u, the coordinate of the chain point at the vertex (i, r),
      cptN n = sum over positions j < n with (v_j, w_j) = (i, r) of u_j,
  is the overlap of the two cumulative intervals of the factor blocks:
      cptN (length vs) = ovl (U (cnt_v i)) (U (cnt_v (i + 1))) (U (cnt_w r)) (U (cnt_w (r + 1)))   (coord_ovl)
  with U = cum u and cnt the block counts of hodge/ChainCum (the lower end lo and upper end hi of the two blocks are
  given as hypotheses, as in hodge/OvlIdx). The block meeting is at most one position (hodge/ChainBlk.blk_le): no
  position gives 0 (hodge/OvlIdx.ovl_idx_none), one position lo gives u_lo (ovl_idx_one).
    cptN                    the coordinate as a sum over positions
    term_false, term_true   one position
    cpt_zero, cpt_single    no position, exactly one position
    pos_in                  a position with key i lies in the i-th block
    coord_ovl               the statement
  Lean 4 core plus hodge/OvlIdx, hodge/ChainBlk. Proofs by hand.
-/
import hodge.OvlIdx
import hodge.ChainBlk

namespace ChainCoord
open Open.HodgeF LibRat Open.RQ QBle LibRing OctInj OvlLip CumLip OvlCum ChainCum

local notation "A" => ratR.add

/-- The coordinate at the vertex (i, r): the weights of the first n positions with keys (i, r). -/
def cptN (vs ws : List Nat) (u : List Q) (i r : Nat) : Nat → Q
  | 0 => ratR.zero
  | n + 1 => A (cptN vs ws u i r n)
      (cond (Nat.beq (nthD vs n 0) i && Nat.beq (nthD ws n 0) r) (nthD u n zeroQ) ratR.zero)

theorem term_false (a b i r : Nat) (x : Q) (h : ¬ (a = i ∧ b = r)) :
    cond (Nat.beq a i && Nat.beq b r) x ratR.zero = ratR.zero := by
  cases hb : Nat.beq a i with
  | false => rfl
  | true =>
    cases hc : Nat.beq b r with
    | false => rfl
    | true => exact absurd ⟨Nat.eq_of_beq_eq_true hb, Nat.eq_of_beq_eq_true hc⟩ h

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem term_true (a b i r : Nat) (x : Q) (h : a = i ∧ b = r) :
    cond (Nat.beq a i && Nat.beq b r) x ratR.zero = x := by
  rw [h.1, h.2, beq_self i, beq_self r]
  rfl

/-- **No position with keys (i, r): coordinate 0.** -/
theorem cpt_zero (vs ws : List Nat) (u : List Q) (i r : Nat) : ∀ n : Nat,
    (∀ j, j < n → ¬ (nthD vs j 0 = i ∧ nthD ws j 0 = r)) → cptN vs ws u i r n = ratR.zero
  | 0, _ => rfl
  | n + 1, h => by
    show A (cptN vs ws u i r n) (cond (Nat.beq (nthD vs n 0) i && Nat.beq (nthD ws n 0) r) (nthD u n zeroQ) ratR.zero)
      = ratR.zero
    rw [cpt_zero vs ws u i r n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))),
      term_false _ _ i r _ (h n (Nat.lt_succ_self n))]
    show A ratR.zero ratR.zero = ratR.zero
    lib_ring

/-- **Exactly the position m has keys (i, r): coordinate u_m.** -/
theorem cpt_single (vs ws : List Nat) (u : List Q) (i r m : Nat) : ∀ n : Nat, m < n →
    (nthD vs m 0 = i ∧ nthD ws m 0 = r) → (∀ j, j < n → j ≠ m → ¬ (nthD vs j 0 = i ∧ nthD ws j 0 = r)) →
    cptN vs ws u i r n = nthD u m zeroQ
  | 0, hm, _, _ => absurd hm (Nat.not_lt_zero m)
  | n + 1, hm, hp, h => by
    show A (cptN vs ws u i r n) (cond (Nat.beq (nthD vs n 0) i && Nat.beq (nthD ws n 0) r) (nthD u n zeroQ) ratR.zero)
      = nthD u m zeroQ
    match Nat.decEq m n with
    | isTrue e =>
      rw [cpt_zero vs ws u i r n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))
          (fun ej => Nat.ne_of_lt hj (ej.trans e))),
        term_true (nthD vs n 0) (nthD ws n 0) i r (nthD u n zeroQ) (by rw [← e]; exact hp), e]
      show A ratR.zero (nthD u n zeroQ) = nthD u n zeroQ
      lib_ring
    | isFalse ne =>
      have hmn : m < n := match Nat.lt_or_ge m n with
        | .inl l => l
        | .inr g => absurd (Nat.le_antisymm (Nat.le_of_lt_succ hm) g) ne
      rw [cpt_single vs ws u i r m n hmn hp (fun j hj hjm => h j (Nat.lt_trans hj (Nat.lt_succ_self n)) hjm),
        term_false _ _ i r _ (h n (Nat.lt_succ_self n) (fun e => ne e.symm))]
      show A (nthD u m zeroQ) ratR.zero = nthD u m zeroQ
      lib_ring

/-- **A position with key i lies in the i-th block.** -/
theorem pos_in (ks : List Nat) (i j : Nat) (hm : Mono ks) (hj : j < ks.length) (e : nthD ks j 0 = i) :
    cntLt ks i ≤ j ∧ j < cntLt ks (i + 1) := by
  refine ⟨?_, ?_⟩
  · match Nat.lt_or_ge j (cntLt ks i) with
    | .inl l => exact absurd (lt_of_lt_cnt i ks j l) (by rw [e]; exact Nat.lt_irrefl i)
    | .inr g => exact g
  · match Nat.lt_or_ge j (cntLt ks (i + 1)) with
    | .inl l => exact l
    | .inr g => exact absurd (ge_of_cnt_le (i + 1) ks j hm g hj) (by rw [e]; exact Nat.not_succ_le_self i)

/-- **The coordinate of the chain point at (i, r) is the overlap of the two cumulative block intervals.** -/
theorem coord_ovl (vs ws : List Nat) (u : List Q) (hu : NNW u) (hv : Mono vs) (hw : Mono ws)
    (hlw : ws.length = vs.length)
    (hd : ∀ j, j + 1 < vs.length → ¬ (nthD vs j 0 = nthD vs (j + 1) 0 ∧ nthD ws j 0 = nthD ws (j + 1) 0))
    (i r lo hi : Nat) (l1 : cntLt vs i ≤ lo) (l2 : cntLt ws r ≤ lo) (l3 : lo = cntLt vs i ∨ lo = cntLt ws r)
    (u1 : hi ≤ cntLt vs (i + 1)) (u2 : hi ≤ cntLt ws (r + 1)) (u3 : hi = cntLt vs (i + 1) ∨ hi = cntLt ws (r + 1)) :
    cptN vs ws u i r vs.length
      = ovl (cum u (cntLt vs i)) (cum u (cntLt vs (i + 1))) (cum u (cntLt ws r)) (cum u (cntLt ws (r + 1))) := by
  have inblk : ∀ j, j < vs.length → (nthD vs j 0 = i ∧ nthD ws j 0 = r) → lo ≤ j ∧ j < hi := by
    intro j hj p
    have pv := pos_in vs i j hv hj p.1
    have pw := pos_in ws r j hw (by rw [hlw]; exact hj) p.2
    refine ⟨?_, ?_⟩
    · cases l3 with
      | inl e => rw [e]; exact pv.1
      | inr e => rw [e]; exact pw.1
    · cases u3 with
      | inl e => rw [e]; exact pv.2
      | inr e => rw [e]; exact pw.2
  have hb := ChainBlk.blk_le vs ws i r lo hi hv hw hd l1 l2 u1 u2
  match Nat.lt_or_ge hi (lo + 1) with
  | .inl hlt =>
    have hle : hi ≤ lo := Nat.le_of_lt_succ hlt
    rw [OvlIdx.ovl_idx_none u hu _ _ _ _ lo hi l1 l2 l3 u1 u2 u3 hle]
    exact cpt_zero vs ws u i r vs.length (fun j hj p =>
      have q := inblk j hj p
      Nat.lt_irrefl j (Nat.lt_of_lt_of_le q.2 (Nat.le_trans hle q.1)))
  | .inr hge =>
    have he : hi = lo + 1 := Nat.le_antisymm hb hge
    rw [OvlIdx.ovl_idx_one u hu _ _ _ _ lo hi l1 l2 l3 u1 u2 u3 he]
    have lov : lo < cntLt vs (i + 1) := Nat.lt_of_lt_of_le (by rw [he]; exact Nat.lt_succ_self lo) u1
    have low : lo < cntLt ws (r + 1) := Nat.lt_of_lt_of_le (by rw [he]; exact Nat.lt_succ_self lo) u2
    exact cpt_single vs ws u i r lo vs.length (Nat.lt_of_lt_of_le lov (ChainBlk.cnt_le_len (i + 1) vs))
      ⟨ChainBlk.val_eq i vs lo hv l1 lov, ChainBlk.val_eq r ws lo hw l2 low⟩
      (fun j hj hjm p =>
        have q := inblk j hj p
        hjm (Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le q.2 (Nat.le_of_eq he))) q.1))

end ChainCoord

#print axioms ChainCoord.cptN
#print axioms ChainCoord.term_false
#print axioms ChainCoord.beq_self
#print axioms ChainCoord.term_true
#print axioms ChainCoord.cpt_zero
#print axioms ChainCoord.cpt_single
#print axioms ChainCoord.pos_in
#print axioms ChainCoord.coord_ovl
