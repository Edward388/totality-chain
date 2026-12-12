/-
  T193 (topological), part 23. found/Top23 — the reading of a valid column
  drawing of D is D: the boxes in the order of their heights, and at the box
  of layer ⟨L, g, R⟩ the wires on its left are the first |L| wires of its
  level (labels L) and those on its right the last |R| (labels R).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top22

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

theorem incr_rng (k : Nat → F.K) : (a n : Nat) → (∀ i i', a ≤ i → i < i' → i' < a + n → F.lt (k i) (k i')) →
    Incr F k (rng a n)
  | _, 0, _ => trivial
  | _, 1, _ => trivial
  | a, n + 2, h => ⟨h a (a + 1) (Nat.le_refl _) (Nat.lt_succ_self _) (Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.zero_lt_succ _)) _),
      incr_rng k (a + 1) (n + 1) (fun i i' hi hii hi' => h i i' (Nat.le_of_succ_le hi) hii (by
        rw [Nat.succ_add] at hi'; exact hi'))⟩

theorem fa2_rng {R : Nat → Ly S → Prop} : (D : List (Ly S)) → (a : Nat) →
    (∀ j l, lget D j = some l → R (a + j) l) → Fa2 R (rng a D.length) D
  | [], _, _ => .nil
  | l :: D, a, h => .cons (h 0 l rfl) (fa2_rng D (a + 1) (fun j l' hl => by
      have := h (j + 1) l' hl
      rw [← Nat.add_assoc, Nat.add_right_comm] at this; exact this))

section Rd

variable {A B : Ob} {D : List (Ly S)} (hD : DTy D A B) {s0 s1 : F.K} {h : Nat → F.K} (hh : HH D.length s0 s1 h)
  {ξ : Nat × Nat → F.K} {lo hi : Nat → F.K} (hg : Good A D ξ lo hi)
include hD hh hg

omit hg in
/-- the wires at a box height are the wires of its level outside its inputs -/
theorem at_box {j : Nat} {l : Ly S} (hl : lget D j = some l) (x : Nat × Nat) :
    (Seg (col A D s0 s1 h ξ lo hi) x ∧ Open (col A D s0 s1 h ξ lo hi) x (h j)) ↔
    ((∃ p, p < l.L.length ∧ bw A D j p = x) ∨ (∃ r, r < l.R.length ∧ bw A D j (l.L.length + (S.dom l.g).length + r) = x)) := by
  have hjN := lget_some_lt D j hl
  constructor
  · intro ⟨hs, ho⟩
    have op := (seg_col A D s0 s1 h ξ lo hi x).1 hs
    match life hD s0 s1 h ξ lo hi op with
    | ⟨b, t, L⟩ =>
      have o1 := ho.1; have o2 := ho.2
      rw [L.pyl] at o1; rw [L.pyh] at o2
      have bj := lo_box hh (Nat.le_trans L.bt L.tN) o1
      have jt := box_hi hh L.tN hjN o2
      match L.pres j bj (Nat.le_of_lt jt) with
      | ⟨p, hp, ep, ef⟩ =>
        rw [len_in hD hl] at hp
        match split3 p l.L.length (S.dom l.g).length with
        | .inl h2 => exact .inl ⟨p, h2, ep⟩
        | .inr (.inl ⟨q, hq, e2⟩) =>
          rw [e2, fw_D A D hl hq] at ef
          exact absurd ef.symm (L.endk j q jt)
        | .inr (.inr ⟨r, e2⟩) =>
          rw [e2] at hp ep
          exact .inr ⟨r, lt_R hp, ep⟩
  · intro hx
    have pos : ∃ p, p < (lev A D j).length ∧ bw A D j p = x ∧ (p < l.L.length ∨ ∃ r, p = l.L.length + (S.dom l.g).length + r) :=
      match hx with
      | .inl ⟨p, hp, e⟩ => ⟨p, by rw [len_in hD hl]; exact lt3 hp, e, .inl hp⟩
      | .inr ⟨r, hr, e⟩ => ⟨_, by rw [len_in hD hl]; exact Nat.add_lt_add_left hr _, e, .inr ⟨r, rfl⟩⟩
    match pos with
    | ⟨p, hp, ep, hpos⟩ =>
      subst ep
      have op := (bw_op hD j (Nat.le_of_lt hjN) p hp)
      refine ⟨(seg_col A D s0 s1 h ξ lo hi _).2 op.1, ?_, ?_⟩
      · -- the start is below h j
        match ncases A D (bw A D j p).1 with
        | .inl h1 => rw [py_src A D s0 s1 h ξ lo hi h1]; exact hh.lo j hjN
        | .inr (.inl ⟨i, l', hl', e1⟩) =>
          rw [e1, py_box A D s0 s1 h ξ lo hi hl']
          have := op.2; rw [e1] at this
          exact hh.mono i j (Nat.lt_of_add_lt_add_left this) hjN
        | .inr (.inr ⟨s, e1⟩) =>
          have := op.2; rw [e1, Nat.add_assoc] at this
          exact absurd (Nat.lt_of_add_lt_add_left this) (Nat.not_lt_of_le (Nat.le_trans (Nat.le_of_lt hjN) (Nat.le_add_right _ _)))
      · -- the end is above h j
        show F.lt (h j) ((col A D s0 s1 h ξ lo hi).py (tgtW A D (bw A D j p)).1)
        rw [tgtW_bw hD j (Nat.le_of_lt hjN) p hp]
        have hnext : ∃ p', p' < (lev A D (j + 1)).length ∧ fw A D j p = fw A D (j + 1) p' :=
          match hpos with
          | .inl h2 => ⟨p, by rw [len_out hl]; exact lt3 h2, fw_L A D hl h2⟩
          | .inr ⟨r, e2⟩ => ⟨l.L.length + (S.cod l.g).length + r, by
              rw [len_out hl]; rw [e2, len_in hD hl] at hp; exact Nat.add_lt_add_left (lt_R hp) _, by rw [e2, fw_R A D hl r]⟩
        match hnext with
        | ⟨p', hp', ef⟩ =>
          rw [ef]
          match fw_res' hD (Nat.succ_le_of_lt hjN) hp' with
          | .inl ⟨j', l', q, hl', hjj, _, ef', _⟩ =>
            rw [ef', py_box A D s0 s1 h ξ lo hi hl']
            exact hh.mono j j' (Nat.lt_of_succ_le hjj) (lget_some_lt D j' hl')
          | .inr ⟨s, _, ef', _⟩ =>
            rw [ef', py_snk]; exact hh.hi j hjN

theorem layer_col {j : Nat} {l : Ly S} (hl : lget D j = some l) :
    LayerOf (col A D s0 s1 h ξ lo hi) (A.length + j) l := by
  have hjN := lget_some_lt D j hl
  have hjj := Nat.le_of_lt hjN
  have hlen := len_in hD hl
  have posL : ∀ p, p < l.L.length → p < (lev A D j).length := fun p hp => by rw [hlen]; exact lt3 hp
  have posR : ∀ r, r < l.R.length → l.L.length + (S.dom l.g).length + r < (lev A D j).length := fun r hr => by
    rw [hlen]; exact Nat.add_lt_add_left hr _
  have Xb : ∀ p, p < (lev A D j).length → X (col A D s0 s1 h ξ lo hi) (bw A D j p) ((col A D s0 s1 h ξ lo hi).py (A.length + j)) =
      ξ (bw A D j p) := fun p hp => X_col A D s0 s1 h ξ lo hi hD hjj hp _
  have pyj : (col A D s0 s1 h ξ lo hi).py (A.length + j) = h j := py_box A D s0 s1 h ξ lo hi hl
  refine ⟨l.g, (rng 0 l.L.length).map (bw A D j), (rng 0 l.R.length).map (fun r => bw A D j (l.L.length + (S.dom l.g).length + r)),
    ckind_box A D hl, ⟨?_, fun x => ?_⟩, ?_, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · exact nd_map_rng _ 0 _ (fun q q' _ h1 _ h2 e => bw_inj hD j hjj q q' (posL q (by rw [Nat.zero_add] at h1; exact h1))
      (posL q' (by rw [Nat.zero_add] at h2; exact h2)) e)
  · constructor
    · intro m
      match (mem_mapG _ _).1 m with
      | ⟨p, hp, e⟩ =>
        have hp' : p < l.L.length := by have := ((mem_rng 0 _ p).1 hp).2; rw [Nat.zero_add] at this; exact this
        have so := (at_box hD hh (ξ := ξ) (lo := lo) (hi := hi) hl x).2 (.inl ⟨p, hp', e⟩)
        refine ⟨so.1, by rw [pyj]; exact so.2, ?_⟩
        rw [pyj, ← e, X_col A D s0 s1 h ξ lo hi hD hjj (posL p hp'), px_box A D s0 s1 h ξ lo hi hl]
        exact hg.L j l p hl hp'
    · intro ⟨hs, ho, hx⟩
      rw [pyj] at ho hx
      match (at_box hD hh (ξ := ξ) (lo := lo) (hi := hi) hl x).1 ⟨hs, ho⟩ with
      | .inl ⟨p, hp, e⟩ => exact (mem_mapG _ _).2 ⟨p, (mem_rng 0 _ p).2 ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hp⟩, e⟩
      | .inr ⟨r, hr, e⟩ =>
        rw [← e, X_col A D s0 s1 h ξ lo hi hD hjj (posR r hr), px_box A D s0 s1 h ξ lo hi hl] at hx
        exact absurd (lt_of_le_of_lt F (hg.lh j l hl) (hg.R j l r hl hr)) (lt_asymm F hx)
  · apply incr_map
    refine incr_eqk _ (fun p m => (Xb p (posL p (by have := ((mem_rng 0 _ p).1 m).2; rw [Nat.zero_add] at this; exact this))).symm) ?_
    exact incr_rng _ 0 _ (fun i i' _ hii hi' => hg.inc j i i' hjj hii (posL i' (by rw [Nat.zero_add] at hi'; exact hi')))
  · exact nd_map_rng _ 0 _ (fun q q' _ h1 _ h2 e => addLC2 _ (bw_inj hD j hjj _ _ (posR q (by rw [Nat.zero_add] at h1; exact h1))
      (posR q' (by rw [Nat.zero_add] at h2; exact h2)) e))
  · constructor
    · intro m
      match (mem_mapG _ _).1 m with
      | ⟨r, hr, e⟩ =>
        have hr' : r < l.R.length := by have := ((mem_rng 0 _ r).1 hr).2; rw [Nat.zero_add] at this; exact this
        have so := (at_box hD hh (ξ := ξ) (lo := lo) (hi := hi) hl x).2 (.inr ⟨r, hr', e⟩)
        refine ⟨so.1, by rw [pyj]; exact so.2, ?_⟩
        rw [pyj, ← e, X_col A D s0 s1 h ξ lo hi hD hjj (posR r hr'), xr_box hl]
        exact hg.R j l r hl hr'
    · intro ⟨hs, ho, hx⟩
      rw [pyj] at ho hx
      match (at_box hD hh (ξ := ξ) (lo := lo) (hi := hi) hl x).1 ⟨hs, ho⟩ with
      | .inl ⟨p, hp, e⟩ =>
        rw [← e, X_col A D s0 s1 h ξ lo hi hD hjj (posL p hp), xr_box hl] at hx
        exact absurd (lt_of_lt_of_le F (hg.L j l p hl hp) (hg.lh j l hl)) (lt_asymm F hx)
      | .inr ⟨r, hr, e⟩ => exact (mem_mapG _ _).2 ⟨r, (mem_rng 0 _ r).2 ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hr⟩, e⟩
  · apply incr_map
    refine incr_eqk _ (fun r m => (Xb _ (posR r (by have := ((mem_rng 0 _ r).1 m).2; rw [Nat.zero_add] at this; exact this))).symm) ?_
    exact incr_rng _ 0 _ (fun i i' _ hii hi' => hg.inc j _ _ hjj (Nat.add_lt_add_left hii _) (posR i' (by rw [Nat.zero_add] at hi'; exact hi')))
  · have labL : labs (col A D s0 s1 h ξ lo hi) ((rng 0 l.L.length).map (bw A D j)) = l.L := by
      unfold labs
      rw [map_map']
      rw [map_congr' _ (fun p m => show lab (col A D s0 s1 h ξ lo hi) (bw A D j p) = getD l.L p by
        have hp : p < l.L.length := by have := ((mem_rng 0 _ p).1 m).2; rw [Nat.zero_add] at this; exact this
        show outLab (ckind A D (bw A D j p).1) (bw A D j p).2 = _
        rw [bw_lab hD j hjj p (posL p hp), lev_in hD j hl,
          getD_l (l.L ++ S.dom l.g) l.R p (by rw [lenA]; exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)),
          getD_l l.L (S.dom l.g) p hp])]
      exact getD_rng l.L
    have labR : labs (col A D s0 s1 h ξ lo hi) ((rng 0 l.R.length).map (fun r => bw A D j (l.L.length + (S.dom l.g).length + r))) = l.R := by
      unfold labs
      rw [map_map']
      rw [map_congr' _ (fun r m => show lab (col A D s0 s1 h ξ lo hi) (bw A D j (l.L.length + (S.dom l.g).length + r)) = getD l.R r by
        have hr : r < l.R.length := by have := ((mem_rng 0 _ r).1 m).2; rw [Nat.zero_add] at this; exact this
        show outLab (ckind A D (bw A D j _).1) (bw A D j _).2 = _
        rw [bw_lab hD j hjj _ (posR r hr), lev_in hD j hl,
          show l.L.length + (S.dom l.g).length = (l.L ++ S.dom l.g).length from (lenA _ _).symm, getD_r])]
      exact getD_rng l.R
    rw [labL, labR]

/-- a valid column drawing of D reads D -/
theorem reads_col : Reads (col A D s0 s1 h ξ lo hi) D := by
  refine ⟨rng A.length D.length, ⟨nd_rng _ _, fun j => ?_⟩, ?_, fa2_rng D A.length (fun j l hl => layer_col hD hh hg hl)⟩
  · constructor
    · intro m
      have hr := (mem_rng _ _ j).1 m
      have e := (subD _ _ hr.1).symm
      have hjN : j - A.length < D.length := Nat.lt_of_add_lt_add_left (by rw [← e]; exact hr.2)
      match lget_lt D _ hjN with
      | ⟨l, hl⟩ =>
        refine ⟨Nat.lt_of_lt_of_le hr.2 (Nat.le_add_right _ _), ?_⟩
        show IsBox (ckind A D j)
        rw [e, ckind_box A D hl]; trivial
    · intro ⟨hj, hb⟩
      match ncases A D j with
      | .inl h1 => have hb' : IsBox (ckind A D j) := hb; rw [ckind_src A D h1] at hb'; exact hb'.elim
      | .inr (.inr ⟨s, e1⟩) => have hb' : IsBox (ckind A D j) := hb; rw [e1, ckind_snk] at hb'; exact hb'.elim
      | .inr (.inl ⟨i, l, hl, e1⟩) =>
        rw [e1]
        exact (mem_rng _ _ _).2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (lget_some_lt D i hl) _⟩
  · apply incr_rng
    intro i i' hai hii hi'
    have e := (subD _ _ hai).symm
    have e' := (subD _ _ (Nat.le_trans hai (Nat.le_of_lt hii))).symm
    have hN' : i' - A.length < D.length := Nat.lt_of_add_lt_add_left (by rw [← e']; exact hi')
    match lget_lt D _ hN', lget_lt D (i - A.length) (Nat.lt_trans (Nat.lt_of_add_lt_add_left (by rw [← e, ← e']; exact hii)) hN') with
    | ⟨l', hl'⟩, ⟨l, hl⟩ =>
      rw [e, e', py_box A D s0 s1 h ξ lo hi hl, py_box A D s0 s1 h ξ lo hi hl']
      exact hh.mono _ _ (Nat.lt_of_add_lt_add_left (by rw [← e, ← e']; exact hii)) hN'

end Rd

end TP

end Found

#print axioms Found.TP.incr_rng
#print axioms Found.TP.fa2_rng
#print axioms Found.TP.at_box
#print axioms Found.TP.layer_col
#print axioms Found.TP.reads_col
