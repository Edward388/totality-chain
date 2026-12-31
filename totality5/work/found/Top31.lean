/-
  T193 (topological), part 31. found/Top31 — the column drawing of the
  interchanged list D' is the column drawing of D with the numbers of the
  two boxes exchanged (as a renumbering), when the heights, bars and wire
  x-values are carried along: h' = h ∘ τ, lo' = lo ∘ τ, hi' = hi ∘ τ on
  layers and ξ' = ξ ∘ τ on wires.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top30

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

theorem tau_add (a i j : Nat) : tau (a + i) (a + j) = a + tau i j :=
  match Nat.decEq j i with
  | isTrue e => by rw [e, tau_s, tau_s]; rfl
  | isFalse n1 => match Nat.decEq j (i + 1) with
    | isTrue e => by rw [e, tau_s1]; exact tau_s1 (a + i)
    | isFalse n2 => by
      rw [tau_o n1 n2, tau_o (fun e => n1 (addLC2 _ e)) (fun e => n2 (addLC2 _ (by rw [e]; rfl)))]

section I

variable {A B : Ob} (P : List (Ly S)) (X M Y : Ob) (g1 g2 : S.G) (T : List (Ly S))
  (hD : DTy (P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T) A B)

local notation "DL" => P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T
local notation "DR" => P ++ ly2' X M Y g1 g2 :: ly1' X M Y g1 g2 :: T
local notation "SS" => A.length + P.length

theorem lev_ge {j : Nat} (h : P.length + 2 ≤ j) : lev A DL j = lev A DR j := by
  rw [← subD _ _ h]; exact lev_hi P X M Y g1 g2 T _

include hD

omit hD in
theorem lenN : P.length + 2 ≤ (DL).length := by rw [lenA]; exact Nat.add_le_add_left (Nat.le_add_left 2 T.length) P.length

theorem levN : lev A DL (DL).length = lev A DR (DR).length := by
  rw [lev_end hD, lev_end (hDR P X M Y g1 g2 T hD)]

omit hD in
/-- the boxes of D' sit at the exchanged layers of D, with the same generators -/
theorem lay_rel {j : Nat} {l : Ly S} (hl : lget DR j = some l) : ∃ l0, lget DL (tau P.length j) = some l0 ∧ l0.g = l.g := by
  match Nat.decEq j P.length with
  | isTrue e =>
    subst e; rw [gR2 P X M Y g1 g2 T] at hl; cases hl
    exact ⟨ly2 X M Y g1 g2, by rw [tau_s]; exact gL2 P X M Y g1 g2 T, rfl⟩
  | isFalse n1 => match Nat.decEq j (P.length + 1) with
    | isTrue e =>
      subst e; rw [gR1 P X M Y g1 g2 T] at hl; cases hl
      exact ⟨ly1 X M Y g1 g2, by rw [tau_s1]; exact gL1 P X M Y g1 g2 T, rfl⟩
    | isFalse n2 =>
      rw [tau_o n1 n2]
      match Nat.lt_or_ge j P.length with
      | .inl lt => exact ⟨l, by rw [g_lo P X M Y g1 g2 T j lt]; exact hl, rfl⟩
      | .inr ge =>
        have g2' : P.length + 2 ≤ j := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt
          (Nat.lt_of_le_of_ne ge (fun e => n1 e.symm))) (fun e => n2 e.symm))
        have e := subD _ _ g2'
        exact ⟨l, by rw [← e, g_hi P X M Y g1 g2 T, e]; exact hl, rfl⟩

/-- the wire into an input of a box of D' corresponds to the wire into the same input in D -/
theorem src_rel {j : Nat} {l : Ly S} (hl : lget DR j = some l) {q : Nat} (hq : q < (S.dom l.g).length) :
    ∃ l0, lget DL (tau P.length j) = some l0 ∧
      bw A DL (tau P.length j) (l0.L.length + q) = tw SS (bw A DR j (l.L.length + q)) := by
  have hDr := hDR P X M Y g1 g2 T hD
  have hjN : j < (DR).length := lget_some_lt _ j hl
  have posR : l.L.length + q < (lev A DR j).length := by
    rw [len_in hDr hl]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) (Nat.le_add_right _ _)
  match Nat.decEq j P.length with
  | isTrue e =>
    subst e; rw [gR2 P X M Y g1 g2 T] at hl; cases hl
    refine ⟨_, by rw [tau_s]; exact gL2 P X M Y g1 g2 T, ?_⟩
    rw [tau_s]
    have a := bw_R A _ (gL1 P X M Y g1 g2 T) (M.length + q)
    have e1 : (ly2 X M Y g1 g2).L.length + q = (ly1 X M Y g1 g2).L.length + (S.cod (ly1 X M Y g1 g2).g).length + (M.length + q) := by
      show (X ++ S.cod g1 ++ M).length + q = X.length + (S.cod g1).length + (M.length + q); rw [len3]; exact Nat.add_assoc _ _ _
    have e2 : (ly1 X M Y g1 g2).L.length + (S.dom (ly1 X M Y g1 g2).g).length + (M.length + q) = (ly2' X M Y g1 g2).L.length + q := by
      show X.length + (S.dom g1).length + (M.length + q) = (X ++ S.dom g1 ++ M).length + q; rw [len3]; exact (Nat.add_assoc _ _ _).symm
    rw [e1, a, e2, bw_lo P X M Y g1 g2 T _ (Nat.le_refl _)]
    unfold tw
    rw [tau_lt (bw_op hDr _ (Nat.le_of_lt hjN) _ posR).2]
  | isFalse n1 => match Nat.decEq j (P.length + 1) with
    | isTrue e =>
      subst e; rw [gR1 P X M Y g1 g2 T] at hl; cases hl
      refine ⟨_, by rw [tau_s1]; exact gL1 P X M Y g1 g2 T, ?_⟩
      rw [tau_s1]
      have b := bw_L A _ (gR2 P X M Y g1 g2 T) (show X.length + q < (ly2' X M Y g1 g2).L.length by
        show X.length + q < (X ++ S.dom g1 ++ M).length
        rw [len3]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) (Nat.le_add_right _ _))
      show bw A DL P.length (X.length + q) = tw SS (bw A DR (P.length + 1) (X.length + q))
      rw [b, ← bw_lo P X M Y g1 g2 T _ (Nat.le_refl _)]
      unfold tw
      rw [tau_lt (bw_op hD _ (Nat.le_trans (Nat.le_add_right _ _) (lenN P X M Y g1 g2 T)) (X.length + q) (by
        rw [len_in hD (gL1 P X M Y g1 g2 T)]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) (Nat.le_add_right _ _))).2]
    | isFalse n2 =>
      rw [tau_o n1 n2]
      match Nat.lt_or_ge j P.length with
      | .inl lt =>
        refine ⟨l, by rw [g_lo P X M Y g1 g2 T j lt]; exact hl, ?_⟩
        rw [bw_lo P X M Y g1 g2 T j (Nat.le_of_lt lt)]
        unfold tw
        rw [tau_lt (Nat.lt_of_lt_of_le (bw_op hDr _ (Nat.le_of_lt hjN) _ posR).2 (Nat.add_le_add_left (Nat.le_of_lt lt) _))]
      | .inr ge =>
        have g2' : P.length + 2 ≤ j := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt
          (Nat.lt_of_le_of_ne ge (fun e => n1 e.symm))) (fun e => n2 e.symm))
        have e := subD _ _ g2'
        refine ⟨l, by rw [← e, g_hi P X M Y g1 g2 T, e]; exact hl, ?_⟩
        rw [← e]
        exact bw_hi P X M Y g1 g2 T hD _ (by rw [e]; exact Nat.le_of_lt (by rw [lenLR P X M Y g1 g2 T]; exact hjN))
          _ (by rw [e, lev_ge P X M Y g1 g2 T g2']; exact posR)

/-- the ends of corresponding wires correspond -/
theorem tgt_rel {e : Nat × Nat} (he : OP A DR e) : tgtW A DL (tw SS e) = tw SS (tgtW A DR e) := by
  have hDr := hDR P X M Y g1 g2 T hD
  have hN := lenN P X M Y g1 g2 T
  have hNR : P.length + 2 ≤ (DR).length := by rw [← lenLR P X M Y g1 g2 T]; exact hN
  -- a wire of D' present at a level ≥ i + 2
  have hi_case : ∀ b p, P.length + 2 ≤ b → b ≤ (DR).length → p < (lev A DR b).length → bw A DR b p = e →
      tgtW A DL (tw SS e) = tw SS (tgtW A DR e) := fun b p hb hbN hp eb => by
    have eb' := subD _ _ hb
    have hpL : p < (lev A DL b).length := by rw [lev_ge P X M Y g1 g2 T hb]; exact hp
    have hbL : b ≤ (DL).length := by rw [lenLR P X M Y g1 g2 T]; exact hbN
    have b1 : bw A DL b p = tw SS e := by
      rw [← eb, ← eb']; rw [← eb'] at hbL hpL
      exact bw_hi P X M Y g1 g2 T hD _ hbL p hpL
    rw [← b1, tgtW_bw hD b hbL p hpL, ← eb, tgtW_bw hDr b hbN p hp, ← eb']
    rw [← eb'] at hbL hpL
    rw [fw_hi P X M Y g1 g2 T, fw_fix P X M Y g1 g2 T hD _ hbL p hpL]
  -- a wire of D' present at a level ≤ i
  have lo_case : ∀ b p, b ≤ P.length → p < (lev A DR b).length → bw A DR b p = e →
      tgtW A DL (tw SS e) = tw SS (tgtW A DR e) := fun b p hb hp eb => by
    have hbN : b ≤ (DR).length := Nat.le_trans hb (Nat.le_trans (Nat.le_add_right _ 2) hNR)
    have hpL : p < (lev A DL b).length := by rw [lev_lo P X M Y g1 g2 T b hb]; exact hp
    have fix : tw SS e = e := by
      unfold tw; rw [tau_lt (Nat.lt_of_lt_of_le (by rw [← eb]; exact (bw_op hDr b hbN p hp).2) (Nat.add_le_add_left hb _))]
    have b1 : bw A DL b p = e := by rw [bw_lo P X M Y g1 g2 T b hb, eb]
    rw [fix, ← b1, tgtW_bw hD b (Nat.le_trans hbN (by rw [lenLR P X M Y g1 g2 T]; exact Nat.le_refl _)) p hpL, b1, ← eb,
      tgtW_bw hDr b hbN p hp]
    exact fw_lo P X M Y g1 g2 T hD (P.length - b) b (subD _ _ hb) p hpL
  match birth he with
  | .inl ⟨_, _, e1, hp⟩ => exact lo_case 0 e.1 (Nat.zero_le _) hp e1
  | .inr ⟨j, l, hl, _, _, e1, hp⟩ =>
    match Nat.lt_or_ge j P.length with
    | .inl lt => exact lo_case (j + 1) _ (Nat.succ_le_of_lt lt) hp e1
    | .inr ge =>
      match Nat.decEq j P.length with
      | isFalse ne =>
        exact hi_case (j + 1) _ (Nat.succ_le_succ (Nat.lt_of_le_of_ne ge (fun e' => ne e'.symm)))
          (Nat.succ_le_of_lt (lget_some_lt _ j hl)) hp e1
      | isTrue eq =>
        subst eq
        rw [gR2 P X M Y g1 g2 T] at hl
        cases hl
        -- the outputs of the second box of D' are present at level i + 2
        have hq : e.2 < (S.cod g2).length := ‹_›
        have pos : (ly1' X M Y g1 g2).L.length + (S.cod (ly1' X M Y g1 g2).g).length + (M.length + e.2) <
            (lev A DR (P.length + 2)).length := by
          show _ < (lev A DR (P.length + 1 + 1)).length
          rw [len_out (gR1 P X M Y g1 g2 T)]
          show X.length + (S.cod g1).length + (M.length + e.2) < X.length + (S.cod g1).length + (M ++ S.cod g2 ++ Y).length
          rw [len3]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) (Nat.le_add_right _ _)) _
        refine hi_case (P.length + 2) _ (Nat.le_refl _) hNR pos ?_
        show bw A DR (P.length + 1 + 1) _ = e
        rw [bw_R A _ (gR1 P X M Y g1 g2 T)]
        have e3 : (ly1' X M Y g1 g2).L.length + (S.dom (ly1' X M Y g1 g2).g).length + (M.length + e.2) = (ly2' X M Y g1 g2).L.length + e.2 := by
          show X.length + (S.dom g1).length + (M.length + e.2) = (X ++ S.dom g1 ++ M).length + e.2
          rw [len3]; exact (Nat.add_assoc _ _ _).symm
        rw [e3, bw_O A _ (gR2 P X M Y g1 g2 T) hq]
        rw [← e1, bw_O A _ (gR2 P X M Y g1 g2 T) hq]

/-- the column drawing of D' is a renumbering of the column drawing of D -/
theorem rn_istep (s0 s1 : F.K) (h : Nat → F.K) (ξ : Nat × Nat → F.K) (lo hi : Nat → F.K) :
    IsRn (tau SS) (tau SS)
      (col A DR s0 s1 (fun j => h (tau P.length j)) (fun e => ξ (tw SS e)) (fun j => lo (tau P.length j)) (fun j => hi (tau P.length j)))
      (col A DL s0 s1 h ξ lo hi) := by
  have hDr := hDR P X M Y g1 g2 T hD
  have hN := lenN P X M Y g1 g2 T
  have eN := lenLR P X M Y g1 g2 T
  have eL := levN P X M Y g1 g2 T hD
  have hNR : P.length + 2 ≤ (DR).length := by rw [← eN]; exact hN
  have nnE : A.length + (DL).length + (lev A DL (DL).length).length = A.length + (DR).length + (lev A DR (DR).length).length := by
    rw [eL, eN]
  have ssR : SS + 1 < A.length + (DR).length := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hNR _)
  have sink_fix : ∀ s, tau SS (A.length + (DR).length + s) = A.length + (DR).length + s := fun s =>
    tau_gt (Nat.lt_of_lt_of_le ssR (Nat.le_add_right _ _))
  have bwN : ∀ s, s < (lev A DR (DR).length).length → bw A DL (DL).length s = tw SS (bw A DR (DR).length s) := fun s hs => by
    have e' := subD _ _ hN
    have hs' : s < (lev A DL (P.length + 2 + ((DL).length - (P.length + 2)))).length := by rw [e', eL]; exact hs
    have hb := bw_hi P X M Y g1 g2 T hD ((DL).length - (P.length + 2)) (by rw [e']; exact Nat.le_refl _) s hs'
    rw [e'] at hb
    rw [← eN]; exact hb
  have nnR : ∀ n, n < A.length + (DR).length + (lev A DR (DR).length).length →
      tau SS n < A.length + (DR).length + (lev A DR (DR).length).length := fun n hn =>
    match Nat.decEq n SS with
    | isTrue e => by subst e; rw [tau_s]; exact Nat.lt_of_lt_of_le ssR (Nat.le_add_right _ _)
    | isFalse n1 => match Nat.decEq n (SS + 1) with
      | isTrue e => by subst e; rw [tau_s1]; exact Nat.lt_trans (Nat.lt_succ_self _) hn
      | isFalse n2 => by rw [tau_o n1 n2]; exact hn
  have srcfix : ∀ n, n < A.length → tau SS n = n := fun n h1 => tau_lt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
  have snkL : ∀ s, A.length + (DR).length + s = A.length + (DL).length + s := fun s => by rw [eN]
  refine ⟨nnE, fun n hn => ⟨nnR n hn, tau_tau _ _⟩, fun n hn => ⟨nnR n hn, tau_tau _ _⟩, fun n hn => ?_, fun n hn => ?_,
    fun n hn => ?_, fun n hn => ?_, fun n p hn hp => ?_, fun n q hn hq => ?_, fun e he => ?_, fun m q hm hq => ?_⟩
  · -- kind
    show ckind A DL (tau SS n) = ckind A DR n
    match ncases A DR n with
    | .inl h1 => rw [srcfix n h1, ckind_src A DL h1, ckind_src A DR h1]
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1
      match lay_rel P X M Y g1 g2 T hl with
      | ⟨l0, hl0, eg⟩ => rw [tau_add, ckind_box A DL hl0, ckind_box A DR hl, eg]
    | .inr (.inr ⟨s, e1⟩) =>
      subst e1
      rw [sink_fix, snkL s, ckind_snk, ← snkL s, ckind_snk, eL]
  · -- px
    match ncases A DR n with
    | .inl h1 =>
      rw [srcfix n h1, px_src A DL s0 s1 h ξ lo hi h1, px_src A DR s0 s1 _ _ _ _ h1]
      show ξ (n, 0) = ξ (tau SS n, 0); rw [srcfix n h1]
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1
      match lay_rel P X M Y g1 g2 T hl with
      | ⟨l0, hl0, _⟩ => rw [tau_add, px_box A DL s0 s1 h ξ lo hi hl0, px_box A DR s0 s1 _ _ _ _ hl]
    | .inr (.inr ⟨s, e1⟩) =>
      subst e1
      have hs : s < (lev A DR (DR).length).length := Nat.lt_of_add_lt_add_left hn
      rw [sink_fix, snkL s, px_snk A DL s0 s1 h ξ lo hi, ← snkL s, px_snk A DR s0 s1 _ _ _ _, bwN s hs]
  · -- py
    match ncases A DR n with
    | .inl h1 => rw [srcfix n h1, py_src A DL s0 s1 h ξ lo hi h1, py_src A DR s0 s1 _ _ _ _ h1]
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1
      match lay_rel P X M Y g1 g2 T hl with
      | ⟨l0, hl0, _⟩ => rw [tau_add, py_box A DL s0 s1 h ξ lo hi hl0, py_box A DR s0 s1 _ _ _ _ hl]
    | .inr (.inr ⟨s, e1⟩) =>
      subst e1
      rw [sink_fix, snkL s, py_snk A DL s0 s1 h ξ lo hi, ← snkL s, py_snk A DR s0 s1 _ _ _ _]
  · -- wd
    match ncases A DR n with
    | .inl h1 => rw [srcfix n h1, wd_src A DL s0 s1 h ξ lo hi h1, wd_src A DR s0 s1 _ _ _ _ h1]
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1
      match lay_rel P X M Y g1 g2 T hl with
      | ⟨l0, hl0, _⟩ => rw [tau_add, wd_box A DL s0 s1 h ξ lo hi hl0, wd_box A DR s0 s1 _ _ _ _ hl]
    | .inr (.inr ⟨s, e1⟩) =>
      subst e1
      rw [sink_fix, snkL s, wd_snk A DL s0 s1 h ξ lo hi, ← snkL s, wd_snk A DR s0 s1 _ _ _ _]
  · -- ox
    match ncases A DR n with
    | .inl h1 => rw [srcfix n h1, ox_src A DL s0 s1 h ξ lo hi p h1, ox_src A DR s0 s1 _ _ _ _ p h1]
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1
      match lay_rel P X M Y g1 g2 T hl with
      | ⟨l0, hl0, _⟩ =>
        rw [tau_add, ox_box A DL s0 s1 h ξ lo hi p hl0, ox_box A DR s0 s1 _ _ _ _ p hl]
        show sub F.R (ξ (A.length + tau P.length j, p)) _ = sub F.R (ξ (tau SS (A.length + j), p)) _
        rw [tau_add]
    | .inr (.inr ⟨s, e1⟩) =>
      subst e1
      rw [sink_fix, snkL s, ox_snk A DL s0 s1 h s p, ← snkL s, ox_snk A DR s0 s1 (fun j => h (tau P.length j)) s p]
  · -- ix
    match ncases A DR n with
    | .inl h1 =>
      have : nIn (ckind A DR n) = 0 := by rw [ckind_src A DR h1]; rfl
      exact absurd hq (by show ¬ q < nIn (ckind A DR n); rw [this]; exact Nat.not_lt_zero _)
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1
      have hq' : q < (S.dom l.g).length := by
        have : q < nIn (ckind A DR (A.length + j)) := hq
        rw [ckind_box A DR hl] at this; exact this
      match src_rel P X M Y g1 g2 T hD hl hq' with
      | ⟨l0, hl0, eb⟩ =>
        rw [tau_add, ix_box A DL s0 s1 h ξ lo hi q hl0, ix_box A DR s0 s1 _ _ _ _ q hl]
        show sub F.R (ξ (bw A DL (tau P.length j) (l0.L.length + q))) _ = sub F.R (ξ (tw SS (bw A DR j (l.L.length + q)))) _
        rw [eb]
    | .inr (.inr ⟨s, e1⟩) =>
      subst e1
      rw [sink_fix, snkL s, ix_snk A DL s0 s1 h ξ lo hi, ← snkL s, ix_snk A DR s0 s1 _ _ _ _]
  · -- tgt
    exact tgt_rel P X M Y g1 g2 T hD ((seg_col A DR s0 s1 _ _ _ _ e).1 he)
  · -- src
    match ncases A DR m with
    | .inl h1 =>
      have : nIn (ckind A DR m) = 0 := by rw [ckind_src A DR h1]; rfl
      exact absurd hq (by show ¬ q < nIn (ckind A DR m); rw [this]; exact Nat.not_lt_zero _)
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1
      have hq' : q < (S.dom l.g).length := by
        have : q < nIn (ckind A DR (A.length + j)) := hq
        rw [ckind_box A DR hl] at this; exact this
      match src_rel P X M Y g1 g2 T hD hl hq' with
      | ⟨l0, hl0, eb⟩ =>
        rw [tau_add, src_box A DL s0 s1 h ξ lo hi q hl0, src_box A DR s0 s1 _ _ _ _ q hl, eb]; rfl
    | .inr (.inr ⟨s, e1⟩) =>
      subst e1
      have hs : s < (lev A DR (DR).length).length := Nat.lt_of_add_lt_add_left hm
      rw [sink_fix, snkL s, src_snk A DL s0 s1 h ξ lo hi, ← snkL s, src_snk A DR s0 s1 _ _ _ _, bwN s hs]; rfl

end I

end TP

end Found

#print axioms Found.TP.tau_add
#print axioms Found.TP.lay_rel
#print axioms Found.TP.src_rel
#print axioms Found.TP.tgt_rel
#print axioms Found.TP.rn_istep
#print axioms Found.TP.lev_ge
#print axioms Found.TP.lenN
#print axioms Found.TP.levN
