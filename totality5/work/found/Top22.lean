/-
  T193 (topological), part 22. found/Top22 — when the column drawing is
  valid: heights as in HH, and x-data "good" for D:
  * at every level the wires are strictly increasing in x;
  * the bar of the box of layer j lies strictly between the wires on its
    left and those on its right, and contains its ports.
  Then the column drawing is valid and generic.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top21

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-- good x-data for the column drawing of D from A -/
structure Good (A : Ob) (D : List (Ly S)) (ξ : Nat × Nat → F.K) (lo hi : Nat → F.K) : Prop where
  inc : ∀ k p p', k ≤ D.length → p < p' → p' < (lev A D k).length → F.lt (ξ (bw A D k p)) (ξ (bw A D k p'))
  L : ∀ j l p, lget D j = some l → p < l.L.length → F.lt (ξ (bw A D j p)) (lo j)
  R : ∀ j l r, lget D j = some l → r < l.R.length →
    F.lt (hi j) (ξ (bw A D j (l.L.length + (S.dom l.g).length + r)))
  inB : ∀ j l q, lget D j = some l → q < (S.dom l.g).length →
    le F (lo j) (ξ (bw A D j (l.L.length + q))) ∧ le F (ξ (bw A D j (l.L.length + q))) (hi j)
  outB : ∀ j l q, lget D j = some l → q < (S.cod l.g).length →
    le F (lo j) (ξ (A.length + j, q)) ∧ le F (ξ (A.length + j, q)) (hi j)
  lh : ∀ j l, lget D j = some l → le F (lo j) (hi j)

theorem le_sub0 {a b : F.K} (h : le F a b) : le F F.R.zero (sub F.R b a) :=
  h.elim (fun l => .inl (sub_pos F l)) (fun e => .inr (by rw [e]; lib_ring))

theorem le_subs {a b c : F.K} (h : le F b c) : le F (sub F.R b a) (sub F.R c a) :=
  h.elim (fun l => .inl (by
      have := F.add_lt _ _ (F.R.neg a) l
      rw [show F.R.add b (F.R.neg a) = sub F.R b a by lib_ring, show F.R.add c (F.R.neg a) = sub F.R c a by lib_ring] at this
      exact this))
    (fun e => .inr (by rw [e]))

theorem ne_of_inc {x y : F.K} (h : F.lt x y ∨ F.lt y x) : x ≠ y :=
  h.elim (lt_ne F) (fun l e => lt_ne F l e.symm)

section V

variable {A B : Ob} {D : List (Ly S)} (hD : DTy D A B) {s0 s1 : F.K} {h : Nat → F.K} (hh : HH D.length s0 s1 h)
  {ξ : Nat × Nat → F.K} {lo hi : Nat → F.K} (hg : Good A D ξ lo hi)

include hD

theorem X_op {e : Nat × Nat} (he : OP A D e) (y : F.K) : X (col A D s0 s1 h ξ lo hi) e y = ξ e :=
  match op_bw he with
  | ⟨_, _, hb, hp, eb⟩ => by rw [← eb]; exact X_col A D s0 s1 h ξ lo hi hD hb hp y

omit hD in
include hg in
theorem inc_ne {k p p' : Nat} (hk : k ≤ D.length) (hp : p < (lev A D k).length) (hp' : p' < (lev A D k).length)
    (hne : p ≠ p') : ξ (bw A D k p) ≠ ξ (bw A D k p') :=
  match Nat.lt_or_ge p p' with
  | .inl l => lt_ne F (hg.inc k p p' hk l hp')
  | .inr g => fun e => lt_ne F (hg.inc k p' p hk (Nat.lt_of_le_of_ne g (fun e' => hne e'.symm)) hp) e.symm

omit hD in
theorem xr_box {j : Nat} {l : Ly S} (hl : lget D j = some l) : xr (col A D s0 s1 h ξ lo hi) (A.length + j) = hi j := by
  unfold xr; rw [px_box A D s0 s1 h ξ lo hi hl, wd_box A D s0 s1 h ξ lo hi hl]; lib_ring

include hh hg

theorem valid_col : Valid (col A D s0 s1 h ξ lo hi) where
  tgtOk e he := by
    have hop := (seg_col A D s0 s1 h ξ lo hi e).1 he
    match op_bw hop with
    | ⟨b, p, hb, hp, eb⟩ =>
      subst eb
      have hl0 := bw_lab hD b hb p hp
      have et0 : (col A D s0 s1 h ξ lo hi).tgt (bw A D b p) = fw A D b p := tgtW_bw hD b hb p hp
      rw [et0]
      match fw_res' hD hb hp with
      | .inl ⟨j, l, q, hl, _, hq, ef, ebw⟩ =>
        rw [ef]
        have hjN := lget_some_lt D j hl
        refine ⟨?_, ?_, ?_, ?_⟩
        · show A.length + j < A.length + D.length + _
          rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hjN (Nat.le_add_right _ _)) _
        · show q < nIn (ckind A D (A.length + j)); rw [ckind_box A D hl]; exact hq
        · show inLab (ckind A D (A.length + j)) q = outLab (ckind A D (bw A D b p).1) (bw A D b p).2
          rw [ckind_box A D hl, hl0]
          have hj := bw_lab hD j (Nat.le_of_lt hjN) (l.L.length + q) (by
            rw [len_in hD hl]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) (Nat.le_add_right _ _))
          rw [ebw, hl0, lev_in hD j hl, getD_l _ _ _ (by rw [lenA]; exact Nat.add_lt_add_left hq _), getD_r] at hj
          exact hj.symm
        · show (col A D s0 s1 h ξ lo hi).src (A.length + j, q) = _
          rw [src_box A D s0 s1 h ξ lo hi q hl, ebw]
      | .inr ⟨s, hs, ef, ebw⟩ =>
        rw [ef]
        refine ⟨?_, ?_, ?_, ?_⟩
        · show A.length + D.length + s < A.length + D.length + _
          exact Nat.add_lt_add_left hs _
        · show 0 < nIn (ckind A D (A.length + D.length + s)); rw [ckind_snk]; exact Nat.zero_lt_one
        · show inLab (ckind A D (A.length + D.length + s)) 0 = outLab (ckind A D (bw A D b p).1) (bw A D b p).2
          rw [ckind_snk, hl0]
          have hj := bw_lab hD D.length (Nat.le_refl _) s hs
          rw [ebw, hl0] at hj
          exact hj.symm
        · show (col A D s0 s1 h ξ lo hi).src (A.length + D.length + s, 0) = _
          rw [src_snk, ebw]
  srcOk m q hm hq := by
    match ncases A D m with
    | .inl h1 =>
      have : nIn ((col A D s0 s1 h ξ lo hi).kind m) = 0 := by show nIn (ckind A D m) = 0; rw [ckind_src A D h1]; rfl
      rw [this] at hq; exact absurd hq (Nat.not_lt_zero _)
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1
      have hq' : q < (S.dom l.g).length := by have this : q < nIn (ckind A D _) := hq; rw [ckind_box A D hl] at this; exact this
      have hjN := lget_some_lt D j hl
      have hpos : l.L.length + q < (lev A D j).length := by
        rw [len_in hD hl]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq' _) (Nat.le_add_right _ _)
      rw [src_box A D s0 s1 h ξ lo hi q hl]
      refine ⟨(seg_col A D s0 s1 h ξ lo hi _).2 (bw_op hD j (Nat.le_of_lt hjN) _ hpos).1, ?_⟩
      show tgtW A D _ = _
      rw [tgtW_bw hD j (Nat.le_of_lt hjN) _ hpos, fw_D A D hl hq']
    | .inr (.inr ⟨s, e1⟩) =>
      subst e1
      have hs : s < (lev A D D.length).length := Nat.lt_of_add_lt_add_left hm
      have hq0 : q = 0 := by
        have this : q < nIn (ckind A D _) := hq; rw [ckind_snk] at this
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ this)
      subst hq0
      rw [src_snk]
      refine ⟨(seg_col A D s0 s1 h ξ lo hi _).2 (bw_op hD D.length (Nat.le_refl _) s hs).1, ?_⟩
      show tgtW A D _ = _
      rw [tgtW_bw hD D.length (Nat.le_refl _) s hs, fw_end]
  prog e he := by
    match life hD s0 s1 h ξ lo hi ((seg_col A D s0 s1 h ξ lo hi e).1 he) with
    | ⟨b, t, L⟩ => rw [L.pyl, L.pyh]; exact lo_lt_hi hh L.tN L.bt
  segs e e' he he' hne y ho ho' := by
    have op := (seg_col A D s0 s1 h ξ lo hi e).1 he
    have op' := (seg_col A D s0 s1 h ξ lo hi e').1 he'
    rw [X_op hD op, X_op hD op']
    match life hD s0 s1 h ξ lo hi op, life hD s0 s1 h ξ lo hi op' with
    | ⟨b, t, L⟩, ⟨b', t', L'⟩ =>
      have o1 := ho.1; have o2 := ho.2; have o1' := ho'.1; have o2' := ho'.2
      rw [L.pyl] at o1; rw [L.pyh] at o2; rw [L'.pyl] at o1'; rw [L'.pyh] at o2'
      have bt' : b ≤ t' := lo_hi hh (Nat.le_trans L.bt L.tN) L'.tN (F.trans _ _ _ o1 o2')
      have b't : b' ≤ t := lo_hi hh (Nat.le_trans L'.bt L'.tN) L.tN (F.trans _ _ _ o1' o2)
      have common : ∀ k, b ≤ k → k ≤ t → b' ≤ k → k ≤ t' → ξ e ≠ ξ e' := fun k a1 a2 a3 a4 =>
        match L.pres k a1 a2, L'.pres k a3 a4 with
        | ⟨p, hp, ep, _⟩, ⟨p', hp', ep', _⟩ => by
          rw [← ep, ← ep']
          exact inc_ne hg (Nat.le_trans a2 L.tN) hp hp' (fun e2 => hne (by rw [← ep, ← ep', e2]))
      exact match Nat.lt_or_ge b b' with
      | .inl l => common b' (Nat.le_of_lt l) b't (Nat.le_refl _) L'.bt
      | .inr g => common b (Nat.le_refl _) L.bt g bt'
  nodes e k he hk ho := by
    have op := (seg_col A D s0 s1 h ξ lo hi e).1 he
    rw [X_op hD op]
    match life hD s0 s1 h ξ lo hi op with
    | ⟨b, t, L⟩ =>
      have o1 := ho.1; have o2 := ho.2
      rw [L.pyl] at o1; rw [L.pyh] at o2
      match ncases A D k with
      | .inl h1 =>
        rw [py_src A D s0 s1 h ξ lo hi h1] at o1
        exact absurd o1 (fun l => (s0_le hh (Nat.le_trans L.bt L.tN)).elim (fun l2 => lt_asymm F l l2)
          (fun e2 => F.irr _ (by rw [← e2] at l; exact l)))
      | .inr (.inl ⟨j, l, hl, e1⟩) =>
        subst e1
        rw [py_box A D s0 s1 h ξ lo hi hl] at o1 o2
        have hjN := lget_some_lt D j hl
        have bj := lo_box hh (Nat.le_trans L.bt L.tN) o1
        have jt := box_hi hh L.tN hjN o2
        match L.pres j bj (Nat.le_of_lt jt) with
        | ⟨p, hp, ep, ef⟩ =>
          rw [← ep, px_box A D s0 s1 h ξ lo hi hl, xr_box hl]
          rw [len_in hD hl] at hp
          match split3 p l.L.length (S.dom l.g).length with
          | .inl h2 => exact .inl (hg.L j l p hl h2)
          | .inr (.inl ⟨q, hq, e2⟩) =>
            rw [e2, fw_D A D hl hq] at ef
            exact absurd ef.symm (L.endk j q jt)
          | .inr (.inr ⟨r, e2⟩) =>
            rw [e2] at hp ⊢
            exact .inr (hg.R j l r hl (lt_R hp))
      | .inr (.inr ⟨s, e1⟩) =>
        subst e1
        rw [py_snk] at o2
        exact absurd o2 (fun l => (le_s1 hh L.tN).elim (fun l2 => lt_asymm F l l2) (fun e2 => F.irr _ (by rw [e2] at l; exact l)))
  outOrd n p p' y hn hpp hp' _ _ := by
    match ncases A D n with
    | .inl h1 =>
      have : nOut ((col A D s0 s1 h ξ lo hi).kind n) = 1 := by show nOut (ckind A D n) = 1; rw [ckind_src A D h1]; rfl
      rw [this] at hp'
      exact absurd (Nat.lt_of_lt_of_le hpp (Nat.le_of_lt_succ hp')) (Nat.not_lt_zero _)
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1
      have hc : p' < (S.cod l.g).length := by have this : p' < nOut (ckind A D _) := hp'; rw [ckind_box A D hl] at this; exact this
      have hjN := lget_some_lt D j hl
      have o1 : OP A D (A.length + j, p) := .inr ⟨j, l, hl, rfl, Nat.lt_trans hpp hc⟩
      have o2 : OP A D (A.length + j, p') := .inr ⟨j, l, hl, rfl, hc⟩
      rw [X_op hD o1, X_op hD o2, ← bw_O A D hl (Nat.lt_trans hpp hc), ← bw_O A D hl hc]
      exact hg.inc (j + 1) _ _ (Nat.succ_le_of_lt hjN) (Nat.add_lt_add_left hpp _)
        (by rw [len_out hl]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) (Nat.le_add_right _ _))
    | .inr (.inr ⟨s, e1⟩) =>
      subst e1
      have this : p' < nOut (ckind A D _) := hp'; rw [ckind_snk] at this
      exact absurd this (Nat.not_lt_zero _)
  inOrd m q q' y hm hqq hq' _ _ := by
    match ncases A D m with
    | .inl h1 =>
      have this : q' < nIn (ckind A D m) := hq'; rw [ckind_src A D h1] at this
      exact absurd this (Nat.not_lt_zero _)
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1
      have hd : q' < (S.dom l.g).length := by have this : q' < nIn (ckind A D _) := hq'; rw [ckind_box A D hl] at this; exact this
      have hjN := lget_some_lt D j hl
      have hp1 : l.L.length + q' < (lev A D j).length := by
        rw [len_in hD hl]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _) (Nat.le_add_right _ _)
      have hp0 : l.L.length + q < (lev A D j).length := Nat.lt_trans (Nat.add_lt_add_left hqq _) hp1
      rw [src_box A D s0 s1 h ξ lo hi q hl, src_box A D s0 s1 h ξ lo hi q' hl,
        X_col A D s0 s1 h ξ lo hi hD (Nat.le_of_lt hjN) hp0, X_col A D s0 s1 h ξ lo hi hD (Nat.le_of_lt hjN) hp1]
      exact hg.inc j _ _ (Nat.le_of_lt hjN) (Nat.add_lt_add_left hqq _) hp1
    | .inr (.inr ⟨s, e1⟩) =>
      subst e1
      have this : q' < nIn (ckind A D _) := hq'; rw [ckind_snk] at this
      exact absurd (Nat.lt_of_lt_of_le hqq (Nat.le_of_lt_succ this)) (Nat.not_lt_zero _)
  pts k k' hk hk' hne he := by
    have xs0 : ∀ n, n < A.length → xr (col A D s0 s1 h ξ lo hi) n = ξ (bw A D 0 n) := fun n h1 => by
      unfold xr; rw [px_src A D s0 s1 h ξ lo hi h1, wd_src A D s0 s1 h ξ lo hi h1]; show _ = ξ (n, 0); lib_ring
    have xsN : ∀ s, xr (col A D s0 s1 h ξ lo hi) (A.length + D.length + s) = ξ (bw A D D.length s) := fun s => by
      unfold xr; rw [px_snk, wd_snk]; lib_ring
    have tri : ∀ {x y : F.K}, x ≠ y → F.lt x y ∨ F.lt y x := fun {x y} ne => match F.tri x y with
      | .inl l => .inl l
      | .inr (.inl e) => absurd e ne
      | .inr (.inr l) => .inr l
    match ncases A D k, ncases A D k' with
    | .inl h1, .inl h2 =>
      rw [xs0 k h1, xs0 k' h2, px_src A D s0 s1 h ξ lo hi h1, px_src A D s0 s1 h ξ lo hi h2]
      exact tri (inc_ne hg (Nat.zero_le _) h1 h2 hne)
    | .inl h1, .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1; rw [py_src A D s0 s1 h ξ lo hi h1, py_box A D s0 s1 h ξ lo hi hl] at he
      exact absurd he (lt_ne F (hh.lo j (lget_some_lt D j hl)))
    | .inl h1, .inr (.inr ⟨s, e1⟩) =>
      subst e1; rw [py_src A D s0 s1 h ξ lo hi h1, py_snk] at he
      exact absurd he (lt_ne F hh.s01)
    | .inr (.inl ⟨j, l, hl, e1⟩), .inl h2 =>
      subst e1; rw [py_src A D s0 s1 h ξ lo hi h2, py_box A D s0 s1 h ξ lo hi hl] at he
      exact absurd he.symm (lt_ne F (hh.lo j (lget_some_lt D j hl)))
    | .inr (.inl ⟨j, l, hl, e1⟩), .inr (.inl ⟨j', l', hl', e2⟩) =>
      subst e1; subst e2
      rw [py_box A D s0 s1 h ξ lo hi hl, py_box A D s0 s1 h ξ lo hi hl'] at he
      have hjj : j ≠ j' := fun e => hne (by rw [e])
      exact absurd he (match Nat.lt_or_ge j j' with
        | .inl l2 => lt_ne F (hh.mono j j' l2 (lget_some_lt D j' hl'))
        | .inr g => fun e => lt_ne F (hh.mono j' j (Nat.lt_of_le_of_ne g (fun e' => hjj e'.symm)) (lget_some_lt D j hl)) e.symm)
    | .inr (.inl ⟨j, l, hl, e1⟩), .inr (.inr ⟨s, e2⟩) =>
      subst e1; subst e2; rw [py_box A D s0 s1 h ξ lo hi hl, py_snk] at he
      exact absurd he (lt_ne F (hh.hi j (lget_some_lt D j hl)))
    | .inr (.inr ⟨s, e1⟩), .inl h2 =>
      subst e1; rw [py_src A D s0 s1 h ξ lo hi h2, py_snk] at he
      exact absurd he.symm (lt_ne F hh.s01)
    | .inr (.inr ⟨s, e1⟩), .inr (.inl ⟨j, l, hl, e2⟩) =>
      subst e1; subst e2; rw [py_box A D s0 s1 h ξ lo hi hl, py_snk] at he
      exact absurd he.symm (lt_ne F (hh.hi j (lget_some_lt D j hl)))
    | .inr (.inr ⟨s, e1⟩), .inr (.inr ⟨s', e2⟩) =>
      subst e1; subst e2
      rw [xsN, xsN, px_snk, px_snk]
      exact tri (inc_ne hg (Nat.le_refl _) (Nat.lt_of_add_lt_add_left hk) (Nat.lt_of_add_lt_add_left hk')
        (fun e => hne (by rw [e])))
  wd0 k hk := by
    match ncases A D k with
    | .inl h1 => rw [wd_src A D s0 s1 h ξ lo hi h1]; exact .inr rfl
    | .inr (.inl ⟨j, l, hl, e1⟩) => subst e1; rw [wd_box A D s0 s1 h ξ lo hi hl]; exact le_sub0 (hg.lh j l hl)
    | .inr (.inr ⟨s, e1⟩) => subst e1; rw [wd_snk]; exact .inr rfl
  oxIn n p hn hp := by
    match ncases A D n with
    | .inl h1 => rw [ox_src A D s0 s1 h ξ lo hi p h1, wd_src A D s0 s1 h ξ lo hi h1]; exact ⟨.inr rfl, .inr rfl⟩
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1
      have hc : p < (S.cod l.g).length := by have this : p < nOut (ckind A D _) := hp; rw [ckind_box A D hl] at this; exact this
      rw [ox_box A D s0 s1 h ξ lo hi p hl, wd_box A D s0 s1 h ξ lo hi hl]
      have ob := hg.outB j l p hl hc
      exact ⟨le_sub0 ob.1, le_subs ob.2⟩
    | .inr (.inr ⟨s, e1⟩) =>
      subst e1
      have this : p < nOut (ckind A D _) := hp; rw [ckind_snk] at this
      exact absurd this (Nat.not_lt_zero _)
  ixIn m q hm hq := by
    match ncases A D m with
    | .inl h1 =>
      have this : q < nIn (ckind A D m) := hq; rw [ckind_src A D h1] at this
      exact absurd this (Nat.not_lt_zero _)
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1
      have hd : q < (S.dom l.g).length := by have this : q < nIn (ckind A D _) := hq; rw [ckind_box A D hl] at this; exact this
      rw [ix_box A D s0 s1 h ξ lo hi q hl, wd_box A D s0 s1 h ξ lo hi hl]
      have ib := hg.inB j l q hl hd
      exact ⟨le_sub0 ib.1, le_subs ib.2⟩
    | .inr (.inr ⟨s, e1⟩) =>
      subst e1; rw [ix_snk, wd_snk]; exact ⟨.inr rfl, .inr rfl⟩

omit hD hg in
theorem generic_col : Generic (col A D s0 s1 h ξ lo hi) := fun j k _ _ hb hne he => by
  match ncases A D j with
  | .inl h1 =>
    have this : IsBox (ckind A D j) := hb; rw [ckind_src A D h1] at this; exact this
  | .inr (.inr ⟨s, e1⟩) =>
    subst e1; have this : IsBox (ckind A D _) := hb; rw [ckind_snk] at this; exact this
  | .inr (.inl ⟨i, l, hl, e1⟩) =>
    subst e1
    rw [py_box A D s0 s1 h ξ lo hi hl] at he
    have hiN := lget_some_lt D i hl
    match ncases A D k with
    | .inl h2 => rw [py_src A D s0 s1 h ξ lo hi h2] at he; exact lt_ne F (hh.lo i hiN) he.symm
    | .inr (.inr ⟨s, e2⟩) => subst e2; rw [py_snk] at he; exact lt_ne F (hh.hi i hiN) he
    | .inr (.inl ⟨i', l', hl', e2⟩) =>
      subst e2
      rw [py_box A D s0 s1 h ξ lo hi hl'] at he
      have hii : i ≠ i' := fun e => hne (by rw [e])
      exact match Nat.lt_or_ge i i' with
        | .inl l2 => lt_ne F (hh.mono i i' l2 (lget_some_lt D i' hl')) he
        | .inr g => lt_ne F (hh.mono i' i (Nat.lt_of_le_of_ne g (fun e' => hii e'.symm)) hiN) he.symm

end V

end TP

end Found

#print axioms Found.TP.valid_col
#print axioms Found.TP.generic_col
#print axioms Found.TP.le_sub0
#print axioms Found.TP.le_subs
#print axioms Found.TP.ne_of_inc
#print axioms Found.TP.X_op
#print axioms Found.TP.inc_ne
#print axioms Found.TP.xr_box
