/-
  T193 (topological), part 26. found/Top26 — the standard column drawing
  real A D (heights 0 < 1 < … < N + 1 for sources, boxes, sinks; canonical
  x-data), and horizontal motions between column drawings: two column
  drawings of D with the same heights and good x-data are joined by the
  straight horizontal motion (every intermediate drawing is the column
  drawing of the interpolated data, which are again good).

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top25

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-! ## heights -/

def natF (F : OF) : Nat → F.K
  | 0 => F.R.zero
  | n + 1 => F.R.add (natF F n) F.R.one

theorem natF_step (n : Nat) : F.lt (natF F n) (natF F (n + 1)) := by
  have := F.add_lt _ _ (natF F n) F.zero_lt_one
  rw [show F.R.add F.R.zero (natF F n) = natF F n by lib_ring, F.R.add_comm] at this
  exact this

theorem natF_lt : (i j : Nat) → i < j → F.lt (natF F i) (natF F j)
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | i, j + 1, h => match Nat.lt_or_ge i j with
    | .inl l => F.trans _ _ _ (natF_lt i j l) (natF_step j)
    | .inr g => by rw [Nat.le_antisymm (Nat.le_of_lt_succ h) g]; exact natF_step j

/-- the standard heights -/
theorem hh_std (N : Nat) : HH N (natF F 0) (natF F (N + 1)) (fun j => natF F (j + 1)) :=
  ⟨natF_lt _ _ (Nat.zero_lt_succ _), fun _ _ => natF_lt _ _ (Nat.zero_lt_succ _),
   fun _ hj => natF_lt _ _ (Nat.succ_lt_succ hj), fun _ _ hij _ => natF_lt _ _ (Nat.succ_lt_succ hij)⟩

/-- the standard column drawing of D -/
def real (F : OF) (A : Ob) (D : List (Ly S)) : Drw F S :=
  col A D (natF F 0) (natF F (D.length + 1)) (fun j => natF F (j + 1))
    (xic A D (fun _ => none)) (loc A D (fun _ => none)) (hic A D (fun _ => none))

theorem real_ok {A B : Ob} {D : List (Ly S)} (hD : DTy D A B) :
    Valid (real F A D) ∧ Generic (real F A D) ∧ Reads (real F A D) D :=
  ⟨valid_col hD (hh_std D.length) (good_c _ hD ov_none), generic_col (hh_std D.length),
   reads_col hD (hh_std D.length) (good_c _ hD ov_none)⟩

/-! ## interpolating x-data -/

theorem le_of_sub0 {x y : F.K} (h : le F F.R.zero (sub F.R y x)) : le F x y :=
  h.elim (fun l => .inl (pos_sub F l)) (fun e => .inr (by
    calc x = F.R.add x F.R.zero := by lib_ring
      _ = F.R.add x (sub F.R y x) := by rw [e]
      _ = y := by lib_ring))

theorem add_nn {x y : F.K} (hx : le F F.R.zero x) (hy : le F F.R.zero y) : le F F.R.zero (F.R.add x y) :=
  hx.elim (fun l => .inl (add_nn_pos F hy l |> fun h => by rw [F.R.add_comm]; exact h))
    (fun e => by rw [← e, show F.R.add F.R.zero y = y by lib_ring]; exact hy)

theorem lin_le {a b c d t : F.K} (h1 : le F a c) (h2 : le F b d) (ht : In01 F t) : le F (lin F a b t) (lin F c d t) := by
  apply le_of_sub0
  have e : sub F.R (lin F c d t) (lin F a b t) =
      F.R.add (F.R.mul (sub F.R F.R.one t) (sub F.R c a)) (F.R.mul t (sub F.R d b)) := by unfold lin; lib_ring
  rw [e]
  exact add_nn (mul_nn F (le_sub0 ht.2) (le_sub0 h1)) (mul_nn F ht.1 (le_sub0 h2))

theorem lin_lt_le {a b c d t : F.K} (h1 : F.lt a c) (h2 : F.lt b d) (ht : In01 F t) : F.lt (lin F a b t) (lin F c d t) :=
  lin_lt F h1 h2 ht

section G

variable {A : Ob} {D : List (Ly S)} {ξ0 ξ1 : Nat × Nat → F.K} {lo0 lo1 hi0 hi1 : Nat → F.K}

theorem good_lin (g0 : Good A D ξ0 lo0 hi0) (g1 : Good A D ξ1 lo1 hi1) {t : F.K} (ht : In01 F t) :
    Good A D (fun e => lin F (ξ0 e) (ξ1 e) t) (fun j => lin F (lo0 j) (lo1 j) t) (fun j => lin F (hi0 j) (hi1 j) t) where
  inc k p p' hk hpp hp' := lin_lt F (g0.inc k p p' hk hpp hp') (g1.inc k p p' hk hpp hp') ht
  L j l p hl hp := lin_lt F (g0.L j l p hl hp) (g1.L j l p hl hp) ht
  R j l r hl hr := lin_lt F (g0.R j l r hl hr) (g1.R j l r hl hr) ht
  inB j l q hl hq := ⟨lin_le (g0.inB j l q hl hq).1 (g1.inB j l q hl hq).1 ht,
    lin_le (g0.inB j l q hl hq).2 (g1.inB j l q hl hq).2 ht⟩
  outB j l q hl hq := ⟨lin_le (g0.outB j l q hl hq).1 (g1.outB j l q hl hq).1 ht,
    lin_le (g0.outB j l q hl hq).2 (g1.outB j l q hl hq).2 ht⟩
  lh j l hl := lin_le (g0.lh j l hl) (g1.lh j l hl) ht

end G

theorem ncase_lin (A : Ob) (D : List (Ly S)) (n : Nat) (t : F.K)
    (fs0 fs1 : Nat → F.K) (fb0 fb1 : Nat → Ly S → F.K) (fk0 fk1 : Nat → F.K) :
    lin F (ncase A D n fs0 fb0 fk0) (ncase A D n fs1 fb1 fk1) t =
      ncase A D n (fun n => lin F (fs0 n) (fs1 n) t) (fun j l => lin F (fb0 j l) (fb1 j l) t) (fun s => lin F (fk0 s) (fk1 s) t) := by
  unfold ncase
  match Nat.decLt n A.length with
  | isTrue _ => rfl
  | isFalse _ =>
    match lget D (n - A.length) with
    | some _ => rfl
    | none => rfl

theorem ncase_congr {α : Type} (A : Ob) (D : List (Ly S)) (n : Nat) {fs gs : Nat → α} {fb gb : Nat → Ly S → α} {fk gk : Nat → α}
    (hs : ∀ n, fs n = gs n) (hb : ∀ j l, fb j l = gb j l) (hk : ∀ s, fk s = gk s) :
    ncase A D n fs fb fk = ncase A D n gs gb gk := by
  unfold ncase
  match Nat.decLt n A.length with
  | isTrue _ => exact hs n
  | isFalse _ =>
    match lget D (n - A.length) with
    | some l => exact hb _ l
    | none => exact hk _

section M

variable (A : Ob) (D : List (Ly S)) (s0 s1 : F.K) (h : Nat → F.K) (ξ0 ξ1 : Nat × Nat → F.K) (lo0 lo1 hi0 hi1 : Nat → F.K) (t : F.K)

theorem ix_src {ξ : Nat × Nat → F.K} {lo hi : Nat → F.K} {n : Nat} (q : Nat) (h1 : n < A.length) :
    (col A D s0 s1 h ξ lo hi).ix n q = F.R.zero :=
  nc_src A D (fun _ => F.R.zero) (fun j l => sub F.R (ξ (bw A D j (l.L.length + q))) (lo j)) (fun _ => F.R.zero) h1

theorem ox_snk {ξ : Nat × Nat → F.K} {lo hi : Nat → F.K} (s p : Nat) :
    (col A D s0 s1 h ξ lo hi).ox (A.length + D.length + s) p = F.R.zero :=
  nc_snk A D (fun _ => F.R.zero) (fun j' _ => sub F.R (ξ (A.length + D.length + s, p)) (lo j')) (fun _ => F.R.zero) s

theorem mix_px (n : Nat) : lin F ((col A D s0 s1 h ξ0 lo0 hi0).px n) ((col A D s0 s1 h ξ1 lo1 hi1).px n) t =
    (col A D s0 s1 h (fun e => lin F (ξ0 e) (ξ1 e) t) (fun j => lin F (lo0 j) (lo1 j) t) (fun j => lin F (hi0 j) (hi1 j) t)).px n := by
  match ncases A D n with
  | .inl h1 => rw [px_src A D s0 s1 h ξ0 lo0 hi0 h1, px_src A D s0 s1 h ξ1 lo1 hi1 h1, px_src A D s0 s1 h _ _ _ h1]
  | .inr (.inl ⟨j, l, hl, e1⟩) =>
    subst e1; rw [px_box A D s0 s1 h ξ0 lo0 hi0 hl, px_box A D s0 s1 h ξ1 lo1 hi1 hl, px_box A D s0 s1 h _ _ _ hl]
  | .inr (.inr ⟨s, e1⟩) =>
    subst e1; rw [px_snk A D s0 s1 h ξ0 lo0 hi0, px_snk A D s0 s1 h ξ1 lo1 hi1, px_snk A D s0 s1 h _ _ _]

theorem mix_wd (n : Nat) : lin F ((col A D s0 s1 h ξ0 lo0 hi0).wd n) ((col A D s0 s1 h ξ1 lo1 hi1).wd n) t =
    (col A D s0 s1 h (fun e => lin F (ξ0 e) (ξ1 e) t) (fun j => lin F (lo0 j) (lo1 j) t) (fun j => lin F (hi0 j) (hi1 j) t)).wd n := by
  match ncases A D n with
  | .inl h1 => rw [wd_src A D s0 s1 h ξ0 lo0 hi0 h1, wd_src A D s0 s1 h ξ1 lo1 hi1 h1, wd_src A D s0 s1 h _ _ _ h1]; unfold lin; lib_ring
  | .inr (.inl ⟨j, l, hl, e1⟩) =>
    subst e1; rw [wd_box A D s0 s1 h ξ0 lo0 hi0 hl, wd_box A D s0 s1 h ξ1 lo1 hi1 hl, wd_box A D s0 s1 h _ _ _ hl]
    unfold lin; lib_ring
  | .inr (.inr ⟨s, e1⟩) =>
    subst e1; rw [wd_snk A D s0 s1 h ξ0 lo0 hi0, wd_snk A D s0 s1 h ξ1 lo1 hi1, wd_snk A D s0 s1 h _ _ _]; unfold lin; lib_ring

theorem mix_ox (n p : Nat) : lin F ((col A D s0 s1 h ξ0 lo0 hi0).ox n p) ((col A D s0 s1 h ξ1 lo1 hi1).ox n p) t =
    (col A D s0 s1 h (fun e => lin F (ξ0 e) (ξ1 e) t) (fun j => lin F (lo0 j) (lo1 j) t) (fun j => lin F (hi0 j) (hi1 j) t)).ox n p := by
  match ncases A D n with
  | .inl h1 => rw [ox_src A D s0 s1 h ξ0 lo0 hi0 p h1, ox_src A D s0 s1 h ξ1 lo1 hi1 p h1, ox_src A D s0 s1 h _ _ _ p h1]; unfold lin; lib_ring
  | .inr (.inl ⟨j, l, hl, e1⟩) =>
    subst e1; rw [ox_box A D s0 s1 h ξ0 lo0 hi0 p hl, ox_box A D s0 s1 h ξ1 lo1 hi1 p hl, ox_box A D s0 s1 h _ _ _ p hl]
    unfold lin; lib_ring
  | .inr (.inr ⟨s, e1⟩) =>
    subst e1; rw [ox_snk A D s0 s1 h s p, ox_snk A D s0 s1 h s p, ox_snk A D s0 s1 h s p]; unfold lin; lib_ring

theorem mix_ix (n q : Nat) : lin F ((col A D s0 s1 h ξ0 lo0 hi0).ix n q) ((col A D s0 s1 h ξ1 lo1 hi1).ix n q) t =
    (col A D s0 s1 h (fun e => lin F (ξ0 e) (ξ1 e) t) (fun j => lin F (lo0 j) (lo1 j) t) (fun j => lin F (hi0 j) (hi1 j) t)).ix n q := by
  match ncases A D n with
  | .inl h1 => rw [ix_src A D s0 s1 h q h1, ix_src A D s0 s1 h q h1, ix_src A D s0 s1 h q h1]; unfold lin; lib_ring
  | .inr (.inl ⟨j, l, hl, e1⟩) =>
    subst e1; rw [ix_box A D s0 s1 h ξ0 lo0 hi0 q hl, ix_box A D s0 s1 h ξ1 lo1 hi1 q hl, ix_box A D s0 s1 h _ _ _ q hl]
    unfold lin; lib_ring
  | .inr (.inr ⟨s, e1⟩) =>
    subst e1; rw [ix_snk A D s0 s1 h ξ0 lo0 hi0, ix_snk A D s0 s1 h ξ1 lo1 hi1, ix_snk A D s0 s1 h _ _ _]; unfold lin; lib_ring

end M

/-- column drawings of D with the same heights and good data are joined by a horizontal motion -/
theorem hmove_col {A B : Ob} {D : List (Ly S)} (hD : DTy D A B) {s0 s1 : F.K} {h : Nat → F.K} (hh : HH D.length s0 s1 h)
    {ξ0 ξ1 : Nat × Nat → F.K} {lo0 lo1 hi0 hi1 : Nat → F.K} (g0 : Good A D ξ0 lo0 hi0) (g1 : Good A D ξ1 lo1 hi1) :
    HMove (col A D s0 s1 h ξ0 lo0 hi0) (col A D s0 s1 h ξ1 lo1 hi1) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun t ht => ?_⟩
  have hv := valid_col hD hh (good_lin g0 g1 ht)
  exact valid_rn (σ := id) (τ := id) (G := col A D s0 s1 h (fun e => lin F (ξ0 e) (ξ1 e) t)
    (fun j => lin F (lo0 j) (lo1 j) t) (fun j => lin F (hi0 j) (hi1 j) t))
    (G' := mixX (col A D s0 s1 h ξ0 lo0 hi0) (col A D s0 s1 h ξ1 lo1 hi1) t) ⟨rfl, fun n hn => ⟨hn, rfl⟩, fun n hn => ⟨hn, rfl⟩, fun _ _ => rfl,
    fun n _ => mix_px A D s0 s1 h ξ0 ξ1 lo0 lo1 hi0 hi1 t n, fun _ _ => rfl,
    fun n _ => mix_wd A D s0 s1 h ξ0 ξ1 lo0 lo1 hi0 hi1 t n, fun n p _ _ => mix_ox A D s0 s1 h ξ0 ξ1 lo0 lo1 hi0 hi1 t n p,
    fun n q _ _ => mix_ix A D s0 s1 h ξ0 ξ1 lo0 lo1 hi0 hi1 t n q, fun _ _ => rfl, fun _ _ _ _ => rfl⟩ hv

end TP

end Found

#print axioms Found.TP.natF_lt
#print axioms Found.TP.real_ok
#print axioms Found.TP.good_lin
#print axioms Found.TP.hmove_col
#print axioms Found.TP.natF_step
#print axioms Found.TP.hh_std
#print axioms Found.TP.le_of_sub0
#print axioms Found.TP.add_nn
#print axioms Found.TP.lin_le
#print axioms Found.TP.lin_lt_le
#print axioms Found.TP.ncase_lin
#print axioms Found.TP.ncase_congr
#print axioms Found.TP.ix_src
#print axioms Found.TP.ox_snk
#print axioms Found.TP.mix_px
#print axioms Found.TP.mix_wd
#print axioms Found.TP.mix_ox
#print axioms Found.TP.mix_ix
