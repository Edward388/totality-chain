/-
  T193 (topological), part 20. found/Top20 — the column drawing of a layer
  list D from A: output points of A at height s0, the box of layer j at
  height h j (a bar from lo j to hi j), input points of the final object at
  height s1; every wire is one vertical segment at x = ξ(the port starting
  it). Here: the node cases, the segments are exactly the output ports, the
  segment ends are tgtW / the wire of a position, and x of every segment is
  ξ at every height.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top19

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-- the three kinds of nodes -/
def ncase {α : Type} (A : Ob) (D : List (Ly S)) (n : Nat) (fs : Nat → α) (fb : Nat → Ly S → α) (fk : Nat → α) : α :=
  match Nat.decLt n A.length with
  | isTrue _ => fs n
  | isFalse _ => match lget D (n - A.length) with
    | some l => fb (n - A.length) l
    | none => fk (n - A.length - D.length)

section N

variable {α : Type} (A : Ob) (D : List (Ly S)) (fs : Nat → α) (fb : Nat → Ly S → α) (fk : Nat → α)

theorem nc_src {n : Nat} (h : n < A.length) : ncase A D n fs fb fk = fs n := by
  unfold ncase
  match Nat.decLt n A.length with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem nc_box {j : Nat} {l : Ly S} (h : lget D j = some l) : ncase A D (A.length + j) fs fb fk = fb j l := by
  unfold ncase
  match Nat.decLt (A.length + j) A.length with
  | isTrue h' => exact absurd h' (Nat.not_lt_of_le (Nat.le_add_right _ _))
  | isFalse _ =>
    show (match lget D (A.length + j - A.length) with
      | some l => fb (A.length + j - A.length) l
      | none => _) = _
    rw [asub, h]

theorem nc_snk (s : Nat) : ncase A D (A.length + D.length + s) fs fb fk = fk s := by
  unfold ncase
  match Nat.decLt (A.length + D.length + s) A.length with
  | isTrue h' => exact absurd h' nlt3
  | isFalse _ =>
    show (match lget D (A.length + D.length + s - A.length) with
      | some l => _
      | none => fk (A.length + D.length + s - A.length - D.length)) = _
    rw [Nat.add_assoc, asub, lget_ge D _ (Nat.le_add_right _ _), asub]

end N

theorem ncases (A : Ob) (D : List (Ly S)) (n : Nat) :
    n < A.length ∨ (∃ j l, lget D j = some l ∧ n = A.length + j) ∨ (∃ s, n = A.length + D.length + s) :=
  match Nat.lt_or_ge n A.length with
  | .inl h => .inl h
  | .inr h =>
    match Nat.lt_or_ge (n - A.length) D.length with
    | .inl h2 => match lget_lt D _ h2 with
      | ⟨l, hl⟩ => .inr (.inl ⟨_, l, hl, (subD _ _ h).symm⟩)
    | .inr h2 => .inr (.inr ⟨n - A.length - D.length, by rw [Nat.add_assoc, subD _ _ h2, subD _ _ h]⟩)

/-- the column drawing -/
def col (A : Ob) (D : List (Ly S)) (s0 s1 : F.K) (h : Nat → F.K) (ξ : Nat × Nat → F.K) (lo hi : Nat → F.K) : Drw F S where
  nn := A.length + D.length + (lev A D D.length).length
  kind := ckind A D
  px n := ncase A D n (fun n => ξ (n, 0)) (fun j _ => lo j) (fun s => ξ (bw A D D.length s))
  py n := ncase A D n (fun _ => s0) (fun j _ => h j) (fun _ => s1)
  tgt e := tgtW A D e
  src e := ncase A D e.1 (fun _ => (0, 0)) (fun j l => bw A D j (l.L.length + e.2)) (fun s => bw A D D.length s)
  wd n := ncase A D n (fun _ => F.R.zero) (fun j _ => sub F.R (hi j) (lo j)) (fun _ => F.R.zero)
  ox n p := ncase A D n (fun _ => F.R.zero) (fun j _ => sub F.R (ξ (n, p)) (lo j)) (fun _ => F.R.zero)
  ix n q := ncase A D n (fun _ => F.R.zero) (fun j l => sub F.R (ξ (bw A D j (l.L.length + q))) (lo j)) (fun _ => F.R.zero)

section C

variable (A : Ob) (D : List (Ly S)) (s0 s1 : F.K) (h : Nat → F.K) (ξ : Nat × Nat → F.K) (lo hi : Nat → F.K)

theorem px_src {n : Nat} (h1 : n < A.length) : (col A D s0 s1 h ξ lo hi).px n = ξ (n, 0) :=
  nc_src A D (fun n => ξ (n, 0)) (fun j _ => lo j) (fun s => ξ (bw A D D.length s)) h1
theorem px_box {j : Nat} {l : Ly S} (hl : lget D j = some l) : (col A D s0 s1 h ξ lo hi).px (A.length + j) = lo j :=
  nc_box A D (fun n => ξ (n, 0)) (fun j _ => lo j) (fun s => ξ (bw A D D.length s)) hl
theorem px_snk (s : Nat) : (col A D s0 s1 h ξ lo hi).px (A.length + D.length + s) = ξ (bw A D D.length s) :=
  nc_snk A D (fun n => ξ (n, 0)) (fun j _ => lo j) (fun s => ξ (bw A D D.length s)) s
theorem py_src {n : Nat} (h1 : n < A.length) : (col A D s0 s1 h ξ lo hi).py n = s0 :=
  nc_src A D (fun _ => s0) (fun j _ => h j) (fun _ => s1) h1
theorem py_box {j : Nat} {l : Ly S} (hl : lget D j = some l) : (col A D s0 s1 h ξ lo hi).py (A.length + j) = h j :=
  nc_box A D (fun _ => s0) (fun j _ => h j) (fun _ => s1) hl
theorem py_snk (s : Nat) : (col A D s0 s1 h ξ lo hi).py (A.length + D.length + s) = s1 :=
  nc_snk A D (fun _ => s0) (fun j _ => h j) (fun _ => s1) s
theorem wd_src {n : Nat} (h1 : n < A.length) : (col A D s0 s1 h ξ lo hi).wd n = F.R.zero :=
  nc_src A D (fun _ => F.R.zero) (fun j _ => sub F.R (hi j) (lo j)) (fun _ => F.R.zero) h1
theorem wd_box {j : Nat} {l : Ly S} (hl : lget D j = some l) : (col A D s0 s1 h ξ lo hi).wd (A.length + j) = sub F.R (hi j) (lo j) :=
  nc_box A D (fun _ => F.R.zero) (fun j _ => sub F.R (hi j) (lo j)) (fun _ => F.R.zero) hl
theorem wd_snk (s : Nat) : (col A D s0 s1 h ξ lo hi).wd (A.length + D.length + s) = F.R.zero :=
  nc_snk A D (fun _ => F.R.zero) (fun j _ => sub F.R (hi j) (lo j)) (fun _ => F.R.zero) s
theorem ox_src {n : Nat} (p : Nat) (h1 : n < A.length) : (col A D s0 s1 h ξ lo hi).ox n p = F.R.zero :=
  nc_src A D (fun _ => F.R.zero) (fun j _ => sub F.R (ξ (n, p)) (lo j)) (fun _ => F.R.zero) h1
theorem ox_box {j : Nat} {l : Ly S} (p : Nat) (hl : lget D j = some l) :
    (col A D s0 s1 h ξ lo hi).ox (A.length + j) p = sub F.R (ξ (A.length + j, p)) (lo j) :=
  nc_box A D (fun _ => F.R.zero) (fun j' _ => sub F.R (ξ (A.length + j, p)) (lo j')) (fun _ => F.R.zero) hl
theorem ix_box {j : Nat} {l : Ly S} (q : Nat) (hl : lget D j = some l) :
    (col A D s0 s1 h ξ lo hi).ix (A.length + j) q = sub F.R (ξ (bw A D j (l.L.length + q))) (lo j) :=
  nc_box A D (fun _ => F.R.zero) (fun j l => sub F.R (ξ (bw A D j (l.L.length + q))) (lo j)) (fun _ => F.R.zero) hl
theorem ix_snk (s q : Nat) : (col A D s0 s1 h ξ lo hi).ix (A.length + D.length + s) q = F.R.zero :=
  nc_snk A D (fun _ => F.R.zero) (fun j l => sub F.R (ξ (bw A D j (l.L.length + q))) (lo j)) (fun _ => F.R.zero) s
theorem src_box {j : Nat} {l : Ly S} (q : Nat) (hl : lget D j = some l) :
    (col A D s0 s1 h ξ lo hi).src (A.length + j, q) = bw A D j (l.L.length + q) :=
  nc_box A D (fun _ => (0, 0)) (fun j l => bw A D j (l.L.length + q)) (fun s => bw A D D.length s) hl
theorem src_snk (s q : Nat) : (col A D s0 s1 h ξ lo hi).src (A.length + D.length + s, q) = bw A D D.length s :=
  nc_snk A D (fun _ => (0, 0)) (fun j l => bw A D j (l.L.length + q)) (fun s => bw A D D.length s) s

theorem seg_col (e : Nat × Nat) : Seg (col A D s0 s1 h ξ lo hi) e ↔ OP A D e := by
  constructor
  · intro ⟨hn, hp⟩
    match ncases A D e.1 with
    | .inl h1 =>
      have hk : (col A D s0 s1 h ξ lo hi).kind e.1 = .src (getD A e.1) := ckind_src A D h1
      have hp' := hp
      rw [hk] at hp'
      exact .inl ⟨h1, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hp')⟩
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      have hk : (col A D s0 s1 h ξ lo hi).kind e.1 = .box l.g := by show ckind A D e.1 = _; rw [e1, ckind_box A D hl]
      exact .inr ⟨j, l, hl, e1, by have := hp; rw [hk] at this; exact this⟩
    | .inr (.inr ⟨s, e1⟩) =>
      have hk : (col A D s0 s1 h ξ lo hi).kind e.1 = .snk (getD (lev A D D.length) s) := by
        show ckind A D e.1 = _; rw [e1, ckind_snk]
      have := hp; rw [hk] at this; exact absurd this (Nat.not_lt_zero _)
  · intro hop
    match hop with
    | .inl ⟨h1, h2⟩ =>
      refine ⟨Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)), ?_⟩
      show e.2 < nOut (ckind A D e.1); rw [ckind_src A D h1, h2]; exact Nat.zero_lt_one
    | .inr ⟨j, l, hl, e1, hq⟩ =>
      refine ⟨?_, ?_⟩
      · show e.1 < A.length + D.length + _
        rw [e1, Nat.add_assoc]
        exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (lget_some_lt D j hl) (Nat.le_add_right _ _)) _
      · show e.2 < nOut (ckind A D e.1); rw [e1, ckind_box A D hl]; exact hq

theorem xs_col {e : Nat × Nat} (he : OP A D e) : xs (col A D s0 s1 h ξ lo hi) e = ξ e := by
  unfold xs
  match he with
  | .inl ⟨h1, h2⟩ =>
    rw [px_src A D s0 s1 h ξ lo hi h1, ox_src A D s0 s1 h ξ lo hi _ h1]
    match e, h2 with
    | (n, p), h2 => have h2' : p = 0 := h2; rw [h2']; show F.R.add (ξ (n, 0)) F.R.zero = ξ (n, 0); lib_ring
  | .inr ⟨j, l, hl, e1, _⟩ =>
    match e, e1 with
    | (n, p), e1 =>
      have e1' : n = A.length + j := e1
      show F.R.add ((col A D s0 s1 h ξ lo hi).px n) ((col A D s0 s1 h ξ lo hi).ox n p) = ξ (n, p)
      rw [e1', px_box A D s0 s1 h ξ lo hi hl, ox_box A D s0 s1 h ξ lo hi _ hl]; lib_ring

theorem xt_col {B : Ob} (hD : DTy D A B) {k p : Nat} (hk : k ≤ D.length) (hp : p < (lev A D k).length) :
    xt (col A D s0 s1 h ξ lo hi) (bw A D k p) = ξ (bw A D k p) := by
  unfold xt hiN
  show F.R.add ((col A D s0 s1 h ξ lo hi).px (tgtW A D (bw A D k p)).1) ((col A D s0 s1 h ξ lo hi).ix (tgtW A D (bw A D k p)).1 (tgtW A D (bw A D k p)).2) = _
  rw [tgtW_bw hD k hk p hp]
  match fw_res' hD hk hp with
  | .inl ⟨j, l, q, hl, _, _, ef, eb⟩ =>
    rw [ef]
    show F.R.add ((col A D s0 s1 h ξ lo hi).px (A.length + j)) ((col A D s0 s1 h ξ lo hi).ix (A.length + j) q) = _
    rw [px_box A D s0 s1 h ξ lo hi hl, ix_box A D s0 s1 h ξ lo hi _ hl, eb]; lib_ring
  | .inr ⟨s, _, ef, eb⟩ =>
    rw [ef]
    show F.R.add ((col A D s0 s1 h ξ lo hi).px (A.length + D.length + s)) ((col A D s0 s1 h ξ lo hi).ix (A.length + D.length + s) 0) = _
    rw [px_snk, ix_snk, eb]; lib_ring

/-- every segment is vertical at x = ξ -/
theorem X_col {B : Ob} (hD : DTy D A B) {k p : Nat} (hk : k ≤ D.length) (hp : p < (lev A D k).length) (y : F.K) :
    X (col A D s0 s1 h ξ lo hi) (bw A D k p) y = ξ (bw A D k p) := by
  have e1 := xs_col A D s0 s1 h ξ lo hi (bw_op hD k hk p hp).1
  have e2 := xt_col A D s0 s1 h ξ lo hi hD hk hp
  unfold X
  rw [e1, e2]; lib_ring

end C

end TP

end Found

#print axioms Found.TP.nc_snk
#print axioms Found.TP.ncases
#print axioms Found.TP.seg_col
#print axioms Found.TP.xs_col
#print axioms Found.TP.xt_col
#print axioms Found.TP.X_col
#print axioms Found.TP.nc_src
#print axioms Found.TP.nc_box
#print axioms Found.TP.px_src
#print axioms Found.TP.px_box
#print axioms Found.TP.px_snk
#print axioms Found.TP.py_src
#print axioms Found.TP.py_box
#print axioms Found.TP.py_snk
#print axioms Found.TP.wd_src
#print axioms Found.TP.wd_box
#print axioms Found.TP.wd_snk
#print axioms Found.TP.ox_src
#print axioms Found.TP.ox_box
#print axioms Found.TP.ix_box
#print axioms Found.TP.ix_snk
#print axioms Found.TP.src_box
#print axioms Found.TP.src_snk
