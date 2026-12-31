/-
  T193 (topological), part 25. found/Top25 — the canonical x-data of a
  typed layer list (level 0 at repeated midpoints of (0, 1), then level by
  level by the one-layer step, with an optional given value for boxes
  without inputs): the x of the wire at a position of a level is the value
  of that level there, and the data are good for D.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top24

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-- the x-values of the levels -/
def xv (A : Ob) (D : List (Ly S)) (ov : Nat → Option F.K) : Nat → Nat → F.K
  | 0 => chain F.R.zero F.R.one
  | k + 1 => match lget D k with
    | none => xv A D ov k
    | some l => nextF (xv A D ov k) (ov k) l.L.length (S.dom l.g).length (S.cod l.g).length l.R.length

/-- the wire x-values, and the bars -/
def xic (A : Ob) (D : List (Ly S)) (ov : Nat → Option F.K) (e : Nat × Nat) : F.K :=
  ncase A D e.1 (fun n => xv A D ov 0 n)
    (fun j l => chain (bvF (xv A D ov j) (ov j) l.L.length (S.dom l.g).length)
      (rvF (xv A D ov j) l.L.length (S.dom l.g).length l.R.length) e.2) (fun _ => F.R.zero)

def loc (A : Ob) (D : List (Ly S)) (ov : Nat → Option F.K) (j : Nat) : F.K :=
  match lget D j with
  | some l => loB (xv A D ov j) (ov j) l.L.length (S.dom l.g).length l.R.length
  | none => F.R.zero

def hic (A : Ob) (D : List (Ly S)) (ov : Nat → Option F.K) (j : Nat) : F.K :=
  match lget D j with
  | some l => hiB (xv A D ov j) (ov j) l.L.length (S.dom l.g).length (S.cod l.g).length l.R.length
  | none => F.R.zero

section X

variable (A : Ob) (D : List (Ly S)) (ov : Nat → Option F.K)

theorem xv_some {k : Nat} {l : Ly S} (hl : lget D k = some l) :
    xv A D ov (k + 1) = nextF (xv A D ov k) (ov k) l.L.length (S.dom l.g).length (S.cod l.g).length l.R.length := by
  show (match lget D k with
    | none => xv A D ov k
    | some l => nextF (xv A D ov k) (ov k) l.L.length (S.dom l.g).length (S.cod l.g).length l.R.length) = _
  rw [hl]

theorem loc_some {j : Nat} {l : Ly S} (hl : lget D j = some l) :
    loc A D ov j = loB (xv A D ov j) (ov j) l.L.length (S.dom l.g).length l.R.length := by
  unfold loc; rw [hl]

theorem hic_some {j : Nat} {l : Ly S} (hl : lget D j = some l) :
    hic A D ov j = hiB (xv A D ov j) (ov j) l.L.length (S.dom l.g).length (S.cod l.g).length l.R.length := by
  unfold hic; rw [hl]

theorem xic_box {j : Nat} {l : Ly S} (hl : lget D j = some l) (q : Nat) :
    xic A D ov (A.length + j, q) = chain (bvF (xv A D ov j) (ov j) l.L.length (S.dom l.g).length)
      (rvF (xv A D ov j) l.L.length (S.dom l.g).length l.R.length) q :=
  nc_box A D (fun n => xv A D ov 0 n)
    (fun j l => chain (bvF (xv A D ov j) (ov j) l.L.length (S.dom l.g).length)
      (rvF (xv A D ov j) l.L.length (S.dom l.g).length l.R.length) q) (fun _ => F.R.zero) hl

variable {A D} {B : Ob} (hD : DTy D A B)
include hD

/-- the x of the wire at a position is the level value there -/
theorem xic_bw : (k : Nat) → k ≤ D.length → (p : Nat) → p < (lev A D k).length → xic A D ov (bw A D k p) = xv A D ov k p
  | 0, _, p, hp => nc_src A D (fun n => xv A D ov 0 n) _ (fun _ => F.R.zero) hp
  | k + 1, hk, p, hp =>
    match lget_lt D k hk with
    | ⟨l, hl⟩ => by
      rw [len_out hl] at hp
      rw [xv_some A D ov hl]
      have kk := Nat.le_of_lt hk
      match split3 p l.L.length (S.cod l.g).length with
      | .inl h =>
        rw [bw_L A D hl h, nextF_L h, xic_bw k kk p (by rw [len_in hD hl]; exact lt3 h)]
      | .inr (.inl ⟨q, hq, e⟩) =>
        rw [e, bw_O A D hl hq, nextF_O hq, xic_box A D ov hl]
      | .inr (.inr ⟨r, e⟩) =>
        rw [e] at hp ⊢
        rw [bw_R A D hl r, nextF_R r, xic_bw k kk _ (by rw [len_in hD hl]; exact Nat.add_lt_add_left (lt_R hp) _)]

/-- the given values are admissible -/
def OvAll (A : Ob) (D : List (Ly S)) (ov : Nat → Option F.K) : Prop :=
  ∀ k l, lget D k = some l → OvOK (xv A D ov k) (ov k) l.L.length (S.dom l.g).length l.R.length

theorem xv_inc (hov : OvAll A D ov) : (k : Nat) → k ≤ D.length → Inc (xv A D ov k) (lev A D k).length
  | 0, _ => ⟨fun p p' hpp _ => chain_mono F.zero_lt_one p p' hpp,
      fun p _ => (chain_in F.zero_lt_one p).1, fun p _ => (chain_in F.zero_lt_one p).2⟩
  | k + 1, hk =>
    match lget_lt D k hk with
    | ⟨l, hl⟩ => by
      rw [xv_some A D ov hl, len_out hl]
      have ih := xv_inc hov k (Nat.le_of_lt hk)
      rw [len_in hD hl] at ih
      exact next_inc ih (hov k l hl)

/-- the canonical data are good -/
theorem good_c (hov : OvAll A D ov) : Good A D (xic A D ov) (loc A D ov) (hic A D ov) where
  inc k p p' hk hpp hp' := by
    rw [xic_bw ov hD k hk p (Nat.lt_trans hpp hp'), xic_bw ov hD k hk p' hp']
    exact (xv_inc ov hD hov k hk).mono p p' hpp hp'
  L j l p hl hp := by
    have hjN := Nat.le_of_lt (lget_some_lt D j hl)
    have ih := xv_inc ov hD hov j hjN
    rw [len_in hD hl] at ih
    rw [xic_bw ov hD j hjN p (by rw [len_in hD hl]; exact lt3 hp), loc_some A D ov hl]
    exact bar_L ih (hov j l hl) hp
  R j l r hl hr := by
    have hjN := Nat.le_of_lt (lget_some_lt D j hl)
    have ih := xv_inc ov hD hov j hjN
    rw [len_in hD hl] at ih
    rw [xic_bw ov hD j hjN _ (by rw [len_in hD hl]; exact Nat.add_lt_add_left hr _), hic_some A D ov hl]
    exact bar_R ih (hov j l hl) hr
  inB j l q hl hq := by
    have hjN := Nat.le_of_lt (lget_some_lt D j hl)
    have ih := xv_inc ov hD hov j hjN
    rw [len_in hD hl] at ih
    rw [xic_bw ov hD j hjN _ (by rw [len_in hD hl]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) (Nat.le_add_right _ _)),
      loc_some A D ov hl, hic_some A D ov hl]
    exact bar_in ih (hov j l hl) hq
  outB j l q hl hq := by
    have hjN := Nat.le_of_lt (lget_some_lt D j hl)
    have ih := xv_inc ov hD hov j hjN
    rw [len_in hD hl] at ih
    rw [xic_box A D ov hl, loc_some A D ov hl, hic_some A D ov hl]
    exact bar_out ih (hov j l hl) hq
  lh j l hl := by
    have hjN := Nat.le_of_lt (lget_some_lt D j hl)
    have ih := xv_inc ov hD hov j hjN
    rw [len_in hD hl] at ih
    rw [loc_some A D ov hl, hic_some A D ov hl]
    exact bar_lh ih (hov j l hl)

omit hD in
theorem ov_none : OvAll A D (fun _ => (none : Option F.K)) := fun _ _ _ _ _ e => by cases e

end X

end TP

end Found

#print axioms Found.TP.xic_bw
#print axioms Found.TP.xv_inc
#print axioms Found.TP.good_c
#print axioms Found.TP.ov_none
#print axioms Found.TP.xv_some
#print axioms Found.TP.loc_some
#print axioms Found.TP.hic_some
#print axioms Found.TP.xic_box
