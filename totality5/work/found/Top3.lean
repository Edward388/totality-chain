/-
  T193 (topological), part 3. found/Top3 — horizontal motions: two drawings
  with the same nodes, heights and segments, joined by moving every
  x-coordinate (bar positions, widths and port offsets) linearly, the
  drawing valid for all t ∈ [0, 1]. At a fixed height every x is then affine
  in t, so by the intermediate value theorem no comparison can change sign:
  the reading is the same at both ends.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top2

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-- the drawing at time t of the horizontal motion from G0 to G1 -/
def mixX (G0 G1 : Drw F S) (t : F.K) : Drw F S :=
  ⟨G0.nn, G0.kind, fun k => lin F (G0.px k) (G1.px k) t, G0.py, G0.tgt, G0.src,
   fun k => lin F (G0.wd k) (G1.wd k) t, fun n p => lin F (G0.ox n p) (G1.ox n p) t,
   fun n p => lin F (G0.ix n p) (G1.ix n p) t⟩

structure SameShape (G0 G1 : Drw F S) : Prop where
  nn : G1.nn = G0.nn
  kind : G1.kind = G0.kind
  py : G1.py = G0.py
  tgt : G1.tgt = G0.tgt
  src : G1.src = G0.src

def HMove (G0 G1 : Drw F S) : Prop := SameShape G0 G1 ∧ ∀ t, In01 F t → Valid (mixX G0 G1 t)

/-- a strict comparison of affine functions without crossing persists -/
theorem lt_keep {a0 a1 b0 b1 : F.K} (h : ∀ t, In01 F t → lin F a0 a1 t ≠ lin F b0 b1 t) (h0 : F.lt a0 b0) :
    F.lt a1 b1 := by
  have hz : ∀ t, In01 F t → lin F (sub F.R b0 a0) (sub F.R b1 a1) t ≠ F.R.zero := fun t ht e => h t ht (by
    have e2 : lin F (sub F.R b0 a0) (sub F.R b1 a1) t = sub F.R (lin F b0 b1 t) (lin F a0 a1 t) := by unfold lin; lib_ring
    rw [e2] at e
    calc lin F a0 a1 t = F.R.add (lin F a0 a1 t) (sub F.R (lin F b0 b1 t) (lin F a0 a1 t)) := by rw [e]; lib_ring
      _ = lin F b0 b1 t := by lib_ring)
  exact pos_sub F (keep_pos F hz (sub_pos F h0))

/-- x of a segment from its end data -/
def Xf (a b c d ylo yhi y : F.K) : F.K :=
  F.R.add (F.R.add a b) (F.R.mul (F.R.mul (sub F.R y ylo) (sub F.R (F.R.add c d) (F.R.add a b))) (F.inv (sub F.R yhi ylo)))

theorem X_eq (G : Drw F S) (e : Nat × Nat) (y : F.K) :
    X G e y = Xf (G.px e.1) (G.ox e.1 e.2) (G.px (G.tgt e).1) (G.ix (G.tgt e).1 (G.tgt e).2) (G.py e.1) (G.py (G.tgt e).1) y := rfl

theorem X_mix (G0 G1 : Drw F S) (hs : SameShape G0 G1) (t : F.K) (e : Nat × Nat) (y : F.K) :
    X (mixX G0 G1 t) e y = lin F (X G0 e y) (X G1 e y) t := by
  rw [X_eq, X_eq, X_eq, hs.py, hs.tgt]
  show Xf (lin F (G0.px e.1) (G1.px e.1) t) (lin F (G0.ox e.1 e.2) (G1.ox e.1 e.2) t)
    (lin F (G0.px (G0.tgt e).1) (G1.px (G0.tgt e).1) t) (lin F (G0.ix (G0.tgt e).1 (G0.tgt e).2) (G1.ix (G0.tgt e).1 (G0.tgt e).2) t)
    (G0.py e.1) (G0.py (G0.tgt e).1) y = _
  unfold Xf lin; lib_ring

theorem xr_mix (G0 G1 : Drw F S) (t : F.K) (k : Nat) : xr (mixX G0 G1 t) k = lin F (xr G0 k) (xr G1 k) t := by
  show F.R.add (lin F (G0.px k) (G1.px k) t) (lin F (G0.wd k) (G1.wd k) t) = _
  unfold xr lin; lib_ring

theorem lin0 (a b : F.K) : lin F a b F.R.zero = a := lin_zero F a b
theorem lin1 (a b : F.K) : lin F a b F.R.one = b := lin_one F a b

theorem in0 : In01 F F.R.zero := ⟨.inr rfl, .inl F.zero_lt_one⟩
theorem in1 : In01 F F.R.one := ⟨.inl F.zero_lt_one, .inr rfl⟩

section H

variable {G0 G1 : Drw F S} (hm : HMove G0 G1)
include hm

theorem seg_eq (e : Nat × Nat) : Seg G1 e ↔ Seg G0 e := by
  unfold Seg; rw [hm.1.nn, hm.1.kind]

theorem open_eq (e : Nat × Nat) (y : F.K) : Open G1 e y ↔ Open G0 e y := by
  unfold Open hiN; rw [hm.1.py, hm.1.tgt]

/-- x-comparisons at a fixed height persist along the motion -/
theorem xx_keep {e e' : Nat × Nat} {y : F.K} (he : Seg G0 e) (he' : Seg G0 e') (hne : e ≠ e')
    (ho : Open G0 e y) (ho' : Open G0 e' y) (h0 : F.lt (X G0 e y) (X G0 e' y)) : F.lt (X G1 e y) (X G1 e' y) :=
  lt_keep (fun t ht => by
    rw [← X_mix G0 G1 hm.1 t e y, ← X_mix G0 G1 hm.1 t e' y]
    exact (hm.2 t ht).segs e e' he he' hne y ho ho') h0

theorem xn_keep {e : Nat × Nat} {k : Nat} (he : Seg G0 e) (hk : k < G0.nn) (ho : Open G0 e (G0.py k)) :
    (F.lt (X G0 e (G0.py k)) (G0.px k) → F.lt (X G1 e (G0.py k)) (G1.px k)) ∧
    (F.lt (xr G0 k) (X G0 e (G0.py k)) → F.lt (xr G1 k) (X G1 e (G0.py k))) :=
  ⟨lt_keep (fun t ht => by
      rw [← X_mix G0 G1 hm.1 t e]
      exact node_ne_px (hm.2 t ht) he hk ho),
   lt_keep (fun t ht e' => by
      rw [← X_mix G0 G1 hm.1 t e, ← xr_mix] at e'
      exact node_ne_xr (hm.2 t ht) he hk ho e'.symm)⟩

theorem lft_eq (hv0 : Valid G0) (hv1 : Valid G1) {j : Nat} (hj : j < G0.nn) (e : Nat × Nat) :
    Lft G1 j e ↔ Lft G0 j e := by
  constructor
  · intro ⟨hs, ho, hl⟩
    rw [hm.1.py] at ho hl
    have hs0 := (seg_eq hm e).1 hs
    have ho0 := (open_eq hm e _).1 ho
    refine ⟨hs0, ho0, ?_⟩
    match hv0.nodes e j hs0 hj ho0 with
    | .inl h => exact h
    | .inr h =>
      exact absurd ((xn_keep hm hs0 hj ho0).2 h) (lt_asymm F (lt_of_lt_of_le F hl (px_le_xr hv1 (by rw [hm.1.nn]; exact hj))))
  · intro ⟨hs, ho, hl⟩
    have h1 := (xn_keep hm hs hj ho).1 hl
    refine ⟨(seg_eq hm e).2 hs, ?_, ?_⟩
    · rw [hm.1.py]; exact (open_eq hm e _).2 ho
    · rw [hm.1.py]; exact h1

theorem rgt_eq (hv0 : Valid G0) (hv1 : Valid G1) {j : Nat} (hj : j < G0.nn) (e : Nat × Nat) :
    Rgt G1 j e ↔ Rgt G0 j e := by
  constructor
  · intro ⟨hs, ho, hl⟩
    rw [hm.1.py] at ho hl
    have hs0 := (seg_eq hm e).1 hs
    have ho0 := (open_eq hm e _).1 ho
    refine ⟨hs0, ho0, ?_⟩
    match hv0.nodes e j hs0 hj ho0 with
    | .inl h =>
      exact absurd ((xn_keep hm hs0 hj ho0).1 h) (lt_asymm F (lt_of_le_of_lt F (px_le_xr hv1 (by rw [hm.1.nn]; exact hj)) hl))
    | .inr h => exact h
  · intro ⟨hs, ho, hl⟩
    have h1 := (xn_keep hm hs hj ho).2 hl
    refine ⟨(seg_eq hm e).2 hs, ?_, ?_⟩
    · rw [hm.1.py]; exact (open_eq hm e _).2 ho
    · rw [hm.1.py]; exact h1

theorem incr_keep {y : F.K} {P : Nat × Nat → Prop} (hP : ∀ e, P e → Seg G0 e ∧ Open G0 e y) :
    (l : List (Nat × Nat)) → (∀ e, e ∈ l → P e) → Incr F (fun e => X G0 e y) l → Incr F (fun e => X G1 e y) l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: l, hl, h =>
    have ha := hP a (hl a (.head _))
    have hb := hP b (hl b (.tail _ (.head _)))
    ⟨xx_keep hm ha.1 hb.1 (fun e => lt_ne F h.1 (by rw [e])) ha.2 hb.2 h.1,
     incr_keep hP (b :: l) (fun e m => hl e (.tail _ m)) h.2⟩

end H

end TP

end Found

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-- horizontal motions do not change the reading -/
theorem hmove_reads {G0 G1 : Drw F S} (hm : HMove G0 G1) (hv0 : Valid G0) (hv1 : Valid G1)
    {D : List (Ly S)} (h : Reads G0 D) : Reads G1 D := by
  match h with
  | ⟨bl, he, hi, hf⟩ =>
  refine ⟨bl, ⟨he.1, fun j => (he.2 j).trans (by rw [hm.1.nn, hm.1.kind])⟩, by rw [hm.1.py]; exact hi, ?_⟩
  have hlay : ∀ j ly, j < G0.nn → LayerOf G0 j ly → LayerOf G1 j ly := fun j ly hj ⟨g, Ls, Rs, hk, hL, iL, hR, iR, e⟩ =>
    ⟨g, Ls, Rs, by rw [hm.1.kind]; exact hk,
      ⟨hL.1, fun x => (hL.2 x).trans (lft_eq hm hv0 hv1 hj x).symm⟩,
      by rw [hm.1.py]; exact incr_keep hm (P := Lft G0 j) (fun e h => ⟨h.1, h.2.1⟩) Ls (fun e m => (hL.2 e).1 m) iL,
      ⟨hR.1, fun x => (hR.2 x).trans (rgt_eq hm hv0 hv1 hj x).symm⟩,
      by rw [hm.1.py]; exact incr_keep hm (P := Rgt G0 j) (fun e h => ⟨h.1, h.2.1⟩) Rs (fun e m => (hR.2 e).1 m) iR,
      by rw [e]; unfold labs lab; rw [hm.1.kind]⟩
  have go : ∀ (l : List Nat) (D : List (Ly S)), (∀ j, j ∈ l → j < G0.nn) → Fa2 (LayerOf G0) l D → Fa2 (LayerOf G1) l D :=
    fun l D hl hf => by
      induction hf with
      | nil => exact .nil
      | cons h _ ih => exact .cons (hlay _ _ (hl _ (.head _)) h) (ih (fun j m => hl j (.tail _ m)))
  exact go bl D (fun j m => ((he.2 j).1 m).1) hf

end TP

end Found

#print axioms Found.TP.lt_keep
#print axioms Found.TP.X_mix
#print axioms Found.TP.hmove_reads
#print axioms Found.TP.X_eq
#print axioms Found.TP.xr_mix
#print axioms Found.TP.lin0
#print axioms Found.TP.lin1
#print axioms Found.TP.in0
#print axioms Found.TP.in1
#print axioms Found.TP.seg_eq
#print axioms Found.TP.open_eq
#print axioms Found.TP.xx_keep
#print axioms Found.TP.xn_keep
#print axioms Found.TP.lft_eq
#print axioms Found.TP.rgt_eq
#print axioms Found.TP.incr_keep
