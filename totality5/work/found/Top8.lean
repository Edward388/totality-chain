/-
  T193 (topological), part 8. found/Top8 — sides during the swap of two
  boxes P (below at the start) and Q:
  * a passing segment keeps its side of P and of Q for all t, and two
    passing segments keep their order at both heights; at the meeting time
    the two heights coincide;
  * the inputs of Q at P's height lie on the side of Q's position, the
    outputs of P at Q's height on the side of P's position (at the start),
    and symmetrically at the end.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top7

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-! ## generic -/

theorem same_side {a b c : F.K} (hz : ∀ t, In01 F t → lin F a b t ≠ c) (t : F.K) (ht : In01 F t) :
    (F.lt a c ↔ F.lt (lin F a b t) c) ∧ (F.lt c a ↔ F.lt c (lin F a b t)) := by
  have hz' : ∀ t, In01 F t → lin F a b t ≠ lin F c c t := fun t ht e => hz t ht (by rw [lin_const] at e; exact e)
  refine ⟨⟨fun h => by have := lt_keep_at hz' h t ht; rw [lin_const] at this; exact this, fun h => ?_⟩,
    ⟨fun h => by
      have := lt_keep_at (fun t ht e => hz' t ht e.symm) h t ht; rw [lin_const] at this; exact this, fun h => ?_⟩⟩
  · match F.tri a c with
    | .inl h' => exact h'
    | .inr (.inl e) => exact absurd (by rw [lin0]; exact e) (hz F.R.zero in0)
    | .inr (.inr h') =>
      have := lt_keep_at (fun t ht e => hz' t ht e.symm) h' t ht; rw [lin_const] at this
      exact absurd h (lt_asymm F this)
  · match F.tri c a with
    | .inl h' => exact h'
    | .inr (.inl e) => exact absurd (by rw [lin0]; exact e.symm) (hz F.R.zero in0)
    | .inr (.inr h') =>
      have := lt_keep_at hz' h' t ht; rw [lin_const] at this
      exact absurd h (lt_asymm F this)

theorem same_order {a b c d : F.K} (hz : ∀ t, In01 F t → lin F a b t ≠ lin F c d t) (t : F.K) (ht : In01 F t) :
    F.lt a c ↔ F.lt (lin F a b t) (lin F c d t) :=
  ⟨fun h => lt_keep_at hz h t ht, fun h => match F.tri a c with
    | .inl h' => h'
    | .inr (.inl e) => absurd (by rw [lin0, lin0]; exact e) (hz F.R.zero in0)
    | .inr (.inr h') => absurd h (lt_asymm F (lt_keep_at (fun t ht e => hz t ht e.symm) h' t ht))⟩

/-! ## time parameters -/

theorem mul_in {ts u : F.K} (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) (h0 : le F F.R.zero u) (h1 : F.lt u F.R.one) :
    In01 F (F.R.mul u ts) :=
  le_mul_le ⟨h0, .inl h1⟩ (in_open t0 t1)

theorem after_in {ts u : F.K} (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) (h0 : F.lt F.R.zero u) (h1 : le F u F.R.one) :
    In01 F (subT ts F.R.one u) :=
  sub_in (in_open t0 t1) in1 ⟨.inl h0, h1⟩

section U

variable {G0 G1 : Drw F S} {Fm : F.K → Drw F S} {P Q : Nat} (sw : Swap G0 G1 Fm P Q)
include sw

theorem openFt {e : Nat × Nat} {y : F.K} (t : F.K) (h1 : F.lt ((Fm t).py e.1) y) (h2 : F.lt y ((Fm t).py (hiN G0 e))) :
    Open (Fm t) e y := ⟨h1, by unfold hiN at h2 ⊢; rw [sw.fam.tgt]; exact h2⟩

theorem pass_open {e : Nat × Nat} (hp : Pass G0 P Q e) (t : F.K) (ht : In01 F t) :
    Open (Fm t) e ((Fm t).py P) ∧ Open (Fm t) e ((Fm t).py Q) := by
  match hp with
  | ⟨hs, lP, lQ, hP', hQ', a, b⟩ =>
  have hh := hi_lt sw e hs
  exact ⟨openFt sw t ((keepP sw hs.1 lP lQ).1 a t ht) ((keepP sw hh hP' hQ').2 (F.trans _ _ _ sw.lo0 b) t ht),
    openFt sw t ((keepQ sw hs.1 lP lQ).1 (F.trans _ _ _ a sw.lo0) t ht) ((keepQ sw hh hP' hQ').2 b t ht)⟩

/-- a passing segment never meets the bars of P or Q at their heights -/
theorem pass_sides {e : Nat × Nat} (hp : Pass G0 P Q e) :
    ((∀ t, In01 F t → lin F (X G0 e (G0.py P)) (X G1 e (G1.py P)) t ≠ G0.px P) ∧
     (∀ t, In01 F t → lin F (X G0 e (G0.py P)) (X G1 e (G1.py P)) t ≠ xr G0 P)) ∧
    ((∀ t, In01 F t → lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) t ≠ G0.px Q) ∧
     (∀ t, In01 F t → lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) t ≠ xr G0 Q)) :=
  ⟨⟨fun t ht h => by
    rw [← sw.fam.X t e P hp.1] at h
    have := node_ne_px (sw.fam.valid t ht) ((segF sw.fam t e).2 hp.1) (by rw [sw.fam.nn]; exact sw.hP) (pass_open sw hp t ht).1
    rw [sw.fam.px] at this; exact this h,
   fun t ht h => by
    rw [← sw.fam.X t e P hp.1] at h
    have := node_ne_xr (sw.fam.valid t ht) ((segF sw.fam t e).2 hp.1) (by rw [sw.fam.nn]; exact sw.hP) (pass_open sw hp t ht).1
    rw [xrF sw.fam] at this; exact this h⟩,
   ⟨fun t ht h => by
    rw [← sw.fam.X t e Q hp.1] at h
    have := node_ne_px (sw.fam.valid t ht) ((segF sw.fam t e).2 hp.1) (by rw [sw.fam.nn]; exact sw.hQ) (pass_open sw hp t ht).2
    rw [sw.fam.px] at this; exact this h,
   fun t ht h => by
    rw [← sw.fam.X t e Q hp.1] at h
    have := node_ne_xr (sw.fam.valid t ht) ((segF sw.fam t e).2 hp.1) (by rw [sw.fam.nn]; exact sw.hQ) (pass_open sw hp t ht).2
    rw [xrF sw.fam] at this; exact this h⟩⟩

theorem pass_orders {e e' : Nat × Nat} (hp : Pass G0 P Q e) (hp' : Pass G0 P Q e') (hne : e ≠ e') :
    (∀ t, In01 F t → lin F (X G0 e (G0.py P)) (X G1 e (G1.py P)) t ≠ lin F (X G0 e' (G0.py P)) (X G1 e' (G1.py P)) t) ∧
    (∀ t, In01 F t → lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) t ≠ lin F (X G0 e' (G0.py Q)) (X G1 e' (G1.py Q)) t) :=
  ⟨fun t ht h => by
    rw [← sw.fam.X t e P hp.1, ← sw.fam.X t e' P hp'.1] at h
    exact (sw.fam.valid t ht).segs e e' ((segF sw.fam t e).2 hp.1) ((segF sw.fam t e').2 hp'.1) hne _
      (pass_open sw hp t ht).1 (pass_open sw hp' t ht).1 h,
   fun t ht h => by
    rw [← sw.fam.X t e Q hp.1, ← sw.fam.X t e' Q hp'.1] at h
    exact (sw.fam.valid t ht).segs e e' ((segF sw.fam t e).2 hp.1) ((segF sw.fam t e').2 hp'.1) hne _
      (pass_open sw hp t ht).2 (pass_open sw hp' t ht).2 h⟩

/-- at the meeting time both heights give the same x -/
theorem meet_X {t : F.K} (e : Nat × Nat) (he : Seg G0 e) (hm : (Fm t).py P = (Fm t).py Q) :
    lin F (X G0 e (G0.py P)) (X G1 e (G1.py P)) t = lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) t := by
  rw [← sw.fam.X t e P he, ← sw.fam.X t e Q he, hm]

/-! ## validity at the two ends -/

theorem XF0 (e : Nat × Nat) (y : F.K) : X (Fm F.R.zero) e y = X G0 e y := by
  rw [X_eq, X_eq, sw.fam.px, sw.fam.ox, sw.fam.ix, sw.fam.tgt, pyF0 sw.fam, pyF0 sw.fam]

theorem XF1 (e : Nat × Nat) (y : F.K) : X (Fm F.R.one) e y = X G1 e y := by
  rw [X_eq, X_eq, sw.fam.px, sw.fam.ox, sw.fam.ix, sw.fam.tgt, pyF1 sw.fam, pyF1 sw.fam, sw.fam.px1, sw.fam.ox1,
    sw.fam.ix1, sw.fam.tgt1]

theorem openF0 {e : Nat × Nat} {y : F.K} (h : Open G0 e y) : Open (Fm F.R.zero) e y := by
  refine ⟨by rw [pyF0 sw.fam]; exact h.1, ?_⟩
  have h2 := h.2; unfold hiN at h2 ⊢; rw [sw.fam.tgt, pyF0 sw.fam]; exact h2

theorem openF1 {e : Nat × Nat} {y : F.K} (h : Open G1 e y) : Open (Fm F.R.one) e y := by
  refine ⟨by rw [pyF1 sw.fam]; exact h.1, ?_⟩
  have h2 := h.2; unfold hiN at h2 ⊢; rw [sw.fam.tgt, pyF1 sw.fam, ← sw.fam.tgt1]; exact h2

theorem segs0 {e e' : Nat × Nat} (he : Seg G0 e) (he' : Seg G0 e') (hne : e ≠ e') {y : F.K}
    (ho : Open G0 e y) (ho' : Open G0 e' y) : X G0 e y ≠ X G0 e' y := by
  rw [← XF0 sw, ← XF0 sw]
  exact (sw.fam.valid _ in0).segs e e' ((segF sw.fam _ e).2 he) ((segF sw.fam _ e').2 he') hne y (openF0 sw ho) (openF0 sw ho')

theorem segs1 {e e' : Nat × Nat} (he : Seg G0 e) (he' : Seg G0 e') (hne : e ≠ e') {y : F.K}
    (ho : Open G1 e y) (ho' : Open G1 e' y) : X G1 e y ≠ X G1 e' y := by
  rw [← XF1 sw, ← XF1 sw]
  exact (sw.fam.valid _ in1).segs e e' ((segF sw.fam _ e).2 he) ((segF sw.fam _ e').2 he') hne y (openF1 sw ho) (openF1 sw ho')

/-! ## before and after the meeting -/

theorem pq_before {ts u : F.K} (hmt : (Fm ts).py P = (Fm ts).py Q) (h1 : F.lt u F.R.one) :
    F.lt ((Fm (F.R.mul u ts)).py P) ((Fm (F.R.mul u ts)).py Q) := by
  rw [sw.fam.py, sw.fam.py, lin_comp, lin_comp]
  have hm : lin F (G0.py P) (G1.py P) ts = lin F (G0.py Q) (G1.py Q) ts := by rw [← sw.fam.py, ← sw.fam.py]; exact hmt
  rw [hm]
  apply pos_sub F
  rw [show sub F.R (lin F (G0.py Q) (lin F (G0.py Q) (G1.py Q) ts) u) (lin F (G0.py P) (lin F (G0.py Q) (G1.py Q) ts) u) =
    F.R.mul (sub F.R F.R.one u) (sub F.R (G0.py Q) (G0.py P)) by unfold lin; lib_ring]
  exact F.mul_pos _ _ (sub_pos F h1) (sub_pos F sw.lo0)

theorem qp_after {ts u : F.K} (hmt : (Fm ts).py P = (Fm ts).py Q) (h0 : F.lt F.R.zero u) :
    F.lt ((Fm (subT ts F.R.one u)).py Q) ((Fm (subT ts F.R.one u)).py P) := by
  rw [sw.fam.py, sw.fam.py, lin_sub, lin_sub, lin1, lin1]
  have hm : lin F (G0.py P) (G1.py P) ts = lin F (G0.py Q) (G1.py Q) ts := by rw [← sw.fam.py, ← sw.fam.py]; exact hmt
  rw [hm]
  apply pos_sub F
  rw [show sub F.R (lin F (lin F (G0.py Q) (G1.py Q) ts) (G1.py P) u) (lin F (lin F (G0.py Q) (G1.py Q) ts) (G1.py Q) u) =
    F.R.mul u (sub F.R (G1.py P) (G1.py Q)) by unfold lin; lib_ring]
  exact F.mul_pos _ _ h0 (sub_pos F sw.hi1)

theorem xpq {ts : F.K} (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) (hmt : (Fm ts).py P = (Fm ts).py Q) :
    F.lt (xr G0 P) (G0.px Q) ∨ F.lt (xr G0 Q) (G0.px P) := by
  have := (sw.fam.valid ts (in_open t0 t1)).pts P Q (by rw [sw.fam.nn]; exact sw.hP) (by rw [sw.fam.nn]; exact sw.hQ) sw.ne hmt
  rw [sw.fam.px, xrF sw.fam, xrF sw.fam] at this; exact this

end U


end TP

end Found

#print axioms Found.TP.same_side
#print axioms Found.TP.same_order
#print axioms Found.TP.pass_sides
#print axioms Found.TP.pass_orders
#print axioms Found.TP.pq_before
#print axioms Found.TP.qp_after
#print axioms Found.TP.xpq
#print axioms Found.TP.mul_in
#print axioms Found.TP.after_in
#print axioms Found.TP.openFt
#print axioms Found.TP.pass_open
#print axioms Found.TP.meet_X
#print axioms Found.TP.XF0
#print axioms Found.TP.XF1
#print axioms Found.TP.openF0
#print axioms Found.TP.openF1
#print axioms Found.TP.segs0
#print axioms Found.TP.segs1
