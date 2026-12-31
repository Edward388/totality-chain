/-
  T193 (topological), part 9. found/Top9 — the inputs and outputs of the
  swapping boxes: at the start the inputs of Q lie on the side of Q's
  position at P's height and the outputs of P on the side of P's position
  at Q's height (they reach those positions at the meeting time without
  ever touching the other box); symmetrically at the end. Orders along a
  slab of heights at a fixed time.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top8

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

theorem lin_in {a b u : F.K} (hab : F.lt a b) (h0 : le F F.R.zero u) (h1 : F.lt u F.R.one) :
    le F a (lin F a b u) ∧ F.lt (lin F a b u) b := by
  have d := sub_pos F hab
  refine ⟨h0.elim (fun hp => .inl (pos_sub F (by
      rw [show sub F.R (lin F a b u) a = F.R.mul u (sub F.R b a) by unfold lin; lib_ring]
      exact F.mul_pos _ _ hp d))) (fun e => .inr (by rw [← e]; unfold lin; lib_ring)), pos_sub F ?_⟩
  rw [show sub F.R b (lin F a b u) = F.R.mul (sub F.R F.R.one u) (sub F.R b a) by unfold lin; lib_ring]
  exact F.mul_pos _ _ (sub_pos F h1) d

theorem lin_in' {a b u : F.K} (hab : F.lt b a) (h0 : le F F.R.zero u) (h1 : F.lt u F.R.one) :
    F.lt b (lin F a b u) ∧ le F (lin F a b u) a := by
  have d := sub_pos F hab
  refine ⟨pos_sub F ?_, h0.elim (fun hp => .inl (pos_sub F (by
      rw [show sub F.R a (lin F a b u) = F.R.mul u (sub F.R a b) by unfold lin; lib_ring]
      exact F.mul_pos _ _ hp d))) (fun e => .inr (by rw [← e]; unfold lin; lib_ring))⟩
  rw [show sub F.R (lin F a b u) b = F.R.mul (sub F.R F.R.one u) (sub F.R a b) by unfold lin; lib_ring]
  exact F.mul_pos _ _ (sub_pos F h1) d

theorem hiF {G0 G1 : Drw F S} {Fm : F.K → Drw F S} (h : LinFam G0 G1 Fm) (t : F.K) (e : Nat × Nat) :
    hiN (Fm t) e = hiN G0 e := by unfold hiN; rw [h.tgt]

theorem xsF {G0 G1 : Drw F S} {Fm : F.K → Drw F S} (h : LinFam G0 G1 Fm) (t : F.K) (e : Nat × Nat) :
    xs (Fm t) e = xs G0 e := by unfold xs; rw [h.px, h.ox]

theorem xtF {G0 G1 : Drw F S} {Fm : F.K → Drw F S} (h : LinFam G0 G1 Fm) (t : F.K) (e : Nat × Nat) :
    xt (Fm t) e = xt G0 e := by unfold xt hiN; rw [h.px, h.ix, h.tgt]

theorem xs_in0 {G0 G1 : Drw F S} {Fm : F.K → Drw F S} (h : LinFam G0 G1 Fm) {e : Nat × Nat} (he : Seg G0 e) :
    le F (G0.px e.1) (xs G0 e) ∧ le F (xs G0 e) (xr G0 e.1) := by
  have := xs_in (h.valid F.R.zero in0) ((segF h _ e).2 he)
  rw [xsF h, h.px, xrF h] at this; exact this

theorem xt_in0 {G0 G1 : Drw F S} {Fm : F.K → Drw F S} (h : LinFam G0 G1 Fm) {e : Nat × Nat} (he : Seg G0 e) :
    le F (G0.px (hiN G0 e)) (xt G0 e) ∧ le F (xt G0 e) (xr G0 (hiN G0 e)) := by
  have := xt_in (h.valid F.R.zero in0) ((segF h _ e).2 he)
  rw [xtF h, h.px, xrF h, hiF h] at this; exact this

/-- the two sides with respect to a bar persist when the bar is never met -/
theorem bar_side {a b c d : F.K} (hz : ∀ u, In01 F u → F.lt (lin F a b u) c ∨ F.lt d (lin F a b u)) (hcd : le F c d) :
    (F.lt a c ↔ F.lt b c) ∧ (F.lt d a ↔ F.lt d b) := by
  have s1 := same_side (fun u hu => (out_ne hcd (hz u hu)).1) F.R.one in1
  have s2 := same_side (fun u hu => (out_ne hcd (hz u hu)).2) F.R.one in1
  rw [lin1] at s1 s2
  exact ⟨s1.1, s2.2⟩

section V

variable {G0 G1 : Drw F S} {Fm : F.K → Drw F S} {P Q : Nat} (sw : Swap G0 G1 Fm P Q)
  {ts : F.K} (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) (hmt : (Fm ts).py P = (Fm ts).py Q)

include sw t0 t1 hmt

theorem bars : F.lt (xr G0 P) (G0.px Q) ∨ F.lt (xr G0 Q) (G0.px P) := xpq sw t0 t1 hmt
theorem bars' : F.lt (xr G0 Q) (G0.px P) ∨ F.lt (xr G0 P) (G0.px Q) := (xpq sw t0 t1 hmt).symm

omit t0 t1 hmt in
theorem nodesF {t : F.K} (ht : In01 F t) {e : Nat × Nat} (hs : Seg G0 e) {k : Nat} (hk : k < G0.nn)
    (ho : Open (Fm t) e ((Fm t).py k)) :
    F.lt (lin F (X G0 e (G0.py k)) (X G1 e (G1.py k)) t) (G0.px k) ∨ F.lt (xr G0 k) (lin F (X G0 e (G0.py k)) (X G1 e (G1.py k)) t) := by
  have := (sw.fam.valid t ht).nodes e k ((segF sw.fam t e).2 hs) (by rw [sw.fam.nn]; exact hk) ho
  rw [sw.fam.X t e k hs, sw.fam.px, xrF sw.fam] at this; exact this

omit t0 t1 hmt in
theorem pxleP : le F (G0.px P) (xr G0 P) := pxle sw.fam P sw.hP
omit t0 t1 hmt in
theorem pxleQ : le F (G0.px Q) (xr G0 Q) := pxle sw.fam Q sw.hQ

/-- inputs of Q at P's height, at the start -/
theorem inQ_side {e : Nat × Nat} (he : InN G0 Q e) :
    (F.lt (X G0 e (G0.py P)) (G0.px P) ↔ F.lt (xt G0 e) (G0.px P)) ∧
    (F.lt (xr G0 P) (X G0 e (G0.py P)) ↔ F.lt (xr G0 P) (xt G0 e)) := by
  have hs := he.1
  have hlo : F.lt (G0.py e.1) (G0.py P) := ((atP0 sw e).2 (.inl he)).2.1
  have pr := prog0 sw e hs
  have lQ : e.1 ≠ Q := fun h' => F.irr _ (by rw [he.2, h'] at pr; exact pr)
  have lP : e.1 ≠ P := fun h' => (no_PQ sw hs).1 ⟨h', he.2⟩
  have vstar : lin F (X G0 e (G0.py P)) (X G1 e (G1.py P)) ts = xt G0 e := by
    rw [← sw.fam.X ts e P hs, hmt]
    have hne : (Fm ts).py (hiN (Fm ts) e) ≠ (Fm ts).py e.1 := by
      have := (sw.fam.valid ts (in_open t0 t1)).prog e ((segF sw.fam ts e).2 hs)
      exact fun h' => F.irr _ (by rw [h'] at this; exact this)
    have := X_hi (Fm ts) e hne
    rw [hiF sw.fam, he.2, xtF sw.fam] at this
    exact this
  have vin := xt_in0 sw.fam hs
  rw [he.2] at vin
  have hz : ∀ u, In01 F u → F.lt (lin F (X G0 e (G0.py P)) (lin F (X G0 e (G0.py P)) (X G1 e (G1.py P)) ts) u) (G0.px P) ∨
      F.lt (xr G0 P) (lin F (X G0 e (G0.py P)) (lin F (X G0 e (G0.py P)) (X G1 e (G1.py P)) ts) u) := by
    intro u hu
    match hu.2 with
    | .inr e1 => rw [vstar, e1, lin1]; exact off_bar vin.1 vin.2 (bars sw t0 t1 hmt)
    | .inl u1 =>
      rw [← lin_comp]
      have ht := mul_in t0 t1 hu.1 u1
      exact nodesF sw ht hs sw.hP (openFt sw _ ((keepP sw hs.1 lP lQ).1 hlo _ ht) (by rw [he.2]; exact pq_before sw hmt u1))
  have ss := bar_side hz (pxleP sw)
  rw [vstar] at ss
  exact ss

/-- outputs of P at Q's height, at the start -/
theorem outP_side {e : Nat × Nat} (he : OutN G0 P e) :
    (F.lt (X G0 e (G0.py Q)) (G0.px Q) ↔ F.lt (xs G0 e) (G0.px Q)) ∧
    (F.lt (xr G0 Q) (X G0 e (G0.py Q)) ↔ F.lt (xr G0 Q) (xs G0 e)) := by
  have hs := he.1
  have hhi : F.lt (G0.py Q) (G0.py (hiN G0 e)) := ((atQ0 sw e).2 (.inl he)).2.2
  have hh := hi_lt sw e hs
  have pr := prog0 sw e hs
  have hP' : hiN G0 e ≠ P := fun h' => F.irr _ (by rw [he.2, h'] at pr; exact pr)
  have hQ' : hiN G0 e ≠ Q := fun h' => (no_PQ sw hs).1 ⟨he.2, h'⟩
  have vstar : lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) ts = xs G0 e := by
    rw [← sw.fam.X ts e Q hs, ← hmt, ← he.2, X_lo, xsF sw.fam]
  have vin := xs_in0 sw.fam hs
  rw [he.2] at vin
  have hz : ∀ u, In01 F u → F.lt (lin F (X G0 e (G0.py Q)) (lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) ts) u) (G0.px Q) ∨
      F.lt (xr G0 Q) (lin F (X G0 e (G0.py Q)) (lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) ts) u) := by
    intro u hu
    match hu.2 with
    | .inr e1 => rw [vstar, e1, lin1]; exact off_bar vin.1 vin.2 (bars' sw t0 t1 hmt)
    | .inl u1 =>
      rw [← lin_comp]
      have ht := mul_in t0 t1 hu.1 u1
      exact nodesF sw ht hs sw.hQ (openFt sw _ (by rw [he.2]; exact pq_before sw hmt u1) ((keepQ sw hh hP' hQ').2 hhi _ ht))
  have ss := bar_side hz (pxleQ sw)
  rw [vstar] at ss
  exact ss

/-- inputs of P at Q's height, at the end -/
theorem inP_side1 {e : Nat × Nat} (he : InN G1 P e) :
    (F.lt (X G1 e (G1.py Q)) (G0.px Q) ↔ F.lt (xt G0 e) (G0.px Q)) ∧
    (F.lt (xr G0 Q) (X G1 e (G1.py Q)) ↔ F.lt (xr G0 Q) (xt G0 e)) := by
  have hs := (seg1' sw e).1 he.1
  have hP0 : hiN G0 e = P := by rw [← hiN1 sw]; exact he.2
  have hlo1 : F.lt (G1.py e.1) (G1.py Q) := ((atQ1 sw e).2 (.inl he)).2.1
  have pr := prog0 sw e hs
  have lP : e.1 ≠ P := fun h' => F.irr _ (by rw [hP0, h'] at pr; exact pr)
  have lQ : e.1 ≠ Q := fun h' => (no_PQ sw hs).2 ⟨h', hP0⟩
  have hlo : F.lt (G0.py e.1) (G0.py Q) := (keepQ1 sw hs.1 lP lQ).1 hlo1
  have vstar : lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) ts = xt G0 e := by
    rw [← sw.fam.X ts e Q hs, ← hmt]
    have hne : (Fm ts).py (hiN (Fm ts) e) ≠ (Fm ts).py e.1 := by
      have := (sw.fam.valid ts (in_open t0 t1)).prog e ((segF sw.fam ts e).2 hs)
      exact fun h' => F.irr _ (by rw [h'] at this; exact this)
    have := X_hi (Fm ts) e hne
    rw [hiF sw.fam, hP0, xtF sw.fam] at this
    exact this
  have vin := xt_in0 sw.fam hs
  rw [hP0] at vin
  have hz : ∀ u, In01 F u → F.lt (lin F (lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) ts) (X G1 e (G1.py Q)) u) (G0.px Q) ∨
      F.lt (xr G0 Q) (lin F (lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) ts) (X G1 e (G1.py Q)) u) := by
    intro u hu
    match hu.1 with
    | .inr e0 => rw [vstar, ← e0, lin0]; exact off_bar vin.1 vin.2 (bars' sw t0 t1 hmt)
    | .inl u0 =>
      have eq : lin F (lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) ts) (X G1 e (G1.py Q)) u =
          lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) (subT ts F.R.one u) := by rw [lin_sub, lin1]
      rw [eq]
      have ht := after_in t0 t1 u0 hu.2
      exact nodesF sw ht hs sw.hQ (openFt sw _ ((keepQ sw hs.1 lP lQ).1 hlo _ ht) (by rw [hP0]; exact qp_after sw hmt u0))
  have ss := bar_side hz (pxleQ sw)
  rw [vstar] at ss
  exact ⟨ss.1.symm, ss.2.symm⟩

/-- outputs of Q at P's height, at the end -/
theorem outQ_side1 {e : Nat × Nat} (he : OutN G1 Q e) :
    (F.lt (X G1 e (G1.py P)) (G0.px P) ↔ F.lt (xs G0 e) (G0.px P)) ∧
    (F.lt (xr G0 P) (X G1 e (G1.py P)) ↔ F.lt (xr G0 P) (xs G0 e)) := by
  have hs := (seg1' sw e).1 he.1
  have hhi1 : F.lt (G1.py P) (G1.py (hiN G1 e)) := ((atP1 sw e).2 (.inl he)).2.2
  have hh := hi_lt sw e hs
  have pr := prog0 sw e hs
  have hQ' : hiN G0 e ≠ Q := fun h' => F.irr _ (by rw [he.2, h'] at pr; exact pr)
  have hP' : hiN G0 e ≠ P := fun h' => (no_PQ sw hs).2 ⟨he.2, h'⟩
  rw [hiN1 sw] at hhi1
  have hhi : F.lt (G0.py P) (G0.py (hiN G0 e)) := (keepP1 sw hh hP' hQ').2 hhi1
  have vstar : lin F (X G0 e (G0.py P)) (X G1 e (G1.py P)) ts = xs G0 e := by
    rw [← sw.fam.X ts e P hs, hmt, ← he.2, X_lo, xsF sw.fam]
  have vin := xs_in0 sw.fam hs
  rw [he.2] at vin
  have hz : ∀ u, In01 F u → F.lt (lin F (lin F (X G0 e (G0.py P)) (X G1 e (G1.py P)) ts) (X G1 e (G1.py P)) u) (G0.px P) ∨
      F.lt (xr G0 P) (lin F (lin F (X G0 e (G0.py P)) (X G1 e (G1.py P)) ts) (X G1 e (G1.py P)) u) := by
    intro u hu
    match hu.1 with
    | .inr e0 => rw [vstar, ← e0, lin0]; exact off_bar vin.1 vin.2 (bars sw t0 t1 hmt)
    | .inl u0 =>
      have eq : lin F (lin F (X G0 e (G0.py P)) (X G1 e (G1.py P)) ts) (X G1 e (G1.py P)) u =
          lin F (X G0 e (G0.py P)) (X G1 e (G1.py P)) (subT ts F.R.one u) := by rw [lin_sub, lin1]
      rw [eq]
      have ht := after_in t0 t1 u0 hu.2
      exact nodesF sw ht hs sw.hP (openFt sw _ (by rw [he.2]; exact qp_after sw hmt u0) ((keepP sw hh hP' hQ').2 hhi _ ht))
  have ss := bar_side hz (pxleP sw)
  rw [vstar] at ss
  exact ⟨ss.1.symm, ss.2.symm⟩

end V

end TP

end Found

#print axioms Found.TP.lin_in
#print axioms Found.TP.bar_side
#print axioms Found.TP.inQ_side
#print axioms Found.TP.outP_side
#print axioms Found.TP.inP_side1
#print axioms Found.TP.outQ_side1
#print axioms Found.TP.lin_in'
#print axioms Found.TP.hiF
#print axioms Found.TP.xsF
#print axioms Found.TP.xtF
#print axioms Found.TP.xs_in0
#print axioms Found.TP.xt_in0
#print axioms Found.TP.bars
#print axioms Found.TP.bars'
#print axioms Found.TP.nodesF
#print axioms Found.TP.pxleP
#print axioms Found.TP.pxleQ
