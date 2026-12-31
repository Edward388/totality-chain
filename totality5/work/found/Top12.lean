/-
  T193 (topological), part 12. found/Top12 — the orders across the blocks
  of the swapping boxes' layers (case: P below and on the left at the
  meeting), at a fixed time along the slab of heights between P and Q:
  before, at P's height M < inputs of Q < Y, at Q's height
  X < outputs of P < M; after, at Q's height X < inputs of P < M, at P's
  height M < outputs of Q < Y.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top11

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

section X

variable {G0 G1 : Drw F S} {Fm : F.K → Drw F S} {P Q : Nat} (sw : Swap G0 G1 Fm P Q) {ts : F.K}
  (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) (hmt : (Fm ts).py P = (Fm ts).py Q)
include sw t0 t1 hmt

omit t0 t1 hmt in
theorem xhi0 {e : Nat × Nat} (hs : Seg G0 e) : X G0 e (G0.py (hiN G0 e)) = xt G0 e :=
  X_hi G0 e (fun h => F.irr _ (by have := prog0 sw e hs; rw [h] at this; exact this))

omit t0 t1 hmt in
theorem xt1 (e : Nat × Nat) : xt G1 e = xt G0 e := by unfold xt hiN; rw [sw.fam.px1, sw.fam.ix1, sw.fam.tgt1]

omit t0 t1 hmt in
theorem xs1 (e : Nat × Nat) : xs G1 e = xs G0 e := by unfold xs; rw [sw.fam.px1, sw.fam.ox1]

omit t0 t1 hmt in
theorem xhi1 {e : Nat × Nat} (hs : Seg G0 e) : X G1 e (G1.py (hiN G1 e)) = xt G0 e := by
  rw [← xt1 sw]
  exact X_hi G1 e (fun h => F.irr _ (by have := prog1 sw e hs; rw [h] at this; exact this))

theorem c1 {m q : Nat × Nat} (hm : CM G0 G1 P Q ts m) (hq : InN G0 Q q) :
    F.lt (X G0 m (G0.py P)) (X G0 q (G0.py P)) := by
  have hp := hm.1
  have hqo := ((atP0 sw q).2 (.inl hq)).2
  have hne : m ≠ q := fun e => hp.2.2.2.2.1 (by rw [e]; exact hq.2)
  refine slab_lt (b := G0.py Q) (fun u h0 h1 => segs0 sw hp.1 hq.1 hne ?_ ?_) ?_
  · have li := lin_in sw.lo0 h0 h1
    exact ⟨lt_of_lt_of_le F hp.2.2.2.2.2.1 li.1, F.trans _ _ _ li.2 hp.2.2.2.2.2.2⟩
  · have li := lin_in sw.lo0 h0 h1
    exact ⟨lt_of_lt_of_le F hqo.1 li.1, by rw [hq.2]; exact li.2⟩
  · have e1 := xhi0 sw hq.1
    rw [hq.2] at e1
    rw [e1]
    have vin := xt_in0 sw.fam hq.1; rw [hq.2] at vin
    exact lt_of_lt_of_le F ((sQ0 sw t0 t1 hmt hp).1.2 hm.2.2) vin.1

theorem c2 {q y : Nat × Nat} (hq : InN G0 Q q) (hy : CY G0 G1 P Q ts y) :
    F.lt (X G0 q (G0.py P)) (X G0 y (G0.py P)) := by
  have hp := hy.1
  have hqo := ((atP0 sw q).2 (.inl hq)).2
  have hne : q ≠ y := fun e => hp.2.2.2.2.1 (by rw [← e]; exact hq.2)
  refine slab_lt (b := G0.py Q) (fun u h0 h1 => segs0 sw hq.1 hp.1 hne ?_ ?_) ?_
  · have li := lin_in sw.lo0 h0 h1
    exact ⟨lt_of_lt_of_le F hqo.1 li.1, by rw [hq.2]; exact li.2⟩
  · have li := lin_in sw.lo0 h0 h1
    exact ⟨lt_of_lt_of_le F hp.2.2.2.2.2.1 li.1, F.trans _ _ _ li.2 hp.2.2.2.2.2.2⟩
  · have e1 := xhi0 sw hq.1
    rw [hq.2] at e1
    rw [e1]
    have vin := xt_in0 sw.fam hq.1; rw [hq.2] at vin
    exact lt_of_le_of_lt F vin.2 ((sQ0 sw t0 t1 hmt hp).2.2 hy.2)

omit hmt in
theorem c3 {x o : Nat × Nat} (hx : CX G0 G1 P Q ts x) (ho : OutN G0 P o) :
    F.lt (X G0 x (G0.py Q)) (X G0 o (G0.py Q)) := by
  have hp := hx.1
  have hoo := ((atQ0 sw o).2 (.inl ho)).2
  have hne : x ≠ o := fun e => hp.2.1 (by rw [e]; exact ho.2)
  refine slab_lt (b := G0.py P) (fun u h0 h1 => segs0 sw hp.1 ho.1 hne ?_ ?_) ?_
  · have li := lin_in' sw.lo0 h0 h1
    exact ⟨F.trans _ _ _ hp.2.2.2.2.2.1 li.1, lt_of_le_of_lt F li.2 hp.2.2.2.2.2.2⟩
  · have li := lin_in' sw.lo0 h0 h1
    exact ⟨by rw [ho.2]; exact li.1, lt_of_le_of_lt F li.2 hoo.2⟩
  · have e1 := X_lo G0 o
    rw [ho.2] at e1
    rw [e1]
    have vin := xs_in0 sw.fam ho.1; rw [ho.2] at vin
    exact lt_of_lt_of_le F ((sP0 sw t0 t1 hp).1.2 hx.2) vin.1

omit hmt in
theorem c4 {o m : Nat × Nat} (ho : OutN G0 P o) (hm : CM G0 G1 P Q ts m) :
    F.lt (X G0 o (G0.py Q)) (X G0 m (G0.py Q)) := by
  have hp := hm.1
  have hoo := ((atQ0 sw o).2 (.inl ho)).2
  have hne : o ≠ m := fun e => hp.2.1 (by rw [← e]; exact ho.2)
  refine slab_lt (b := G0.py P) (fun u h0 h1 => segs0 sw ho.1 hp.1 hne ?_ ?_) ?_
  · have li := lin_in' sw.lo0 h0 h1
    exact ⟨by rw [ho.2]; exact li.1, lt_of_le_of_lt F li.2 hoo.2⟩
  · have li := lin_in' sw.lo0 h0 h1
    exact ⟨F.trans _ _ _ hp.2.2.2.2.2.1 li.1, lt_of_le_of_lt F li.2 hp.2.2.2.2.2.2⟩
  · have e1 := X_lo G0 o
    rw [ho.2] at e1
    rw [e1]
    have vin := xs_in0 sw.fam ho.1; rw [ho.2] at vin
    exact lt_of_le_of_lt F vin.2 ((sP0 sw t0 t1 hp).2.2 hm.2.1)

omit hmt in
theorem c5 {x i : Nat × Nat} (hx : CX G0 G1 P Q ts x) (hi : InN G1 P i) :
    F.lt (X G1 x (G1.py Q)) (X G1 i (G1.py Q)) := by
  have hp := hx.1
  have hio := ((atQ1 sw i).2 (.inl hi)).2
  have hs := (seg1' sw i).1 hi.1
  have hne : x ≠ i := fun e => hp.2.2.2.1 (by rw [e, ← hiN1 sw]; exact hi.2)
  have pa := pass1 sw hp
  refine slab_lt (b := G1.py P) (fun u h0 h1 => segs1 sw hp.1 hs hne ?_ ?_) ?_
  · have li := lin_in sw.hi1 h0 h1
    exact ⟨lt_of_lt_of_le F pa.1 li.1, F.trans _ _ _ li.2 pa.2⟩
  · have li := lin_in sw.hi1 h0 h1
    exact ⟨lt_of_lt_of_le F hio.1 li.1, by rw [hi.2]; exact li.2⟩
  · have e1 := xhi1 sw hs
    rw [hi.2] at e1
    rw [e1]
    have vin := xt_in0 sw.fam hs; rw [← hiN1 sw, hi.2] at vin
    exact lt_of_lt_of_le F ((sP1 sw t0 t1 hp).1.2 hx.2) vin.1

omit hmt in
theorem c6 {i m : Nat × Nat} (hi : InN G1 P i) (hm : CM G0 G1 P Q ts m) :
    F.lt (X G1 i (G1.py Q)) (X G1 m (G1.py Q)) := by
  have hp := hm.1
  have hio := ((atQ1 sw i).2 (.inl hi)).2
  have hs := (seg1' sw i).1 hi.1
  have hne : i ≠ m := fun e => hp.2.2.2.1 (by rw [← e, ← hiN1 sw]; exact hi.2)
  have pa := pass1 sw hp
  refine slab_lt (b := G1.py P) (fun u h0 h1 => segs1 sw hs hp.1 hne ?_ ?_) ?_
  · have li := lin_in sw.hi1 h0 h1
    exact ⟨lt_of_lt_of_le F hio.1 li.1, by rw [hi.2]; exact li.2⟩
  · have li := lin_in sw.hi1 h0 h1
    exact ⟨lt_of_lt_of_le F pa.1 li.1, F.trans _ _ _ li.2 pa.2⟩
  · have e1 := xhi1 sw hs
    rw [hi.2] at e1
    rw [e1]
    have vin := xt_in0 sw.fam hs; rw [← hiN1 sw, hi.2] at vin
    exact lt_of_le_of_lt F vin.2 ((sP1 sw t0 t1 hp).2.2 hm.2.1)

theorem c7 {m o : Nat × Nat} (hm : CM G0 G1 P Q ts m) (ho : OutN G1 Q o) :
    F.lt (X G1 m (G1.py P)) (X G1 o (G1.py P)) := by
  have hp := hm.1
  have hoo := ((atP1 sw o).2 (.inl ho)).2
  have hs := (seg1' sw o).1 ho.1
  have hne : m ≠ o := fun e => hp.2.2.1 (by rw [e]; exact ho.2)
  have pa := pass1 sw hp
  refine slab_lt (b := G1.py Q) (fun u h0 h1 => segs1 sw hp.1 hs hne ?_ ?_) ?_
  · have li := lin_in' sw.hi1 h0 h1
    exact ⟨F.trans _ _ _ pa.1 li.1, lt_of_le_of_lt F li.2 pa.2⟩
  · have li := lin_in' sw.hi1 h0 h1
    exact ⟨by rw [ho.2]; exact li.1, lt_of_le_of_lt F li.2 hoo.2⟩
  · have e1 := X_lo G1 o
    rw [ho.2, xs1 sw] at e1
    rw [e1]
    have vin := xs_in0 sw.fam hs; rw [ho.2] at vin
    exact lt_of_lt_of_le F ((sQ1 sw t0 t1 hmt hp).1.2 hm.2.2) vin.1

theorem c8 {o y : Nat × Nat} (ho : OutN G1 Q o) (hy : CY G0 G1 P Q ts y) :
    F.lt (X G1 o (G1.py P)) (X G1 y (G1.py P)) := by
  have hp := hy.1
  have hoo := ((atP1 sw o).2 (.inl ho)).2
  have hs := (seg1' sw o).1 ho.1
  have hne : o ≠ y := fun e => hp.2.2.1 (by rw [← e]; exact ho.2)
  have pa := pass1 sw hp
  refine slab_lt (b := G1.py Q) (fun u h0 h1 => segs1 sw hs hp.1 hne ?_ ?_) ?_
  · have li := lin_in' sw.hi1 h0 h1
    exact ⟨by rw [ho.2]; exact li.1, lt_of_le_of_lt F li.2 hoo.2⟩
  · have li := lin_in' sw.hi1 h0 h1
    exact ⟨F.trans _ _ _ pa.1 li.1, lt_of_le_of_lt F li.2 pa.2⟩
  · have e1 := X_lo G1 o
    rw [ho.2, xs1 sw] at e1
    rw [e1]
    have vin := xs_in0 sw.fam hs; rw [ho.2] at vin
    exact lt_of_le_of_lt F vin.2 ((sQ1 sw t0 t1 hmt hp).2.2 hy.2)

end X

end TP

end Found

#print axioms Found.TP.c1
#print axioms Found.TP.c2
#print axioms Found.TP.c3
#print axioms Found.TP.c4
#print axioms Found.TP.c5
#print axioms Found.TP.c6
#print axioms Found.TP.c7
#print axioms Found.TP.c8
#print axioms Found.TP.xhi0
#print axioms Found.TP.xt1
#print axioms Found.TP.xs1
#print axioms Found.TP.xhi1
