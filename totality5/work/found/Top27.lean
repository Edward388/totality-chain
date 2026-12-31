/-
  T193 (topological), part 27. found/Top27 — moving one node Q straight
  down in a drawing whose segments are all vertical. If the drawings at
  both ends are valid, every node passed on the way (strictly between the
  two heights) has its bar apart from Q's bar, and no segment away from Q
  lies with both ends inside the swept heights, then every intermediate
  drawing is valid: a segment's open heights only grow or only shrink
  along the way, so whatever meets at an intermediate time already meets
  at one of the ends.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top26

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-- the drawing at time t of the vertical motion from G0 to G1 -/
def vfam (G0 G1 : Drw F S) (t : F.K) : Drw F S :=
  { G0 with py := fun k => lin F (G0.py k) (G1.py k) t }

structure VM1 (G0 G1 : Drw F S) (Q : Nat) : Prop where
  nn : G1.nn = G0.nn
  kind : G1.kind = G0.kind
  px : G1.px = G0.px
  tgt : G1.tgt = G0.tgt
  src : G1.src = G0.src
  wd : G1.wd = G0.wd
  ox : G1.ox = G0.ox
  ix : G1.ix = G0.ix
  pyo : ∀ k, k ≠ Q → G1.py k = G0.py k
  down : F.lt (G1.py Q) (G0.py Q)
  vert : ∀ e, Seg G0 e → xs G0 e = xt G0 e
  v0 : Valid G0
  v1 : Valid G1
  trap : ∀ e, Seg G0 e → e.1 ≠ Q → hiN G0 e ≠ Q → le F (G1.py Q) (G0.py e.1) → le F (G0.py (hiN G0 e)) (G0.py Q) → False
  pts : ∀ k, k < G0.nn → k ≠ Q → F.lt (G1.py Q) (G0.py k) → F.lt (G0.py k) (G0.py Q) →
    F.lt (xr G0 Q) (G0.px k) ∨ F.lt (xr G0 k) (G0.px Q)

theorem X_vert {G : Drw F S} {e : Nat × Nat} (hv : xs G e = xt G e) (y : F.K) : X G e y = xs G e := by
  unfold X; rw [← hv]; lib_ring

theorem lin_between {a b t : F.K} (hab : F.lt b a) (ht : In01 F t) : le F b (lin F a b t) ∧ le F (lin F a b t) a := by
  have li := lin_in' hab ht.1
  match ht.2 with
  | .inl t1 => exact ⟨.inl (li t1).1, (li t1).2⟩
  | .inr e => rw [e, lin1]; exact ⟨.inr rfl, .inl hab⟩

section V

variable {G0 G1 : Drw F S} {Q : Nat} (h : VM1 G0 G1 Q) {t : F.K} (ht : In01 F t)
include h

theorem xsV (e : Nat × Nat) : xs G1 e = xs G0 e := by unfold xs; rw [h.px, h.ox]
theorem xtV (e : Nat × Nat) : xt G1 e = xt G0 e := by unfold xt hiN; rw [h.px, h.ix, h.tgt]
theorem xrV (k : Nat) : xr G1 k = xr G0 k := by unfold xr; rw [h.px, h.wd]
theorem segV (e : Nat × Nat) : Seg G1 e ↔ Seg G0 e := by unfold Seg; rw [h.nn, h.kind]
theorem hiV (e : Nat × Nat) : hiN G1 e = hiN G0 e := by unfold hiN; rw [h.tgt]

theorem Xt {e : Nat × Nat} (he : Seg G0 e) (y : F.K) : X (vfam G0 G1 t) e y = xs G0 e :=
  X_vert (G := vfam G0 G1 t) (h.vert e he) y

theorem X1 {e : Nat × Nat} (he : Seg G0 e) (y : F.K) : X G1 e y = xs G0 e := by
  rw [X_vert (by rw [xsV h, xtV h]; exact h.vert e he), xsV h]

theorem X0 {e : Nat × Nat} (he : Seg G0 e) (y : F.K) : X G0 e y = xs G0 e := X_vert (h.vert e he) y

theorem pyt_ne {k : Nat} (hk : k ≠ Q) : (vfam G0 G1 t).py k = G0.py k := by
  show lin F _ _ t = _; rw [h.pyo k hk]; unfold lin; lib_ring

omit h in
theorem pyt_Q : (vfam G0 G1 t).py Q = lin F (G0.py Q) (G1.py Q) t := rfl

include ht

theorem HQ : le F (G1.py Q) (lin F (G0.py Q) (G1.py Q) t) ∧ le F (lin F (G0.py Q) (G1.py Q) t) (G0.py Q) :=
  lin_between h.down ht

omit ht in
theorem no_loop {e : Nat × Nat} (he : Seg G0 e) : e.1 ≠ hiN G0 e := fun e2 => by
  have := h.v0.prog e he; rw [← e2] at this; exact F.irr _ this

/-- open heights at time t are open at time 0 or time 1, consistently for two segments -/
theorem open_end {e : Nat × Nat} (he : Seg G0 e) {y : F.K} (ho : Open (vfam G0 G1 t) e y) :
    (e.1 = Q ∧ Open G1 e y) ∨ (e.1 ≠ Q ∧ Open G0 e y ∧ (hiN G0 e ≠ Q → Open G1 e y)) := by
  have HQ' := HQ h ht
  have o1 := ho.1; have o2 := ho.2
  match Nat.decEq e.1 Q with
  | isTrue eq =>
    have hn : hiN G0 e ≠ Q := fun e2 => no_loop h he (by rw [eq, e2])
    rw [eq, pyt_Q] at o1
    have o2' : F.lt y (G0.py (hiN G0 e)) := by
      have : (vfam G0 G1 t).py (hiN (vfam G0 G1 t) e) = G0.py (hiN G0 e) := pyt_ne h hn
      rw [this] at o2; exact o2
    refine .inl ⟨eq, by rw [eq]; exact lt_of_le_of_lt F HQ'.1 o1, ?_⟩
    rw [hiV h, h.pyo _ hn]; exact o2'
  | isFalse ne =>
    rw [pyt_ne h ne] at o1
    have hiE : hiN (vfam G0 G1 t) e = hiN G0 e := rfl
    rw [hiE] at o2
    refine .inr ⟨ne, ⟨o1, ?_⟩, fun hn => ⟨by rw [h.pyo _ ne]; exact o1, ?_⟩⟩
    · match Nat.decEq (hiN G0 e) Q with
      | isTrue e2 => rw [e2, pyt_Q] at o2; rw [e2]; exact lt_of_lt_of_le F o2 HQ'.2
      | isFalse n2 => rw [pyt_ne h n2] at o2; exact o2
    · rw [hiV h, h.pyo _ hn]; rw [pyt_ne h hn] at o2; exact o2

theorem co_open {e e' : Nat × Nat} (he : Seg G0 e) (he' : Seg G0 e') {y : F.K}
    (ho : Open (vfam G0 G1 t) e y) (ho' : Open (vfam G0 G1 t) e' y) :
    (Open G0 e y ∧ Open G0 e' y) ∨ (Open G1 e y ∧ Open G1 e' y) := by
  have HQ' := HQ h ht
  have inQ : ∀ {x : Nat × Nat}, Open (vfam G0 G1 t) x y → hiN G0 x = Q → F.lt y (lin F (G0.py Q) (G1.py Q) t) := fun {x} o e2 => by
    have o2 := o.2; have hiE : hiN (vfam G0 G1 t) x = hiN G0 x := rfl
    rw [hiE, e2] at o2; exact o2
  have outQ : ∀ {x : Nat × Nat}, Open (vfam G0 G1 t) x y → x.1 = Q → F.lt (lin F (G0.py Q) (G1.py Q) t) y := fun {x} o e2 => by
    have o1 := o.1; rw [e2] at o1; exact o1
  match open_end h ht he ho, open_end h ht he' ho' with
  | .inl ⟨q1, a1⟩, .inl ⟨_, a2⟩ => exact .inr ⟨a1, a2⟩
  | .inl ⟨q1, a1⟩, .inr ⟨n2, _, b2⟩ =>
    match Nat.decEq (hiN G0 e') Q with
    | isTrue e2 => exact absurd (inQ ho' e2) (lt_asymm F (outQ ho q1))
    | isFalse n2' => exact .inr ⟨a1, b2 n2'⟩
  | .inr ⟨n1, a1, b1⟩, .inl ⟨q2, a2⟩ =>
    match Nat.decEq (hiN G0 e) Q with
    | isTrue e2 => exact absurd (inQ ho e2) (lt_asymm F (outQ ho' q2))
    | isFalse n1' => exact .inr ⟨b1 n1', a2⟩
  | .inr ⟨_, a1, _⟩, .inr ⟨_, a2, _⟩ => exact .inl ⟨a1, a2⟩

theorem vm1_valid : Valid (vfam G0 G1 t) where
  tgtOk e he := h.v0.tgtOk e he
  srcOk m q hm hq := h.v0.srcOk m q hm hq
  prog e he := by
    have HQ' := HQ h ht
    have hiE : hiN (vfam G0 G1 t) e = hiN G0 e := rfl
    rw [hiE]
    match Nat.decEq e.1 Q, Nat.decEq (hiN G0 e) Q with
    | isTrue e1, isTrue e2 => exact absurd (e1.trans e2.symm) (no_loop h he)
    | isTrue e1, isFalse n2 =>
      show F.lt ((vfam G0 G1 t).py e.1) _
      rw [e1, pyt_Q, pyt_ne h n2]
      have := h.v0.prog e he; rw [e1] at this
      exact lt_of_le_of_lt F HQ'.2 this
    | isFalse n1, isTrue e2 =>
      rw [pyt_ne h n1, e2, pyt_Q]
      have := h.v1.prog e ((segV h e).2 he); rw [hiV h, e2, h.pyo _ n1] at this
      exact lt_of_lt_of_le F this HQ'.1
    | isFalse n1, isFalse n2 => rw [pyt_ne h n1, pyt_ne h n2]; exact h.v0.prog e he
  segs e e' he he' hne y ho ho' := by
    rw [Xt h he, Xt h he']
    match co_open h ht he he' ho ho' with
    | .inl ⟨a, b⟩ => have := h.v0.segs e e' he he' hne y a b; rw [X0 h he, X0 h he'] at this; exact this
    | .inr ⟨a, b⟩ =>
      have := h.v1.segs e e' ((segV h e).2 he) ((segV h e').2 he') hne y a b
      rw [X1 h he, X1 h he'] at this; exact this
  nodes e k he hk ho := by
    have HQ' := HQ h ht
    rw [Xt h he]
    have pxE : (vfam G0 G1 t).px k = G0.px k := rfl
    have xrE : xr (vfam G0 G1 t) k = xr G0 k := rfl
    rw [pxE, xrE]
    match Nat.decEq k Q with
    | isFalse nk =>
      rw [pyt_ne h nk] at ho
      match open_end h ht he ho with
      | .inl ⟨_, a⟩ =>
        have := h.v1.nodes e k ((segV h e).2 he) (by rw [h.nn]; exact hk) (by rw [h.pyo _ nk]; exact a)
        rw [X1 h he, h.px, xrV h] at this; exact this
      | .inr ⟨_, a, _⟩ => have := h.v0.nodes e k he hk a; rw [X0 h he] at this; exact this
    | isTrue ek =>
      subst ek
      rw [pyt_Q] at ho
      have hiE : hiN (vfam G0 G1 t) e = hiN G0 e := rfl
      have o1 := ho.1; have o2 := ho.2
      rw [hiE] at o2
      have n1 : e.1 ≠ k := fun e1 => by rw [e1, pyt_Q] at o1; exact F.irr _ o1
      have n2 : hiN G0 e ≠ k := fun e2 => by rw [e2, pyt_Q] at o2; exact F.irr _ o2
      rw [pyt_ne h n1] at o1; rw [pyt_ne h n2] at o2
      match F.tri (G0.py k) (G0.py (hiN G0 e)) with
      | .inl l =>
        have := h.v0.nodes e k he hk ⟨lt_of_lt_of_le F o1 HQ'.2, l⟩
        rw [X0 h he] at this; exact this
      | .inr hge =>
        have hle : le F (G0.py (hiN G0 e)) (G0.py k) := hge.elim (fun e2 => .inr e2.symm) .inl
        match F.tri (G0.py e.1) (G1.py k) with
        | .inl l =>
          have := h.v1.nodes e k ((segV h e).2 he) (by rw [h.nn]; exact hk)
            ⟨by rw [h.pyo _ n1]; exact l, by rw [hiV h, h.pyo _ n2]; exact lt_of_le_of_lt F HQ'.1 o2⟩
          rw [X1 h he, h.px, xrV h] at this; exact this
        | .inr hge2 =>
          exact (h.trap e he n1 n2 (hge2.elim (fun e2 => .inr e2.symm) .inl) hle).elim
  outOrd n p p' y hn hpp hp' ho ho' := by
    have s1 : Seg G0 (n, p) := ⟨hn, Nat.lt_trans hpp hp'⟩
    have s2 : Seg G0 (n, p') := ⟨hn, hp'⟩
    rw [Xt h s1, Xt h s2]
    match co_open h ht s1 s2 ho ho' with
    | .inl ⟨a, b⟩ => have := h.v0.outOrd n p p' y hn hpp hp' a b; rw [X0 h s1, X0 h s2] at this; exact this
    | .inr ⟨a, b⟩ =>
      have := h.v1.outOrd n p p' y (by rw [h.nn]; exact hn) hpp (by rw [h.kind]; exact hp') a b
      rw [X1 h s1, X1 h s2] at this; exact this
  inOrd m q q' y hm hqq hq' ho ho' := by
    have s1 := (h.v0.srcOk m q hm (Nat.lt_trans hqq hq')).1
    have s2 := (h.v0.srcOk m q' hm hq').1
    have e1 : (vfam G0 G1 t).src (m, q) = G0.src (m, q) := rfl
    have e2 : (vfam G0 G1 t).src (m, q') = G0.src (m, q') := rfl
    rw [e1] at ho ⊢; rw [e2] at ho' ⊢
    rw [Xt h s1, Xt h s2]
    match co_open h ht s1 s2 ho ho' with
    | .inl ⟨a, b⟩ => have := h.v0.inOrd m q q' y hm hqq hq' a b; rw [X0 h s1, X0 h s2] at this; exact this
    | .inr ⟨a, b⟩ =>
      have := h.v1.inOrd m q q' y (by rw [h.nn]; exact hm) hqq (by rw [h.kind]; exact hq') (by rw [h.src]; exact a) (by rw [h.src]; exact b)
      rw [h.src, X1 h s1, X1 h s2] at this; exact this
  pts k k' hk hk' hne he := by
    have HQ' := HQ h ht
    have xrE : ∀ k, xr (vfam G0 G1 t) k = xr G0 k := fun _ => rfl
    have pxE : ∀ k, (vfam G0 G1 t).px k = G0.px k := fun _ => rfl
    rw [xrE, xrE, pxE, pxE]
    match Nat.decEq k Q, Nat.decEq k' Q with
    | isTrue e1, isTrue e2 => exact absurd (e1.trans e2.symm) hne
    | isFalse n1, isFalse n2 =>
      rw [pyt_ne h n1, pyt_ne h n2] at he; exact h.v0.pts k k' hk hk' hne he
    | isTrue e1, isFalse n2 =>
      subst e1
      rw [pyt_Q, pyt_ne h n2] at he
      match HQ'.2 with
      | .inr e0 => rw [e0] at he; exact h.v0.pts _ k' hk hk' hne he
      | .inl lt0 =>
        match HQ'.1 with
        | .inr e1 =>
          rw [← e1] at he
          have := h.v1.pts _ k' (by rw [h.nn]; exact hk) (by rw [h.nn]; exact hk') hne (by rw [h.pyo _ n2]; exact he)
          rw [xrV h, xrV h, h.px] at this; exact this
        | .inl lt1 =>
          match h.pts k' hk' n2 (by rw [← he]; exact lt1) (by rw [← he]; exact lt0) with
          | .inl a => exact .inl a
          | .inr a => exact .inr a
    | isFalse n1, isTrue e2 =>
      subst e2
      rw [pyt_ne h n1, pyt_Q] at he
      match HQ'.2 with
      | .inr e0 => rw [e0] at he; exact h.v0.pts k _ hk hk' hne he
      | .inl lt0 =>
        match HQ'.1 with
        | .inr e1 =>
          rw [← e1] at he
          have := h.v1.pts k _ (by rw [h.nn]; exact hk) (by rw [h.nn]; exact hk') hne (by rw [h.pyo _ n1]; exact he)
          rw [xrV h, xrV h, h.px] at this; exact this
        | .inl lt1 =>
          match h.pts k hk n1 (by rw [he]; exact lt1) (by rw [he]; exact lt0) with
          | .inl a => exact .inr a
          | .inr a => exact .inl a
  wd0 k hk := h.v0.wd0 k hk
  oxIn n p hn hp := h.v0.oxIn n p hn hp
  ixIn m q hm hq := h.v0.ixIn m q hm hq

omit ht in
/-- the vertical motion is a linear family -/
theorem vm1_fam : LinFam G0 G1 (vfam G0 G1) where
  nn _ := rfl
  kind _ := rfl
  px _ := rfl
  tgt _ := rfl
  wd _ := rfl
  ox _ := rfl
  ix _ := rfl
  nn1 := h.nn
  kind1 := h.kind
  px1 := h.px
  tgt1 := h.tgt
  wd1 := h.wd
  ox1 := h.ox
  ix1 := h.ix
  py _ _ := rfl
  X t e Q' he := by rw [Xt h he, X0 h he, X1 h he]; unfold lin; lib_ring
  valid t ht := vm1_valid h ht

end V

end TP

end Found

#print axioms Found.TP.co_open
#print axioms Found.TP.vm1_valid
#print axioms Found.TP.vm1_fam
#print axioms Found.TP.X_vert
#print axioms Found.TP.lin_between
#print axioms Found.TP.xsV
#print axioms Found.TP.xtV
#print axioms Found.TP.xrV
#print axioms Found.TP.segV
#print axioms Found.TP.hiV
#print axioms Found.TP.Xt
#print axioms Found.TP.X1
#print axioms Found.TP.X0
#print axioms Found.TP.pyt_ne
#print axioms Found.TP.pyt_Q
#print axioms Found.TP.HQ
#print axioms Found.TP.no_loop
#print axioms Found.TP.open_end
