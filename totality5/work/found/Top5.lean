/-
  T193 (topological), part 5. found/Top5 — linear families of drawings: a
  family G_t (t ∈ [0, 1]) with fixed nodes and segments, heights affine in
  t, and at every node height the x of every segment affine in t, valid for
  all t (horizontal motions and cluster translations are such families, and
  so is any restriction to a subinterval). A box whose height never meets
  another node's height keeps its layer (same lists of wires left and right,
  in the same order).

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top4

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

structure LinFam (G0 G1 : Drw F S) (Fm : F.K → Drw F S) : Prop where
  nn : ∀ t, (Fm t).nn = G0.nn
  kind : ∀ t, (Fm t).kind = G0.kind
  px : ∀ t, (Fm t).px = G0.px
  tgt : ∀ t, (Fm t).tgt = G0.tgt
  wd : ∀ t, (Fm t).wd = G0.wd
  ox : ∀ t, (Fm t).ox = G0.ox
  ix : ∀ t, (Fm t).ix = G0.ix
  nn1 : G1.nn = G0.nn
  kind1 : G1.kind = G0.kind
  px1 : G1.px = G0.px
  tgt1 : G1.tgt = G0.tgt
  wd1 : G1.wd = G0.wd
  ox1 : G1.ox = G0.ox
  ix1 : G1.ix = G0.ix
  py : ∀ t k, (Fm t).py k = lin F (G0.py k) (G1.py k) t
  X : ∀ t e Q, Seg G0 e → X (Fm t) e ((Fm t).py Q) = lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) t
  valid : ∀ t, In01 F t → Valid (Fm t)

/-- the box j never shares its height with another node -/
def BoxGen (Fm : F.K → Drw F S) (n j : Nat) : Prop :=
  ∀ t, In01 F t → ∀ k, k < n → k ≠ j → (Fm t).py j ≠ (Fm t).py k

/-- cluster translations are linear families -/
theorem vmove_fam {G0 G1 : Drw F S} {C : Nat → Bool} {Δ : F.K} (hm : VMove G0 G1 C Δ) :
    LinFam G0 G1 (mv G0 C Δ) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
   hm.nn, hm.kind, hm.px, hm.tgt, hm.wd, hm.ox, hm.ix,
   py_lin hm, fun t e Q he => X_lin hm t e he Q, hm.valid⟩

/-! ## restriction to a subinterval -/

def subT (a b u : F.K) : F.K := F.R.add a (F.R.mul u (sub F.R b a))

theorem lin_sub (p q a b u : F.K) : lin F p q (subT a b u) = lin F (lin F p q a) (lin F p q b) u := by
  unfold lin subT; lib_ring

theorem sub_in {a b u : F.K} (ha : In01 F a) (hb : In01 F b) (hu : In01 F u) : In01 F (subT a b u) := by
  have e : subT a b u = lin F a b u := by unfold subT lin; lib_ring
  rw [e]
  have key : ∀ c, le F c a → le F c b → le F c (lin F a b u) := fun c hca hcb => by
    have e2 : sub F.R (lin F a b u) c = F.R.add (F.R.mul (sub F.R F.R.one u) (sub F.R a c)) (F.R.mul u (sub F.R b c)) := by
      unfold lin; lib_ring
    have n1 : le F F.R.zero (sub F.R a c) := hca.elim (fun h => .inl (sub_pos F h)) (fun h => .inr (by rw [h]; lib_ring))
    have n2 : le F F.R.zero (sub F.R b c) := hcb.elim (fun h => .inl (sub_pos F h)) (fun h => .inr (by rw [h]; lib_ring))
    have n0 : le F F.R.zero (sub F.R F.R.one u) := hu.2.elim (fun h => .inl (sub_pos F h)) (fun h => .inr (by rw [h]; lib_ring))
    have hs : le F F.R.zero (F.R.add (F.R.mul (sub F.R F.R.one u) (sub F.R a c)) (F.R.mul u (sub F.R b c))) :=
      match mul_nn F n0 n1, mul_nn F hu.1 n2 with
      | .inl p1, h2 => .inl (by rw [F.R.add_comm]; exact add_nn_pos F h2 p1)
      | .inr z1, .inl p2 => .inl (add_nn_pos F (.inr z1) p2)
      | .inr z1, .inr z2 => .inr (by rw [← z1, ← z2]; lib_ring)
    rw [← e2] at hs
    exact hs.elim (fun h => .inl (pos_sub F h)) (fun h => .inr (by
      calc c = F.R.add c F.R.zero := by lib_ring
        _ = F.R.add c (sub F.R (lin F a b u) c) := by rw [h]
        _ = lin F a b u := by lib_ring))
  have key2 : ∀ c, le F a c → le F b c → le F (lin F a b u) c := fun c hac hbc => by
    have e2 : sub F.R c (lin F a b u) = F.R.add (F.R.mul (sub F.R F.R.one u) (sub F.R c a)) (F.R.mul u (sub F.R c b)) := by
      unfold lin; lib_ring
    have n1 : le F F.R.zero (sub F.R c a) := hac.elim (fun h => .inl (sub_pos F h)) (fun h => .inr (by rw [h]; lib_ring))
    have n2 : le F F.R.zero (sub F.R c b) := hbc.elim (fun h => .inl (sub_pos F h)) (fun h => .inr (by rw [h]; lib_ring))
    have n0 : le F F.R.zero (sub F.R F.R.one u) := hu.2.elim (fun h => .inl (sub_pos F h)) (fun h => .inr (by rw [h]; lib_ring))
    have hs : le F F.R.zero (F.R.add (F.R.mul (sub F.R F.R.one u) (sub F.R c a)) (F.R.mul u (sub F.R c b))) :=
      match mul_nn F n0 n1, mul_nn F hu.1 n2 with
      | .inl p1, h2 => .inl (by rw [F.R.add_comm]; exact add_nn_pos F h2 p1)
      | .inr z1, .inl p2 => .inl (add_nn_pos F (.inr z1) p2)
      | .inr z1, .inr z2 => .inr (by rw [← z1, ← z2]; lib_ring)
    rw [← e2] at hs
    exact hs.elim (fun h => .inl (pos_sub F h)) (fun h => .inr (by
      calc lin F a b u = F.R.add (lin F a b u) F.R.zero := by lib_ring
        _ = F.R.add (lin F a b u) (sub F.R c (lin F a b u)) := by rw [h]
        _ = c := by lib_ring))
  exact ⟨key _ ha.1 hb.1, key2 _ ha.2 hb.2⟩

/-- a linear family restricted to [a, b] is a linear family from G_a to G_b -/
theorem fam_sub {G0 G1 : Drw F S} {Fm : F.K → Drw F S} (h : LinFam G0 G1 Fm) {a b : F.K} (ha : In01 F a) (hb : In01 F b) :
    LinFam (Fm a) (Fm b) (fun u => Fm (subT a b u)) where
  nn t := (h.nn _).trans (h.nn a).symm
  kind t := (h.kind _).trans (h.kind a).symm
  px t := (h.px _).trans (h.px a).symm
  tgt t := (h.tgt _).trans (h.tgt a).symm
  wd t := (h.wd _).trans (h.wd a).symm
  ox t := (h.ox _).trans (h.ox a).symm
  ix t := (h.ix _).trans (h.ix a).symm
  nn1 := (h.nn b).trans (h.nn a).symm
  kind1 := (h.kind b).trans (h.kind a).symm
  px1 := (h.px b).trans (h.px a).symm
  tgt1 := (h.tgt b).trans (h.tgt a).symm
  wd1 := (h.wd b).trans (h.wd a).symm
  ox1 := (h.ox b).trans (h.ox a).symm
  ix1 := (h.ix b).trans (h.ix a).symm
  py u k := by rw [h.py, h.py, h.py, lin_sub]
  X u e Q he := by
    have he0 : Seg G0 e := by unfold Seg at he ⊢; rw [h.nn, h.kind] at he; exact he
    rw [h.X _ e Q he0, h.X a e Q he0, h.X b e Q he0, lin_sub]
  valid u hu := h.valid _ (sub_in ha hb hu)

/-! ## a box that meets no other node keeps its layer -/

section K

variable {G0 G1 : Drw F S} {Fm : F.K → Drw F S} (h : LinFam G0 G1 Fm)
include h

theorem segF (t : F.K) (e : Nat × Nat) : Seg (Fm t) e ↔ Seg G0 e := by unfold Seg; rw [h.nn, h.kind]
theorem seg1 (e : Nat × Nat) : Seg G1 e ↔ Seg G0 e := by unfold Seg; rw [h.nn1, h.kind1]

theorem pyF0 (k : Nat) : (Fm F.R.zero).py k = G0.py k := by rw [h.py]; exact lin0 _ _
theorem pyF1 (k : Nat) : (Fm F.R.one).py k = G1.py k := by rw [h.py]; exact lin1 _ _

theorem hh_keepF {j k : Nat} (hg : BoxGen Fm G0.nn j) (hk : k < G0.nn) (hne : j ≠ k) :
    (F.lt (G0.py k) (G0.py j) → ∀ t, In01 F t → F.lt ((Fm t).py k) ((Fm t).py j)) ∧
    (F.lt (G0.py j) (G0.py k) → ∀ t, In01 F t → F.lt ((Fm t).py j) ((Fm t).py k)) :=
  have hz : ∀ t, In01 F t → lin F (G0.py k) (G1.py k) t ≠ lin F (G0.py j) (G1.py j) t := fun t ht e =>
    hg t ht k hk (fun h' => hne h'.symm) (by rw [h.py, h.py]; exact e.symm)
  ⟨fun h0 t ht => by rw [h.py, h.py]; exact lt_keep_at hz h0 t ht,
   fun h0 t ht => by rw [h.py, h.py]; exact lt_keep_at (fun t ht e => hz t ht e.symm) h0 t ht⟩

theorem open_keepF {j : Nat} (hg : BoxGen Fm G0.nn j) {e : Nat × Nat} (he : Seg G0 e)
    (ho : Open G0 e (G0.py j)) (t : F.K) (ht : In01 F t) : Open (Fm t) e ((Fm t).py j) := by
  have hlo : e.1 ≠ j := fun h' => F.irr _ (by have := ho.1; rw [h'] at this; exact this)
  have hhi : hiN G0 e ≠ j := fun h' => F.irr _ (by have := ho.2; rw [h'] at this; exact this)
  have hv := (h.valid F.R.zero in0).tgtOk e ((segF h _ e).2 he)
  rw [h.nn, h.tgt] at hv
  refine ⟨(hh_keepF h hg he.1 (fun h' => hlo h'.symm)).1 ho.1 t ht, ?_⟩
  show F.lt ((Fm t).py j) ((Fm t).py ((Fm t).tgt e).1)
  rw [h.tgt]
  exact (hh_keepF h hg hv.1 (fun h' => hhi h'.symm)).2 ho.2 t ht

theorem X_famPair (t : F.K) (ht : In01 F t) {j : Nat} (hg : BoxGen Fm G0.nn j) {e e' : Nat × Nat}
    (he : Seg G0 e) (he' : Seg G0 e') (hne : e ≠ e') (ho : Open G0 e (G0.py j)) (ho' : Open G0 e' (G0.py j)) :
    lin F (X G0 e (G0.py j)) (X G1 e (G1.py j)) t ≠ lin F (X G0 e' (G0.py j)) (X G1 e' (G1.py j)) t := by
  rw [← h.X t e j he, ← h.X t e' j he']
  exact (h.valid t ht).segs e e' ((segF h t e).2 he) ((segF h t e').2 he') hne _
    (open_keepF h hg he ho t ht) (open_keepF h hg he' ho' t ht)

theorem X_famNode (t : F.K) (ht : In01 F t) {j : Nat} (hj : j < G0.nn) (hg : BoxGen Fm G0.nn j) {e : Nat × Nat}
    (he : Seg G0 e) (ho : Open G0 e (G0.py j)) :
    lin F (X G0 e (G0.py j)) (X G1 e (G1.py j)) t ≠ lin F (G0.px j) (G0.px j) t := by
  rw [← h.X t e j he, lin_const]
  have := node_ne_px (h.valid t ht) ((segF h t e).2 he) (by rw [h.nn]; exact hj) (open_keepF h hg he ho t ht)
  rw [h.px] at this
  exact this

theorem xrF (t : F.K) (k : Nat) : xr (Fm t) k = xr G0 k := by unfold xr; rw [h.px, h.wd]
theorem xr1F (k : Nat) : xr G1 k = xr G0 k := by unfold xr; rw [h.px1, h.wd1]

theorem X_famNodeR (t : F.K) (ht : In01 F t) {j : Nat} (hj : j < G0.nn) (hg : BoxGen Fm G0.nn j) {e : Nat × Nat}
    (he : Seg G0 e) (ho : Open G0 e (G0.py j)) :
    lin F (X G0 e (G0.py j)) (X G1 e (G1.py j)) t ≠ lin F (xr G0 j) (xr G0 j) t := by
  rw [← h.X t e j he, lin_const]
  have := node_ne_xr (h.valid t ht) ((segF h t e).2 he) (by rw [h.nn]; exact hj) (open_keepF h hg he ho t ht)
  rw [xrF h] at this
  exact this

theorem pxle (k : Nat) (hk : k < G0.nn) : le F (G0.px k) (xr G0 k) := by
  have := px_le_xr (h.valid F.R.zero in0) (k := k) (by rw [h.nn]; exact hk)
  rw [h.px, xrF h] at this; exact this

theorem nodes0 {j : Nat} (hj : j < G0.nn) (hg : BoxGen Fm G0.nn j) {e : Nat × Nat} (he : Seg G0 e)
    (ho : Open G0 e (G0.py j)) : F.lt (X G0 e (G0.py j)) (G0.px j) ∨ F.lt (xr G0 j) (X G0 e (G0.py j)) := by
  have := (h.valid F.R.zero in0).nodes e j ((segF h _ e).2 he) (by rw [h.nn]; exact hj) (open_keepF h hg he ho _ in0)
  rw [h.X _ e j he, lin0, h.px, xrF h] at this; exact this

theorem side_eqF {j : Nat} (hj : j < G0.nn) (hg : BoxGen Fm G0.nn j) (e : Nat × Nat) :
    (Lft G1 j e ↔ Lft G0 j e) ∧ (Rgt G1 j e ↔ Rgt G0 j e) := by
  have openB : Seg G0 e → Open G1 e (G1.py j) → Open G0 e (G0.py j) := fun hs ho1 => by
    have hv := (h.valid F.R.zero in0).tgtOk e ((segF h _ e).2 hs)
    rw [h.nn, h.tgt] at hv
    have hlo : e.1 ≠ j := fun h' => F.irr _ (by have := ho1.1; rw [h'] at this; exact this)
    have hhi : hiN G0 e ≠ j := fun h' => F.irr _ (by
      have := ho1.2; unfold hiN at this; rw [h.tgt1] at this; unfold hiN at h'; rw [h'] at this; exact this)
    refine ⟨?_, ?_⟩
    · match F.tri (G0.py e.1) (G0.py j) with
      | .inl h' => exact h'
      | .inr (.inl h') => exact absurd (by rw [pyF0 h, pyF0 h]; exact h'.symm) (hg _ in0 e.1 hs.1 (fun h'' => hlo h''))
      | .inr (.inr h') =>
        have := (hh_keepF h hg hs.1 (fun h'' => hlo h''.symm)).2 h' F.R.one in1
        rw [pyF1 h, pyF1 h] at this
        exact absurd ho1.1 (lt_asymm F this)
    · match F.tri (G0.py j) (G0.py (hiN G0 e)) with
      | .inl h' => exact h'
      | .inr (.inl h') => exact absurd (by rw [pyF0 h, pyF0 h]; exact h') (hg _ in0 _ hv.1 (fun h'' => hhi h''))
      | .inr (.inr h') =>
        have := (hh_keepF h hg hv.1 (fun h'' => hhi h''.symm)).1 h' F.R.one in1
        rw [pyF1 h, pyF1 h] at this
        have h2 := ho1.2; unfold hiN at h2; rw [h.tgt1] at h2
        exact absurd h2 (lt_asymm F this)
  have fwd : Seg G0 e → Open G0 e (G0.py j) → Open G1 e (G1.py j) := fun hs ho => by
    have h1 := open_keepF h hg hs ho F.R.one in1
    have h1a := h1.1; have h1b := h1.2
    unfold hiN at h1b; rw [h.tgt] at h1b
    rw [pyF1 h, pyF1 h] at h1a h1b
    exact ⟨h1a, by unfold hiN; rw [h.tgt1]; exact h1b⟩
  have xl : Seg G0 e → Open G0 e (G0.py j) → F.lt (X G0 e (G0.py j)) (G0.px j) → F.lt (X G1 e (G1.py j)) (G1.px j) :=
    fun hs ho h' => by rw [h.px1]; exact lt_keep (X_famNode h · · hj hg hs ho) h'
  have xr' : Seg G0 e → Open G0 e (G0.py j) → F.lt (xr G0 j) (X G0 e (G0.py j)) → F.lt (xr G1 j) (X G1 e (G1.py j)) :=
    fun hs ho h' => by rw [xr1F h]; exact lt_keep (fun t ht e' => X_famNodeR h t ht hj hg hs ho e'.symm) h'
  have le1 : le F (G1.px j) (xr G1 j) := by rw [h.px1, xr1F h]; exact pxle h j hj
  refine ⟨⟨fun ⟨hs, ho, hl⟩ => ?_, fun ⟨hs, ho, hl⟩ => ⟨(seg1 h e).2 hs, fwd hs ho, xl hs ho hl⟩⟩,
          ⟨fun ⟨hs, ho, hl⟩ => ?_, fun ⟨hs, ho, hl⟩ => ⟨(seg1 h e).2 hs, fwd hs ho, xr' hs ho hl⟩⟩⟩
  · have hs0 := (seg1 h e).1 hs
    have ho0 := openB hs0 ho
    refine ⟨hs0, ho0, ?_⟩
    match nodes0 h hj hg hs0 ho0 with
    | .inl h' => exact h'
    | .inr h' => exact absurd (xr' hs0 ho0 h') (lt_asymm F (lt_of_lt_of_le F hl le1))
  · have hs0 := (seg1 h e).1 hs
    have ho0 := openB hs0 ho
    refine ⟨hs0, ho0, ?_⟩
    match nodes0 h hj hg hs0 ho0 with
    | .inl h' => exact absurd (xl hs0 ho0 h') (lt_asymm F (lt_of_le_of_lt F le1 hl))
    | .inr h' => exact h'

theorem incr_F {j : Nat} (hg : BoxGen Fm G0.nn j) {P : Nat × Nat → Prop}
    (hP : ∀ e, P e → Seg G0 e ∧ Open G0 e (G0.py j)) :
    (l : List (Nat × Nat)) → (∀ e, e ∈ l → P e) → Incr F (fun e => X G0 e (G0.py j)) l → Incr F (fun e => X G1 e (G1.py j)) l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: l, hl, h' =>
    have ha := hP a (hl a (.head _))
    have hb := hP b (hl b (.tail _ (.head _)))
    ⟨lt_keep (X_famPair h · · hg ha.1 hb.1 (fun e => lt_ne F h'.1 (by rw [e])) ha.2 hb.2) h'.1,
     incr_F hg hP (b :: l) (fun e m => hl e (.tail _ m)) h'.2⟩

/-- the layer of a box that meets no other node is kept -/
theorem layer_keep {j : Nat} (hj : j < G0.nn) (hg : BoxGen Fm G0.nn j) {ly : Ly S} (hl : LayerOf G0 j ly) :
    LayerOf G1 j ly :=
  match hl with
  | ⟨g, Ls, Rs, hk, hL, iL, hR, iR, e⟩ =>
    ⟨g, Ls, Rs, by rw [h.kind1]; exact hk,
      ⟨hL.1, fun x => (hL.2 x).trans (side_eqF h hj hg x).1.symm⟩,
      incr_F h hg (P := Lft G0 j) (fun e h' => ⟨h'.1, h'.2.1⟩) Ls (fun e m => (hL.2 e).1 m) iL,
      ⟨hR.1, fun x => (hR.2 x).trans (side_eqF h hj hg x).2.symm⟩,
      incr_F h hg (P := Rgt G0 j) (fun e h' => ⟨h'.1, h'.2.1⟩) Rs (fun e m => (hR.2 e).1 m) iR,
      by rw [e]; unfold labs lab; rw [h.kind1]⟩

end K

end TP

end Found

#print axioms Found.TP.vmove_fam
#print axioms Found.TP.sub_in
#print axioms Found.TP.fam_sub
#print axioms Found.TP.side_eqF
#print axioms Found.TP.layer_keep
#print axioms Found.TP.lin_sub
#print axioms Found.TP.segF
#print axioms Found.TP.seg1
#print axioms Found.TP.pyF0
#print axioms Found.TP.pyF1
#print axioms Found.TP.hh_keepF
#print axioms Found.TP.open_keepF
#print axioms Found.TP.X_famPair
#print axioms Found.TP.X_famNode
#print axioms Found.TP.xrF
#print axioms Found.TP.xr1F
#print axioms Found.TP.X_famNodeR
#print axioms Found.TP.pxle
#print axioms Found.TP.nodes0
#print axioms Found.TP.incr_F
