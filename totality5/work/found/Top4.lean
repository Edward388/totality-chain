/-
  T193 (topological), part 4. found/Top4 — vertical translation of a
  cluster: a set C of nodes moves up or down rigidly (y_t = y + t·Δ on C),
  every segment leaving C is vertical, the drawing is valid for all
  t ∈ [0, 1]. Then at the height of any node, the x of any segment is
  affine in t (inside C the segment translates, across the boundary it is
  vertical, outside it is fixed), and so is every height. If moreover the
  drawing stays generic, no comparison of the reading changes sign (the
  reading is kept: found/Top15 fam_reads0 via found/Top5 vmove_fam).

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top3

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

def mv (G0 : Drw F S) (C : Nat → Bool) (Δ t : F.K) : Drw F S :=
  ⟨G0.nn, G0.kind, G0.px, fun k => cond (C k) (F.R.add (G0.py k) (F.R.mul t Δ)) (G0.py k), G0.tgt, G0.src,
   G0.wd, G0.ox, G0.ix⟩

structure VMove (G0 G1 : Drw F S) (C : Nat → Bool) (Δ : F.K) : Prop where
  nn : G1.nn = G0.nn
  kind : G1.kind = G0.kind
  px : G1.px = G0.px
  tgt : G1.tgt = G0.tgt
  src : G1.src = G0.src
  wd : G1.wd = G0.wd
  ox : G1.ox = G0.ox
  ix : G1.ix = G0.ix
  py : ∀ k, G1.py k = cond (C k) (F.R.add (G0.py k) Δ) (G0.py k)
  vert : ∀ e, Seg G0 e → C e.1 ≠ C (hiN G0 e) → xs G0 e = xt G0 e
  valid : ∀ t, In01 F t → Valid (mv G0 C Δ t)
  gen : ∀ t, In01 F t → Generic (mv G0 C Δ t)

section V

variable {G0 G1 : Drw F S} {C : Nat → Bool} {Δ : F.K} (hm : VMove G0 G1 C Δ)
include hm

theorem py_lin (t : F.K) (k : Nat) : (mv G0 C Δ t).py k = lin F (G0.py k) (G1.py k) t := by
  show cond (C k) _ _ = _
  rw [hm.py k]
  cases C k with
  | true => show F.R.add (G0.py k) (F.R.mul t Δ) = lin F (G0.py k) (F.R.add (G0.py k) Δ) t; unfold lin; lib_ring
  | false => show G0.py k = lin F (G0.py k) (G0.py k) t; unfold lin; lib_ring

theorem X_lin (t : F.K) (e : Nat × Nat) (he : Seg G0 e) (Q : Nat) :
    X (mv G0 C Δ t) e ((mv G0 C Δ t).py Q) = lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) t := by
  rw [X_eq, X_eq, X_eq, hm.px, hm.ox, hm.ix, hm.tgt, hm.py, hm.py, hm.py]
  show Xf (G0.px e.1) (G0.ox e.1 e.2) (G0.px (G0.tgt e).1) (G0.ix (G0.tgt e).1 (G0.tgt e).2)
    (cond (C e.1) (F.R.add (G0.py e.1) (F.R.mul t Δ)) (G0.py e.1))
    (cond (C (G0.tgt e).1) (F.R.add (G0.py (G0.tgt e).1) (F.R.mul t Δ)) (G0.py (G0.tgt e).1))
    (cond (C Q) (F.R.add (G0.py Q) (F.R.mul t Δ)) (G0.py Q)) = _
  match hQ : C Q, ha : C e.1, hb : C (G0.tgt e).1 with
  | true, true, true =>
    show Xf _ _ _ _ (F.R.add (G0.py e.1) (F.R.mul t Δ)) (F.R.add (G0.py (G0.tgt e).1) (F.R.mul t Δ)) (F.R.add (G0.py Q) (F.R.mul t Δ)) =
      lin F (Xf _ _ _ _ (G0.py e.1) (G0.py (G0.tgt e).1) (G0.py Q))
        (Xf _ _ _ _ (F.R.add (G0.py e.1) Δ) (F.R.add (G0.py (G0.tgt e).1) Δ) (F.R.add (G0.py Q) Δ)) t
    unfold Xf
    rw [show sub F.R (F.R.add (G0.py (G0.tgt e).1) (F.R.mul t Δ)) (F.R.add (G0.py e.1) (F.R.mul t Δ)) =
        sub F.R (G0.py (G0.tgt e).1) (G0.py e.1) by lib_ring,
      show sub F.R (F.R.add (G0.py (G0.tgt e).1) Δ) (F.R.add (G0.py e.1) Δ) = sub F.R (G0.py (G0.tgt e).1) (G0.py e.1) by lib_ring]
    unfold lin; lib_ring
  | false, true, true =>
    show Xf _ _ _ _ (F.R.add (G0.py e.1) (F.R.mul t Δ)) (F.R.add (G0.py (G0.tgt e).1) (F.R.mul t Δ)) (G0.py Q) =
      lin F (Xf _ _ _ _ (G0.py e.1) (G0.py (G0.tgt e).1) (G0.py Q))
        (Xf _ _ _ _ (F.R.add (G0.py e.1) Δ) (F.R.add (G0.py (G0.tgt e).1) Δ) (G0.py Q)) t
    unfold Xf
    rw [show sub F.R (F.R.add (G0.py (G0.tgt e).1) (F.R.mul t Δ)) (F.R.add (G0.py e.1) (F.R.mul t Δ)) =
        sub F.R (G0.py (G0.tgt e).1) (G0.py e.1) by lib_ring,
      show sub F.R (F.R.add (G0.py (G0.tgt e).1) Δ) (F.R.add (G0.py e.1) Δ) = sub F.R (G0.py (G0.tgt e).1) (G0.py e.1) by lib_ring]
    unfold lin; lib_ring
  | true, false, false =>
    show Xf _ _ _ _ (G0.py e.1) (G0.py (G0.tgt e).1) (F.R.add (G0.py Q) (F.R.mul t Δ)) =
      lin F (Xf _ _ _ _ (G0.py e.1) (G0.py (G0.tgt e).1) (G0.py Q)) (Xf _ _ _ _ (G0.py e.1) (G0.py (G0.tgt e).1) (F.R.add (G0.py Q) Δ)) t
    unfold Xf lin; lib_ring
  | false, false, false =>
    show Xf _ _ _ _ (G0.py e.1) (G0.py (G0.tgt e).1) (G0.py Q) =
      lin F (Xf _ _ _ _ (G0.py e.1) (G0.py (G0.tgt e).1) (G0.py Q)) (Xf _ _ _ _ (G0.py e.1) (G0.py (G0.tgt e).1) (G0.py Q)) t
    unfold Xf lin; lib_ring
  | _, true, false =>
    have hv := hm.vert e he (by unfold hiN; rw [ha, hb]; exact fun e' => Bool.noConfusion e')
    unfold xs xt hiN at hv
    unfold Xf
    rw [← hv]
    cases C Q <;> (unfold lin; lib_ring)
  | _, false, true =>
    have hv := hm.vert e he (by unfold hiN; rw [ha, hb]; exact fun e' => Bool.noConfusion e')
    unfold xs xt hiN at hv
    unfold Xf
    rw [← hv]
    cases C Q <;> (unfold lin; lib_ring)

end V

/-! ## persistence along the whole interval -/

theorem lin_const (c t : F.K) : lin F c c t = c := by unfold lin; lib_ring

theorem lin_comp (a b u t : F.K) : lin F a b (F.R.mul u t) = lin F a (lin F a b t) u := by unfold lin; lib_ring

theorem le_mul_le {u t : F.K} (hu : In01 F u) (ht : In01 F t) : In01 F (F.R.mul u t) :=
  ⟨mul_nn F hu.1 ht.1, by
    have h1 : le F F.R.zero (F.R.mul (sub F.R F.R.one u) t) := mul_nn F (hu.2.elim (fun h => .inl (sub_pos F h))
      (fun e => .inr (by rw [e]; lib_ring))) ht.1
    have e : F.R.mul u t = sub F.R t (F.R.mul (sub F.R F.R.one u) t) := by lib_ring
    rw [e]
    match h1, ht.2 with
    | .inl h, h2 => exact .inl (lt_of_lt_of_le F (by
        have := F.add_lt _ _ (sub F.R t (F.R.mul (sub F.R F.R.one u) t)) h
        rw [show F.R.add F.R.zero (sub F.R t (F.R.mul (sub F.R F.R.one u) t)) = sub F.R t (F.R.mul (sub F.R F.R.one u) t) by lib_ring,
          show F.R.add (F.R.mul (sub F.R F.R.one u) t) (sub F.R t (F.R.mul (sub F.R F.R.one u) t)) = t by lib_ring] at this
        exact this) h2)
    | .inr e', h2 =>
      rw [← e', show sub F.R t F.R.zero = t by lib_ring]
      exact h2⟩

/-- a strict comparison of affine functions without crossing holds on the whole interval -/
theorem lt_keep_at {a0 a1 b0 b1 : F.K} (h : ∀ t, In01 F t → lin F a0 a1 t ≠ lin F b0 b1 t) (h0 : F.lt a0 b0)
    (t : F.K) (ht : In01 F t) : F.lt (lin F a0 a1 t) (lin F b0 b1 t) := by
  have h' : ∀ u, In01 F u → lin F a0 (lin F a0 a1 t) u ≠ lin F b0 (lin F b0 b1 t) u := fun u hu e => by
    rw [← lin_comp, ← lin_comp] at e
    exact h _ (le_mul_le hu ht) e
  exact lt_keep h' h0

end TP

end Found

#print axioms Found.TP.py_lin
#print axioms Found.TP.X_lin
#print axioms Found.TP.lt_keep_at
#print axioms Found.TP.lin_const
#print axioms Found.TP.lin_comp
#print axioms Found.TP.le_mul_le
