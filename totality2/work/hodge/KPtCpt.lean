/-
  hodge/KPtCpt.lean — HODGE goal HC-T1d-2c-8c2c-4 (the point of a staircase simplex in chain coordinates): for a
  strictly increasing simplex s whose j-th vertex is enc (v_j, w_j) = 6 v_j + w_j with w_j < 6, the coordinate of
  kPoint 36 s t at the vertex enc (i, r) (r < 6) is the chain coordinate cptN of hodge/ChainCoord with the barycentric
  weights (kp_cpt). With ChainCoord.coord_ovl this makes every coordinate of a staircase point an overlap of two
  cumulative block intervals.
    add_lc            k + a = k + b gives a = b
    enc_lt, enc_inj   6 v + w < 6 (v + 1) for w < 6; enc is injective on second entries below 6
    ex_or_none        a decidable property holds below n or fails below n
    kp_cpt            the statement
  Lean 4 core plus hodge/KPtIncr, hodge/ChainCoord. Proofs by hand.
-/
import hodge.KPtIncr
import hodge.ChainCoord

namespace KPtCpt
open Open.HodgeF LibRat Open.RQ ChainCoord

theorem add_lc {a b : Nat} : ∀ k : Nat, k + a = k + b → a = b
  | 0, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, h => add_lc k (Nat.succ.inj (by rw [Nat.succ_add, Nat.succ_add] at h; exact h))

theorem enc_lt (v w : Nat) (hw : w < 6) : ProdOct.enc v w < (v + 1) * 6 := by
  show v * 6 + w < (v + 1) * 6
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left hw _

theorem enc_lo (v v' w w' : Nat) (hw : w < 6) (hv : v < v') : ProdOct.enc v w < ProdOct.enc v' w' :=
  Nat.lt_of_lt_of_le (enc_lt v w hw)
    (Nat.le_trans (Nat.mul_le_mul_right 6 hv) (Nat.le_add_right (v' * 6) w'))

/-- **enc is injective when the second entries are below 6.** -/
theorem enc_inj (v v' w w' : Nat) (hw : w < 6) (hw' : w' < 6) (h : ProdOct.enc v w = ProdOct.enc v' w') :
    v = v' ∧ w = w' :=
  match Nat.lt_or_ge v v' with
  | .inl l => absurd h (Nat.ne_of_lt (enc_lo v v' w w' hw l))
  | .inr g =>
    match Nat.lt_or_ge v' v with
    | .inl l => absurd h.symm (Nat.ne_of_lt (enc_lo v' v w' w hw' l))
    | .inr g' =>
      have e : v = v' := Nat.le_antisymm g' g
      ⟨e, add_lc (v * 6) (by rw [e] at h ⊢; exact h)⟩

theorem ex_or_none (P : Nat → Prop) (dec : ∀ j, Decidable (P j)) :
    ∀ n, (∃ j, j < n ∧ P j) ∨ (∀ j, j < n → ¬ P j)
  | 0 => .inr (fun j hj => absurd hj (Nat.not_lt_zero j))
  | n + 1 =>
    match ex_or_none P dec n with
    | .inl ⟨j, hj, p⟩ => .inl ⟨j, Nat.lt_trans hj (Nat.lt_succ_self n), p⟩
    | .inr hn =>
      match dec n with
      | isTrue p => .inl ⟨n, Nat.lt_succ_self n, p⟩
      | isFalse np => .inr (fun j hj => match Nat.lt_or_ge j n with
        | .inl l => hn j l
        | .inr g => by rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) g]; exact np)

/-- **The coordinate of a staircase point at enc (i, r) is the chain coordinate.** -/
theorem kp_cpt (s : Simp) (hs : Incr s) (t : List Q) (vs ws : List Nat) (hl : vs.length = s.length)
    (henc : ∀ j, j < s.length → nthD s j 0 = ProdOct.enc (nthD vs j 0) (nthD ws j 0))
    (hw6 : ∀ j, j < s.length → nthD ws j 0 < 6) (i r : Nat) (hr : r < 6) (hV : ProdOct.enc i r < 36) :
    nthD (kPoint 36 s t) (ProdOct.enc i r) zeroQ = cptN vs ws (bary t) i r vs.length := by
  rw [hl]
  have keys : ∀ j, j < s.length → nthD s j 0 = ProdOct.enc i r → nthD vs j 0 = i ∧ nthD ws j 0 = r := by
    intro j hj e
    rw [henc j hj] at e
    exact enc_inj _ _ _ _ (hw6 j hj) hr e
  match ex_or_none (fun j => nthD vs j 0 = i ∧ nthD ws j 0 = r)
      (fun j => instDecidableAnd (dp := Nat.decEq _ _) (dq := Nat.decEq _ _)) s.length with
  | .inr hn =>
    rw [KPtAt.kp_none 36 s t _ hV (fun j hj e => hn j hj (keys j hj e)),
      cpt_zero vs ws (bary t) i r s.length hn]
    rfl
  | .inl ⟨j, hj, p⟩ =>
    have sj : nthD s j 0 = ProdOct.enc i r := by rw [henc j hj, p.1, p.2]
    rw [KPtAt.kp_last 36 s t _ j hV hj sj (fun i' h1 h2 e =>
        Nat.lt_irrefl _ (by have hl2 := KPtIncr.incr_nth s hs j i' h1 h2; rw [sj, e] at hl2; exact hl2))]
    exact (cpt_single vs ws (bary t) i r j s.length hj p (fun j' hj' hne p' =>
      have sj' : nthD s j' 0 = ProdOct.enc i r := by rw [henc j' hj', p'.1, p'.2]
      match Nat.lt_or_ge j j' with
      | .inl l => Nat.lt_irrefl _ (by have q := KPtIncr.incr_nth s hs j j' l hj'; rw [sj, sj'] at q; exact q)
      | .inr g => match Nat.lt_or_ge j' j with
        | .inl l => Nat.lt_irrefl _ (by have q := KPtIncr.incr_nth s hs j' j l hj; rw [sj, sj'] at q; exact q)
        | .inr g' => hne (Nat.le_antisymm g g'))).symm

end KPtCpt

#print axioms KPtCpt.add_lc
#print axioms KPtCpt.enc_lt
#print axioms KPtCpt.enc_lo
#print axioms KPtCpt.enc_inj
#print axioms KPtCpt.ex_or_none
#print axioms KPtCpt.kp_cpt
