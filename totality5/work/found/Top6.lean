/-
  T193 (topological), part 6. found/Top6 — tools for the event where two
  boxes pass each other's height:
  * an affine function nonzero on [0, 1) and positive at 1 is positive at
    0 (and the mirror image);
  * x of a segment is affine in the height, and equals the end points' x
    at the end heights;
  * for a linear family in which boxes P and Q swap heights (and meet no
    other node), the meeting time t* ∈ (0, 1); at t = 0 and t = 1 no node
    height lies between them, and no segment joins them.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top5

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-! ## affine sign lemmas -/

theorem pos_from_end {a b : F.K} (hz : ∀ u, le F F.R.zero u → F.lt u F.R.one → lin F a b u ≠ F.R.zero)
    (hb : F.lt F.R.zero b) : F.lt F.R.zero a :=
  match F.tri F.R.zero a with
  | .inl h => h
  | .inr (.inl e) => absurd (by rw [lin0]; exact e.symm) (hz F.R.zero (.inr rfl) F.zero_lt_one)
  | .inr (.inr h) => match ivt_lin F h hb with
    | ⟨u, h0, h1, e⟩ => absurd e (hz u (.inl h0) h1)

theorem neg_from_end {a b : F.K} (hz : ∀ u, le F F.R.zero u → F.lt u F.R.one → lin F a b u ≠ F.R.zero)
    (hb : F.lt b F.R.zero) : F.lt a F.R.zero := by
  have hn : F.lt F.R.zero (F.R.neg b) := neg_pos F hb
  have := pos_from_end (a := F.R.neg a) (b := F.R.neg b) (fun u hu hu1 e => hz u hu hu1 (by
    rw [neg_lin] at e
    calc lin F a b u = F.R.neg (F.R.neg (lin F a b u)) := by lib_ring
      _ = F.R.zero := by rw [e]; lib_ring)) hn
  exact pos_sub F (by rw [show sub F.R F.R.zero a = F.R.neg a by lib_ring]; exact this)

/-- comparison at the start from the comparison at the end, without crossing in between -/
theorem lt_from_end {a0 a1 b0 b1 : F.K} (hz : ∀ u, le F F.R.zero u → F.lt u F.R.one → lin F a0 a1 u ≠ lin F b0 b1 u)
    (h1 : F.lt a1 b1) : F.lt a0 b0 := by
  have hz' : ∀ u, le F F.R.zero u → F.lt u F.R.one → lin F (sub F.R b0 a0) (sub F.R b1 a1) u ≠ F.R.zero :=
    fun u hu hu1 e => hz u hu hu1 (by
      have e2 : lin F (sub F.R b0 a0) (sub F.R b1 a1) u = sub F.R (lin F b0 b1 u) (lin F a0 a1 u) := by unfold lin; lib_ring
      rw [e2] at e
      calc lin F a0 a1 u = F.R.add (lin F a0 a1 u) (sub F.R (lin F b0 b1 u) (lin F a0 a1 u)) := by rw [e]; lib_ring
        _ = lin F b0 b1 u := by lib_ring)
  exact pos_sub F (pos_from_end hz' (sub_pos F h1))

/-! ## x along a segment -/

theorem X_aff (G : Drw F S) (e : Nat × Nat) (y0 y1 u : F.K) :
    X G e (lin F y0 y1 u) = lin F (X G e y0) (X G e y1) u := by unfold X lin; lib_ring

theorem X_lo (G : Drw F S) (e : Nat × Nat) : X G e (G.py e.1) = xs G e := by unfold X; lib_ring

theorem X_hi (G : Drw F S) (e : Nat × Nat) (h : G.py (hiN G e) ≠ G.py e.1) : X G e (G.py (hiN G e)) = xt G e := by
  have hd : sub F.R (G.py (hiN G e)) (G.py e.1) ≠ F.R.zero := fun e' => h (by
    calc G.py (hiN G e) = F.R.add (sub F.R (G.py (hiN G e)) (G.py e.1)) (G.py e.1) := by lib_ring
      _ = G.py e.1 := by rw [e']; lib_ring)
  have hi := F.mul_inv _ hd
  unfold X
  calc F.R.add (xs G e) (F.R.mul (F.R.mul (sub F.R (G.py (hiN G e)) (G.py e.1)) (sub F.R (xt G e) (xs G e)))
        (F.inv (sub F.R (G.py (hiN G e)) (G.py e.1))))
      = F.R.add (xs G e) (F.R.mul (F.R.mul (sub F.R (G.py (hiN G e)) (G.py e.1)) (F.inv (sub F.R (G.py (hiN G e)) (G.py e.1))))
        (sub F.R (xt G e) (xs G e))) := by lib_ring
    _ = xt G e := by rw [hi]; lib_ring

/-- the order of two segments over a slab of heights without crossing -/
theorem slab_lt {G : Drw F S} {e e' : Nat × Nat} {a b : F.K}
    (hz : ∀ u, le F F.R.zero u → F.lt u F.R.one → X G e (lin F a b u) ≠ X G e' (lin F a b u))
    (h1 : F.lt (X G e b) (X G e' b)) : F.lt (X G e a) (X G e' a) :=
  lt_from_end (fun u hu hu1 e2 => hz u hu hu1 (by rw [X_aff, X_aff]; exact e2)) h1

/-! ## two boxes passing each other's height -/

theorem in_open {t : F.K} (h0 : F.lt F.R.zero t) (h1 : F.lt t F.R.one) : In01 F t := ⟨.inl h0, .inl h1⟩

structure Swap (G0 G1 : Drw F S) (Fm : F.K → Drw F S) (P Q : Nat) : Prop where
  fam : LinFam G0 G1 Fm
  hP : P < G0.nn
  hQ : Q < G0.nn
  bP : IsBox (G0.kind P)
  bQ : IsBox (G0.kind Q)
  ne : P ≠ Q
  gP : ∀ t, In01 F t → ∀ k, k < G0.nn → k ≠ P → k ≠ Q → (Fm t).py P ≠ (Fm t).py k
  gQ : ∀ t, In01 F t → ∀ k, k < G0.nn → k ≠ P → k ≠ Q → (Fm t).py Q ≠ (Fm t).py k
  lo0 : F.lt (G0.py P) (G0.py Q)
  hi1 : F.lt (G1.py Q) (G1.py P)

section Sw

variable {G0 G1 : Drw F S} {Fm : F.K → Drw F S} {P Q : Nat} (sw : Swap G0 G1 Fm P Q)
include sw

theorem tstar : ∃ t, F.lt F.R.zero t ∧ F.lt t F.R.one ∧ (Fm t).py P = (Fm t).py Q := by
  have ha : F.lt (sub F.R (G0.py P) (G0.py Q)) F.R.zero := by
    have := sub_pos F sw.lo0
    have h2 := F.add_lt _ _ (sub F.R (G0.py P) (G0.py Q)) this
    rw [show F.R.add F.R.zero (sub F.R (G0.py P) (G0.py Q)) = sub F.R (G0.py P) (G0.py Q) by lib_ring,
      show F.R.add (sub F.R (G0.py Q) (G0.py P)) (sub F.R (G0.py P) (G0.py Q)) = F.R.zero by lib_ring] at h2
    exact h2
  match ivt_lin F ha (sub_pos F sw.hi1) with
  | ⟨u, h0, h1, e⟩ => exact ⟨u, h0, h1, by
      rw [sw.fam.py, sw.fam.py]
      have e2 : sub F.R (lin F (G0.py P) (G1.py P) u) (lin F (G0.py Q) (G1.py Q) u) =
          lin F (sub F.R (G0.py P) (G0.py Q)) (sub F.R (G1.py P) (G1.py Q)) u := by unfold lin; lib_ring
      rw [← e2] at e
      calc lin F (G0.py P) (G1.py P) u
          = F.R.add (sub F.R (lin F (G0.py P) (G1.py P) u) (lin F (G0.py Q) (G1.py Q) u)) (lin F (G0.py Q) (G1.py Q) u) := by lib_ring
        _ = lin F (G0.py Q) (G1.py Q) u := by rw [e]; lib_ring⟩

/-- other nodes keep their height order with P and with Q -/
theorem keepP {k : Nat} (hk : k < G0.nn) (h1 : k ≠ P) (h2 : k ≠ Q) :
    (F.lt (G0.py k) (G0.py P) → ∀ t, In01 F t → F.lt ((Fm t).py k) ((Fm t).py P)) ∧
    (F.lt (G0.py P) (G0.py k) → ∀ t, In01 F t → F.lt ((Fm t).py P) ((Fm t).py k)) :=
  have hz : ∀ t, In01 F t → lin F (G0.py k) (G1.py k) t ≠ lin F (G0.py P) (G1.py P) t := fun t ht e =>
    sw.gP t ht k hk h1 h2 (by rw [sw.fam.py, sw.fam.py]; exact e.symm)
  ⟨fun h0 t ht => by rw [sw.fam.py, sw.fam.py]; exact lt_keep_at hz h0 t ht,
   fun h0 t ht => by rw [sw.fam.py, sw.fam.py]; exact lt_keep_at (fun t ht e => hz t ht e.symm) h0 t ht⟩

theorem keepQ {k : Nat} (hk : k < G0.nn) (h1 : k ≠ P) (h2 : k ≠ Q) :
    (F.lt (G0.py k) (G0.py Q) → ∀ t, In01 F t → F.lt ((Fm t).py k) ((Fm t).py Q)) ∧
    (F.lt (G0.py Q) (G0.py k) → ∀ t, In01 F t → F.lt ((Fm t).py Q) ((Fm t).py k)) :=
  have hz : ∀ t, In01 F t → lin F (G0.py k) (G1.py k) t ≠ lin F (G0.py Q) (G1.py Q) t := fun t ht e =>
    sw.gQ t ht k hk h1 h2 (by rw [sw.fam.py, sw.fam.py]; exact e.symm)
  ⟨fun h0 t ht => by rw [sw.fam.py, sw.fam.py]; exact lt_keep_at hz h0 t ht,
   fun h0 t ht => by rw [sw.fam.py, sw.fam.py]; exact lt_keep_at (fun t ht e => hz t ht e.symm) h0 t ht⟩

/-- no node height lies strictly between P and Q at the start -/
theorem gap0 {k : Nat} (hk : k < G0.nn) (h1 : k ≠ P) (h2 : k ≠ Q) (a : F.lt (G0.py P) (G0.py k))
    (b : F.lt (G0.py k) (G0.py Q)) : False :=
  match tstar sw with
  | ⟨t, t0, t1, e⟩ =>
    have x := (keepP sw hk h1 h2).2 a t (in_open t0 t1)
    have y := (keepQ sw hk h1 h2).1 b t (in_open t0 t1)
    by rw [e] at x; exact lt_asymm F x y

theorem keepP1 {k : Nat} (hk : k < G0.nn) (h1 : k ≠ P) (h2 : k ≠ Q) :
    (F.lt (G1.py k) (G1.py P) → F.lt (G0.py k) (G0.py P)) ∧ (F.lt (G1.py P) (G1.py k) → F.lt (G0.py P) (G0.py k)) := by
  have g0 := sw.gP F.R.zero in0 k hk h1 h2
  rw [pyF0 sw.fam, pyF0 sw.fam] at g0
  refine ⟨fun h => ?_, fun h => ?_⟩
  · match F.tri (G0.py k) (G0.py P) with
    | .inl h' => exact h'
    | .inr (.inl e) => exact absurd e.symm g0
    | .inr (.inr h') =>
      have := (keepP sw hk h1 h2).2 h' F.R.one in1
      rw [pyF1 sw.fam, pyF1 sw.fam] at this
      exact absurd h (lt_asymm F this)
  · match F.tri (G0.py P) (G0.py k) with
    | .inl h' => exact h'
    | .inr (.inl e) => exact absurd e g0
    | .inr (.inr h') =>
      have := (keepP sw hk h1 h2).1 h' F.R.one in1
      rw [pyF1 sw.fam, pyF1 sw.fam] at this
      exact absurd h (lt_asymm F this)

theorem keepQ1 {k : Nat} (hk : k < G0.nn) (h1 : k ≠ P) (h2 : k ≠ Q) :
    (F.lt (G1.py k) (G1.py Q) → F.lt (G0.py k) (G0.py Q)) ∧ (F.lt (G1.py Q) (G1.py k) → F.lt (G0.py Q) (G0.py k)) := by
  have g0 := sw.gQ F.R.zero in0 k hk h1 h2
  rw [pyF0 sw.fam, pyF0 sw.fam] at g0
  refine ⟨fun h => ?_, fun h => ?_⟩
  · match F.tri (G0.py k) (G0.py Q) with
    | .inl h' => exact h'
    | .inr (.inl e) => exact absurd e.symm g0
    | .inr (.inr h') =>
      have := (keepQ sw hk h1 h2).2 h' F.R.one in1
      rw [pyF1 sw.fam, pyF1 sw.fam] at this
      exact absurd h (lt_asymm F this)
  · match F.tri (G0.py Q) (G0.py k) with
    | .inl h' => exact h'
    | .inr (.inl e) => exact absurd e g0
    | .inr (.inr h') =>
      have := (keepQ sw hk h1 h2).1 h' F.R.one in1
      rw [pyF1 sw.fam, pyF1 sw.fam] at this
      exact absurd h (lt_asymm F this)

/-- no node height lies strictly between Q and P at the end -/
theorem gap1 {k : Nat} (hk : k < G0.nn) (h1 : k ≠ P) (h2 : k ≠ Q) (a : F.lt (G1.py Q) (G1.py k))
    (b : F.lt (G1.py k) (G1.py P)) : False :=
  lt_asymm F sw.lo0 (F.trans _ _ _ ((keepQ1 sw hk h1 h2).2 a) ((keepP1 sw hk h1 h2).1 b))

/-- no segment joins P and Q -/
theorem no_PQ {e : Nat × Nat} (he : Seg G0 e) : ¬ (e.1 = P ∧ hiN G0 e = Q) ∧ ¬ (e.1 = Q ∧ hiN G0 e = P) :=
  match tstar sw with
  | ⟨t, t0, t1, eq⟩ =>
    have hv := (sw.fam.valid t (in_open t0 t1)).prog e ((segF sw.fam t e).2 he)
    have hv' : F.lt ((Fm t).py e.1) ((Fm t).py (hiN G0 e)) := by unfold hiN at hv ⊢; rw [sw.fam.tgt] at hv; exact hv
    ⟨fun ⟨a, b⟩ => by rw [a, b, eq] at hv'; exact F.irr _ hv',
     fun ⟨a, b⟩ => by rw [a, b, eq] at hv'; exact F.irr _ hv'⟩

end Sw

end TP

end Found

#print axioms Found.TP.lt_from_end
#print axioms Found.TP.X_hi
#print axioms Found.TP.slab_lt
#print axioms Found.TP.tstar
#print axioms Found.TP.gap0
#print axioms Found.TP.gap1
#print axioms Found.TP.no_PQ
#print axioms Found.TP.pos_from_end
#print axioms Found.TP.neg_from_end
#print axioms Found.TP.X_aff
#print axioms Found.TP.X_lo
#print axioms Found.TP.in_open
#print axioms Found.TP.keepP
#print axioms Found.TP.keepQ
#print axioms Found.TP.keepP1
#print axioms Found.TP.keepQ1
