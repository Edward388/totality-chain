/-
  T209 (Lawvere–Mitchell), direction B, part 7. found/EtB7 — building
  candidate sets in an ETCS model:
  * internal relations from formulas (edge relations of new graphs);
  * an arrow that preserves edges and reflects them below its image keeps
    nodes equivalent;
  * well-founded graphs; a graph covered by two well-founded graphs with
    the right shape of edges is well-founded;
  * collection: for a graph G and an internal subset S of its nodes there
    is a node whose members are exactly the nodes of S (new root on
    G + 1, with edges from S to the root); it keeps well-foundedness.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.EtB6

namespace Found

namespace ETB

namespace ETCS

variable (E : ETCS)

theorem pair_inj {A B : E.Obj} {a a' : E.Hom E.one A} {b b' : E.Hom E.one B} (h : E.pair a b = E.pair a' b') :
    a = a' ∧ b = b' :=
  ⟨by rw [← E.p1_pair a b, h, E.p1_pair], by rw [← E.p2_pair a b, h, E.p2_pair]⟩

/-- a test arrow for a formula in one variable -/
theorem test1 (K : CP.Classical') {C : E.Obj} (φ : Fm E [C]) :
    ∃ χ : E.Hom C E.Ω, ∀ p, E.comp χ p = E.tru ↔ semE E φ (p, ()) :=
  match int_semE E K φ with
  | ⟨χ, e⟩ => ⟨E.comp χ (E.pair (E.bang C) (E.id C)), fun p => by
      have h1 : E.comp (E.comp χ (E.pair (E.bang C) (E.id C))) p = E.comp χ (E.comp (E.pair (E.bang C) (E.id C)) p) :=
        (E.assoc _ _ _).symm
      have h2 : E.comp (E.pair (E.bang C) (E.id C)) p = E.pair (E.id E.one) p := by
        rw [pair_comp, bang_comp, bang_one, E.id_l]
      have h3 : E.comp χ (E.comp (E.pair (E.bang C) (E.id C)) p) = E.comp χ (E.pair (E.id E.one) p) :=
        congrArg (fun k => E.comp χ k) h2
      rw [h1, h3]
      exact (e (p, ())).symm⟩

/-- the subobject of an internal predicate, with factorization -/
theorem sub_obj {A : E.Obj} {Q : E.Hom E.one A → Prop} (hQ : Int E Q) :
    ∃ (S : E.Obj) (m : E.Hom S A), Mono E m ∧ (∀ x, Q x ↔ ∃ y, E.comp m y = x) ∧
      ∀ {B : E.Obj} (g : E.Hom B A), (∀ b, Q (E.comp g b)) → ∃ k, E.comp m k = g :=
  match hQ with
  | ⟨χ, hχ⟩ => ⟨_, E.eqm χ (E.comp E.tru (E.bang A)), fun f g e => E.eqm_mono _ _ f g e, fun x =>
    ⟨fun hx => E.eq_lift _ _ x (by rw [tru_bang_pt E x]; exact (hχ x).1 hx),
     fun ⟨y, hy⟩ => (hχ x).2 (by
        rw [← hy, E.assoc, E.eq_comm, ← E.assoc, ← E.assoc, bang_comp, tru_one])⟩,
    fun g hg => E.eq_lift _ _ g (E.wp _ _ (fun b => by
      rw [← E.assoc, ← E.assoc, ← E.assoc, bang_comp, tru_one]
      exact (hχ _).1 (hg b)))⟩

theorem int_of_test {C : E.Obj} {φ : Fm E [C]} (K : CP.Classical') : Int E (fun p => semE E φ (p, ())) :=
  match test1 E K φ with
  | ⟨χ, h⟩ => ⟨χ, fun p => (h p).symm⟩

/-- an edge-preserving arrow reflecting edges below its image keeps nodes equivalent -/
theorem emb_eqv (K : CP.Classical') {G G' : Gr E} (ι : E.Hom G.X G'.X)
    (hp : ∀ y x, Edge E G y x → Edge E G' (E.comp ι y) (E.comp ι x))
    (hr : ∀ z x, Edge E G' z (E.comp ι x) → ∃ y, z = E.comp ι y ∧ Edge E G y x) (x : E.Hom E.one G.X) :
    EqvR G G' x (E.comp ι x) :=
  match comprE E K (Γ := []) (A := E.prod G.X G'.X) (.eq (.ap ι (.ap E.p1 (.var .z))) (.ap E.p2 (.var .z))) () with
  | ⟨B, hB⟩ =>
    have bm : ∀ a b, Mem E (E.pair a b) B ↔ E.comp ι a = b := fun a b => (hB _).trans (by
      show E.comp ι (E.comp E.p1 (E.pair a b)) = E.comp E.p2 (E.pair a b) ↔ _
      rw [E.p1_pair, E.p2_pair])
    ⟨B, fun a b hab =>
      have e := (bm a b).1 hab
      ⟨fun a' ha' => ⟨E.comp ι a', by rw [← e]; exact hp a' a ha', (bm _ _).2 rfl⟩,
       fun b' hb' => match hr b' a (by rw [e]; exact hb') with
        | ⟨y, hy, hya⟩ => ⟨y, hya, (bm _ _).2 hy.symm⟩⟩, (bm _ _).2 rfl⟩

/-- every nonempty internal subset has a minimal node -/
def WFG (G : Gr E) : Prop :=
  ∀ S : E.Hom E.one (P E G.X), (∃ y, Mem E y S) → ∃ y, Mem E y S ∧ ∀ z, Edge E G z y → Mem E z S → False

/-- a graph without edges -/
def flat (Y : E.Obj) : Gr E := ⟨Y, E.comp (fls E) (E.bang _)⟩

theorem flat_edge (Y : E.Obj) (y t : E.Hom E.one Y) : Edge E (flat E Y) y t → False := fun h =>
  fls_ne E (by
    have h' : E.comp (E.comp (fls E) (E.bang (E.prod Y Y))) (E.pair y t) = E.tru := h
    rw [const_pt] at h'; exact h')

theorem flat_wf (Y : E.Obj) : WFG E (flat E Y) := fun _ ⟨y, hy⟩ => ⟨y, hy, fun z hz _ => flat_edge E Y z y hz⟩

/-- well-foundedness of a graph covered by two well-founded graphs -/
theorem wf_transfer (K : CP.Classical') {G H G' : Gr E} (ι1 : E.Hom G.X G'.X) (ι2 : E.Hom H.X G'.X)
    (cover : ∀ p : E.Hom E.one G'.X, (∃ x, p = E.comp ι1 x) ∨ (∃ t, p = E.comp ι2 t))
    (h1 : ∀ (z : E.Hom E.one G'.X) (x : E.Hom E.one G.X), Edge E G' z (E.comp ι1 x) → ∃ y, z = E.comp ι1 y ∧ Edge E G y x)
    (h2 : ∀ (z : E.Hom E.one G'.X) (t : E.Hom E.one H.X), Edge E G' z (E.comp ι2 t) → (∃ y, z = E.comp ι1 y) ∨ (∃ y, z = E.comp ι2 y ∧ Edge E H y t))
    (wG : WFG E G) (wH : WFG E H) : WFG E G' := by
  intro S ⟨p0, hp0⟩
  match comprE E K (Γ := []) (A := G.X) (memT E (.ap ι1 (.var .z)) (.cst S)) () with
  | ⟨S1, hS1⟩ =>
  have s1 : ∀ x, Mem E x S1 ↔ Mem E (E.comp ι1 x) S := fun x => hS1 x
  refine (K.lem (∃ x, Mem E x S1)).elim (fun ne1 => ?_) (fun no1 => ?_)
  · match wG S1 ne1 with
    | ⟨x, hx, hmin⟩ =>
      exact ⟨E.comp ι1 x, (s1 x).1 hx, fun z hz hzS => match h1 z x hz with
        | ⟨y, ez, hyx⟩ => hmin y hyx ((s1 y).2 (by rw [← ez]; exact hzS))⟩
  · match comprE E K (Γ := []) (A := H.X) (memT E (.ap ι2 (.var .z)) (.cst S)) () with
    | ⟨S2, hS2⟩ =>
    have s2 : ∀ t, Mem E t S2 ↔ Mem E (E.comp ι2 t) S := fun t => hS2 t
    have ne2 : ∃ t, Mem E t S2 := (cover p0).elim
      (fun ⟨x, ex⟩ => (no1 ⟨x, (s1 x).2 (by rw [← ex]; exact hp0)⟩).elim)
      (fun ⟨t, et⟩ => ⟨t, (s2 t).2 (by rw [← et]; exact hp0)⟩)
    match wH S2 ne2 with
    | ⟨t, ht, hmin⟩ =>
      exact ⟨E.comp ι2 t, (s2 t).1 ht, fun z hz hzS => (h2 z t hz).elim
        (fun ⟨y, ey⟩ => no1 ⟨y, (s1 y).2 (by rw [← ey]; exact hzS)⟩)
        (fun ⟨y, ey, hyt⟩ => hmin y hyt ((s2 y).2 (by rw [← ey]; exact hzS)))⟩

/-- the root point of 1 -/
def star : E.Hom E.one E.one := E.id E.one

/-- collection: a node whose members are the nodes of an internal subset -/
theorem collect (K : CP.Classical') (G : Gr E) (S : E.Hom E.one (P E G.X)) :
    ∃ c : Nd E, (∀ d, MemN E d c ↔ ∃ y, Mem E y S ∧ Eqv E d ⟨G, y⟩) ∧ (WFG E G → WFG E c.G) := by
  let X' := E.coprod G.X E.one
  let φ : Fm E [E.prod X' X'] :=
    .or (.ex G.X (.ex G.X (.and (.eq (.var (.s (.s .z))) (.pr (.ap E.i1 (.var (.s .z))) (.ap E.i1 (.var .z))))
          (edgeT E G (.var (.s .z)) (.var .z)))))
      (.ex G.X (.and (.eq (.var (.s .z)) (.pr (.ap E.i1 (.var .z)) (.cst (E.comp E.i2 (star E)))))
          (memT E (.var .z) (.cst S))))
  match test1 E K φ with
  | ⟨χ, hχ⟩ =>
  let G' : Gr E := ⟨X', χ⟩
  have espec : ∀ p q, Edge E G' p q ↔ (∃ y x, E.pair p q = E.pair (E.comp E.i1 y) (E.comp E.i1 x) ∧ Edge E G y x) ∨
      (∃ y, E.pair p q = E.pair (E.comp E.i1 y) (E.comp E.i2 (star E)) ∧ Mem E y S) := fun p q => hχ _
  have e11 : ∀ y x, Edge E G' (E.comp E.i1 y) (E.comp E.i1 x) ↔ Edge E G y x := fun y x =>
    ⟨fun h => ((espec _ _).1 h).elim
      (fun ⟨y', x', e, hyx⟩ => by
        have e' := pair_inj E e
        rw [i1_inj E _ _ e'.1, i1_inj E _ _ e'.2]; exact hyx)
      (fun ⟨_, e, _⟩ => (i1_ne_i2 E _ _ (pair_inj E e).2).elim),
     fun h => (espec _ _).2 (.inl ⟨y, x, rfl, h⟩)⟩
  have e1r : ∀ z x, Edge E G' z (E.comp E.i1 x) → ∃ y, z = E.comp E.i1 y ∧ Edge E G y x := fun z x h =>
    ((espec _ _).1 h).elim
      (fun ⟨y', x', e, hyx⟩ =>
        have e' := pair_inj E e
        ⟨y', e'.1, by rw [i1_inj E _ _ e'.2]; exact hyx⟩)
      (fun ⟨_, e, _⟩ => (i1_ne_i2 E _ _ (pair_inj E e).2).elim)
  have e2 : ∀ z, Edge E G' z (E.comp E.i2 (star E)) ↔ ∃ y, z = E.comp E.i1 y ∧ Mem E y S := fun z =>
    ⟨fun h => ((espec _ _).1 h).elim
      (fun ⟨_, _, e, _⟩ => (i1_ne_i2 E _ _ (pair_inj E e).2.symm).elim)
      (fun ⟨y, e, hy⟩ => ⟨y, (pair_inj E e).1, hy⟩),
     fun ⟨y, ez, hy⟩ => (espec _ _).2 (.inr ⟨y, by rw [ez], hy⟩)⟩
  have emb : ∀ y, EqvR G G' y (E.comp E.i1 y) := fun y =>
    emb_eqv E K (G := G) (G' := G') (E.i1 (B := E.one)) (fun y x h => (e11 y x).2 h) e1r y
  refine ⟨⟨G', E.comp E.i2 (star E)⟩, fun d => ⟨fun ⟨z, hz, hd⟩ => ?_, fun ⟨y, hy, hd⟩ => ?_⟩,
    fun wG => wf_transfer E K (G := G) (H := flat E E.one) (G' := G') E.i1 E.i2 (fun p => cop_pt E K p) e1r
      (fun z t hz => .inl (match t, (show t = star E from one_pt E t) with
        | _, rfl => match (e2 z).1 hz with
          | ⟨y, ez, _⟩ => ⟨y, ez⟩)) wG (flat_wf E E.one)⟩
  · match (e2 z).1 hz with
    | ⟨y, ez, hy⟩ =>
      refine ⟨y, hy, eqv_trans E K hd ?_⟩
      have : EqvR G' G z y := by rw [ez]; exact eqv_symm E K (emb y)
      exact this
  · exact ⟨E.comp E.i1 y, (e2 _).2 ⟨y, rfl, hy⟩, eqv_trans E K hd (emb y)⟩

end ETCS

end ETB

end Found

#print axioms Found.ETB.ETCS.pair_inj
#print axioms Found.ETB.ETCS.test1
#print axioms Found.ETB.ETCS.sub_obj
#print axioms Found.ETB.ETCS.int_of_test
#print axioms Found.ETB.ETCS.emb_eqv
#print axioms Found.ETB.ETCS.flat_edge
#print axioms Found.ETB.ETCS.flat_wf
#print axioms Found.ETB.ETCS.wf_transfer
#print axioms Found.ETB.ETCS.collect
