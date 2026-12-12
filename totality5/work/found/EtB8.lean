/-
  T209 (Lawvere–Mitchell), direction B, part 8. found/EtB8 — set
  constructions on candidate sets of an ETCS model:
  * the sum of two graphs (both embedded);
  * the extension of a graph G by an object Y of new nodes whose members
    are given by an internal relation τ from G to Y;
  * pairing, union, the empty set and the power set (new nodes for all
    points of P X, then collected).

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.EtB7

namespace Found

namespace ETB

namespace ETCS

variable (E : ETCS)

/-- the sum of two graphs -/
theorem sumG (K : CP.Classical') (G H : Gr E) :
    ∃ (G3 : Gr E) (ι1 : E.Hom G.X G3.X) (ι2 : E.Hom H.X G3.X),
      (∀ x, EqvR G G3 x (E.comp ι1 x)) ∧ (∀ y, EqvR H G3 y (E.comp ι2 y)) ∧ (WFG E G → WFG E H → WFG E G3) := by
  let X3 := E.coprod G.X H.X
  let φ : Fm E [E.prod X3 X3] :=
    .or (.ex G.X (.ex G.X (.and (.eq (.var (.s (.s .z))) (.pr (.ap E.i1 (.var (.s .z))) (.ap E.i1 (.var .z))))
          (edgeT E G (.var (.s .z)) (.var .z)))))
      (.ex H.X (.ex H.X (.and (.eq (.var (.s (.s .z))) (.pr (.ap E.i2 (.var (.s .z))) (.ap E.i2 (.var .z))))
          (edgeT E H (.var (.s .z)) (.var .z)))))
  match test1 E K φ with
  | ⟨χ, hχ⟩ =>
  let G3 : Gr E := ⟨X3, χ⟩
  have espec : ∀ p q, Edge E G3 p q ↔ (∃ y x, E.pair p q = E.pair (E.comp E.i1 y) (E.comp E.i1 x) ∧ Edge E G y x) ∨
      (∃ y x, E.pair p q = E.pair (E.comp E.i2 y) (E.comp E.i2 x) ∧ Edge E H y x) := fun p q => hχ _
  have e1r : ∀ z x, Edge E G3 z (E.comp E.i1 x) → ∃ y, z = E.comp E.i1 y ∧ Edge E G y x := fun z x h =>
    ((espec _ _).1 h).elim
      (fun ⟨y', x', e, hyx⟩ => have e' := pair_inj E e
        ⟨y', e'.1, by rw [i1_inj E _ _ e'.2]; exact hyx⟩)
      (fun ⟨_, _, e, _⟩ => (i1_ne_i2 E _ _ (pair_inj E e).2).elim)
  have e2r : ∀ z x, Edge E G3 z (E.comp E.i2 x) → ∃ y, z = E.comp E.i2 y ∧ Edge E H y x := fun z x h =>
    ((espec _ _).1 h).elim
      (fun ⟨_, _, e, _⟩ => (i1_ne_i2 E _ _ (pair_inj E e).2.symm).elim)
      (fun ⟨y', x', e, hyx⟩ => have e' := pair_inj E e
        ⟨y', e'.1, by rw [i2_inj E _ _ e'.2]; exact hyx⟩)
  exact ⟨G3, E.i1, E.i2,
    fun x => emb_eqv E K (G := G) (G' := G3) (E.i1 (B := H.X)) (fun y x h => (espec _ _).2 (.inl ⟨y, x, rfl, h⟩)) e1r x,
    fun y => emb_eqv E K (G := H) (G' := G3) (E.i2 (A := G.X)) (fun y x h => (espec _ _).2 (.inr ⟨y, x, rfl, h⟩)) e2r y,
    fun wG wH => wf_transfer E K (G := G) (H := H) (G' := G3) E.i1 E.i2 (cop_pt E K) e1r (fun z t hz => .inr (e2r z t hz)) wG wH⟩

/-- extension of a graph by new nodes with members given by τ -/
theorem extG (K : CP.Classical') (G : Gr E) (Y : E.Obj) (τ : E.Hom (E.prod G.X Y) E.Ω) :
    ∃ (G' : Gr E) (ι1 : E.Hom G.X G'.X) (ι2 : E.Hom Y G'.X), (∀ x, EqvR G G' x (E.comp ι1 x)) ∧
      (∀ t d, MemN E d ⟨G', E.comp ι2 t⟩ ↔ ∃ y, E.comp τ (E.pair y t) = E.tru ∧ Eqv E d ⟨G, y⟩) ∧ (WFG E G → WFG E G') := by
  let X' := E.coprod G.X Y
  let φ : Fm E [E.prod X' X'] :=
    .or (.ex G.X (.ex G.X (.and (.eq (.var (.s (.s .z))) (.pr (.ap E.i1 (.var (.s .z))) (.ap E.i1 (.var .z))))
          (edgeT E G (.var (.s .z)) (.var .z)))))
      (.ex G.X (.ex Y (.and (.eq (.var (.s (.s .z))) (.pr (.ap E.i1 (.var (.s .z))) (.ap E.i2 (.var .z))))
          (.tr (.ap τ (.pr (.var (.s .z)) (.var .z)))))))
  match test1 E K φ with
  | ⟨χ, hχ⟩ =>
  let G' : Gr E := ⟨X', χ⟩
  have espec : ∀ p q, Edge E G' p q ↔ (∃ y x, E.pair p q = E.pair (E.comp E.i1 y) (E.comp E.i1 x) ∧ Edge E G y x) ∨
      (∃ y t, E.pair p q = E.pair (E.comp E.i1 y) (E.comp E.i2 t) ∧ E.comp τ (E.pair y t) = E.tru) := fun p q => hχ _
  have e1r : ∀ z x, Edge E G' z (E.comp E.i1 x) → ∃ y, z = E.comp E.i1 y ∧ Edge E G y x := fun z x h =>
    ((espec _ _).1 h).elim
      (fun ⟨y', x', e, hyx⟩ => have e' := pair_inj E e
        ⟨y', e'.1, by rw [i1_inj E _ _ e'.2]; exact hyx⟩)
      (fun ⟨_, _, e, _⟩ => (i1_ne_i2 E _ _ (pair_inj E e).2).elim)
  have e2 : ∀ z t, Edge E G' z (E.comp E.i2 t) ↔ ∃ y, z = E.comp E.i1 y ∧ E.comp τ (E.pair y t) = E.tru := fun z t =>
    ⟨fun h => ((espec _ _).1 h).elim
      (fun ⟨_, _, e, _⟩ => (i1_ne_i2 E _ _ (pair_inj E e).2.symm).elim)
      (fun ⟨y, t', e, hy⟩ => have e' := pair_inj E e
        ⟨y, e'.1, by rw [i2_inj E _ _ e'.2]; exact hy⟩),
     fun ⟨y, ez, hy⟩ => (espec _ _).2 (.inr ⟨y, t, by rw [ez], hy⟩)⟩
  have emb : ∀ y, EqvR G G' y (E.comp E.i1 y) := fun y =>
    emb_eqv E K (G := G) (G' := G') (E.i1 (B := Y)) (fun y x h => (espec _ _).2 (.inl ⟨y, x, rfl, h⟩)) e1r y
  refine ⟨G', E.i1, E.i2, emb, fun t d => ⟨fun ⟨z, hz, hd⟩ => ?_, fun ⟨y, hy, hd⟩ => ?_⟩,
    fun wG => wf_transfer E K (G := G) (H := flat E Y) (G' := G') E.i1 E.i2 (cop_pt E K) e1r
      (fun z t hz => .inl (match (e2 z t).1 hz with
        | ⟨y, ez, _⟩ => ⟨y, ez⟩)) wG (flat_wf E Y)⟩
  · match (e2 z t).1 hz with
    | ⟨y, ez, hy⟩ =>
      refine ⟨y, hy, eqv_trans E K hd ?_⟩
      have : EqvR G' G z y := by rw [ez]; exact eqv_symm E K (emb y)
      exact this
  · exact ⟨E.comp E.i1 y, (e2 _ t).2 ⟨y, rfl, hy⟩, eqv_trans E K hd (emb y)⟩

/-- a test arrow for a formula in two variables -/
theorem test2 (K : CP.Classical') {A B : E.Obj} (φ : Fm E [E.prod A B]) :
    ∃ τ : E.Hom (E.prod A B) E.Ω, ∀ a b, E.comp τ (E.pair a b) = E.tru ↔ semE E φ (E.pair a b, ()) :=
  match test1 E K φ with
  | ⟨τ, h⟩ => ⟨τ, fun _ _ => h _⟩

/-! ## the axioms -/

theorem pairing (K : CP.Classical') (a b : Nd E) :
    ∃ c : Nd E, (∀ d, MemN E d c ↔ Eqv E d a ∨ Eqv E d b) ∧ (WFG E a.G → WFG E b.G → WFG E c.G) :=
  match sumG E K a.G b.G with
  | ⟨G3, ι1, ι2, h1, h2, w3⟩ =>
  match comprE E K (Γ := []) (A := G3.X) (.or (.eq (.var .z) (.cst (E.comp ι1 a.x))) (.eq (.var .z) (.cst (E.comp ι2 b.x)))) () with
  | ⟨S, hS⟩ =>
  match collect E K G3 S with
  | ⟨c, hc, wc⟩ => ⟨c, fun d => (hc d).trans
      ⟨fun ⟨y, hy, hd⟩ => ((hS y).1 hy).elim
        (fun e => .inl (eqv_trans E K hd (by
          have e' : y = E.comp ι1 a.x := e
          have : EqvR G3 a.G y a.x := by rw [e']; exact eqv_symm E K (h1 a.x)
          exact this)))
        (fun e => .inr (eqv_trans E K hd (by
          have e' : y = E.comp ι2 b.x := e
          have : EqvR G3 b.G y b.x := by rw [e']; exact eqv_symm E K (h2 b.x)
          exact this))),
       fun h => h.elim
        (fun ha => ⟨E.comp ι1 a.x, (hS _).2 (.inl rfl), eqv_trans E K ha (h1 a.x)⟩)
        (fun hb => ⟨E.comp ι2 b.x, (hS _).2 (.inr rfl), eqv_trans E K hb (h2 b.x)⟩)⟩,
      fun wa wb => wc (w3 wa wb)⟩

theorem union (K : CP.Classical') (a : Nd E) :
    ∃ c : Nd E, (∀ d, MemN E d c ↔ ∃ y, MemN E y a ∧ MemN E d y) ∧ (WFG E a.G → WFG E c.G) :=
  match comprE E K (Γ := []) (A := a.G.X) (.ex a.G.X (.and (edgeT E a.G (.var (.s .z)) (.var .z))
      (edgeT E a.G (.var .z) (.cst a.x)))) () with
  | ⟨S, hS⟩ =>
  match collect E K a.G S with
  | ⟨c, hc, wc⟩ => ⟨c, fun d => (hc d).trans
      ⟨fun ⟨z, hz, hd⟩ => match (hS z).1 hz with
        | ⟨y, hzy, hya⟩ => ⟨⟨a.G, y⟩, ⟨y, hya, eqv_refl E K a.G y⟩, ⟨z, hzy, hd⟩⟩,
       fun ⟨_, hya, hdy⟩ => match hya with
        | ⟨y0, hy0, ey⟩ => match memN_r E K ey hdy with
          | ⟨z, hz, hd⟩ => ⟨z, (hS z).2 ⟨y0, hz, hy0⟩, hd⟩⟩, wc⟩

theorem empty (K : CP.Classical') : ∃ c : Nd E, (∀ d, MemN E d c → False) ∧ WFG E c.G :=
  let G0 : Gr E := flat E E.one
  match comprE E K (Γ := []) (A := G0.X) .bot () with
  | ⟨S, hS⟩ =>
  match collect E K G0 S with
  | ⟨c, hc, wc⟩ => ⟨c, fun d h => match (hc d).1 h with
    | ⟨y, hy, _⟩ => (hS y).1 hy, wc (flat_wf E E.one)⟩

/-- d ⊆ a -/
def Sub (d a : Nd E) : Prop := ∀ e, MemN E e d → MemN E e a

theorem power (K : CP.Classical') (a : Nd E) : ∃ c : Nd E, (∀ d, MemN E d c ↔ Sub E d a) ∧ (WFG E a.G → WFG E c.G) := by
  match test2 E K (A := a.G.X) (B := P E a.G.X) (.and (memT E (.ap E.p1 (.var .z)) (.ap E.p2 (.var .z)))
      (edgeT E a.G (.ap E.p1 (.var .z)) (.cst a.x))) with
  | ⟨τ, hτ⟩ =>
  match extG E K a.G (P E a.G.X) τ with
  | ⟨G', ι1, ι2, emb, mem2, wG'⟩ =>
  have m2 : ∀ s d, MemN E d ⟨G', E.comp ι2 s⟩ ↔ ∃ y, (Mem E y s ∧ Edge E a.G y a.x) ∧ Eqv E d ⟨a.G, y⟩ :=
    fun s d => (mem2 s d).trans ⟨fun ⟨y, hy, hd⟩ => ⟨y, by
        have h := (hτ y s).1 hy
        show Mem E y s ∧ Edge E a.G y a.x
        have h' : (E.comp E.ev (E.pair (E.comp E.p2 (E.pair y s)) (E.comp E.p1 (E.pair y s))) = E.tru ∧
          E.comp a.G.R (E.pair (E.comp E.p1 (E.pair y s)) a.x) = E.tru) := h
        rw [E.p1_pair, E.p2_pair] at h'
        exact h', hd⟩,
      fun ⟨y, hy, hd⟩ => ⟨y, (hτ y s).2 (by
        show E.comp E.ev (E.pair (E.comp E.p2 (E.pair y s)) (E.comp E.p1 (E.pair y s))) = E.tru ∧
          E.comp a.G.R (E.pair (E.comp E.p1 (E.pair y s)) a.x) = E.tru
        rw [E.p1_pair, E.p2_pair]
        exact hy), hd⟩⟩
  match comprE E K (Γ := []) (A := G'.X) (.ex (P E a.G.X) (.eq (.var (.s .z)) (.ap ι2 (.var .z)))) () with
  | ⟨S, hS⟩ =>
  match collect E K G' S with
  | ⟨c, hc, wc⟩ =>
  refine ⟨c, fun d => (hc d).trans ⟨fun ⟨p, hp, hd⟩ => ?_, fun hsub => ?_⟩, fun wa => wc (wG' wa)⟩
  · match (hS p).1 hp with
    | ⟨s, es⟩ =>
      intro e he
      have hd' : Eqv E d ⟨G', E.comp ι2 s⟩ := by
        have es' : p = E.comp ι2 s := es
        have : EqvR d.G G' d.x (E.comp ι2 s) := by rw [← es']; exact hd
        exact this
      match (m2 s e).1 (memN_r E K hd' he) with
      | ⟨y, ⟨_, hya⟩, he'⟩ => exact ⟨y, hya, he'⟩
  · match largest E K d.G a.G with
    | ⟨L, _, hLm⟩ =>
    match comprE E K (Γ := []) (A := a.G.X) (.and (edgeT E a.G (.var .z) (.cst a.x))
        (.ex d.G.X (.and (edgeT E d.G (.var .z) (.cst d.x)) (memT E (.pr (.var .z) (.var (.s .z))) (.cst L))))) () with
    | ⟨s, hs⟩ =>
    have sm : ∀ y, Mem E y s ↔ Edge E a.G y a.x ∧ ∃ z, Edge E d.G z d.x ∧ EqvR d.G a.G z y := fun y =>
      (hs y).trans ⟨fun ⟨h1, z, h2, h3⟩ => ⟨h1, z, h2, (hLm z y).1 h3⟩, fun ⟨h1, z, h2, h3⟩ => ⟨h1, z, h2, (hLm z y).2 h3⟩⟩
    refine ⟨E.comp ι2 s, (hS _).2 ⟨s, rfl⟩, ext E K (fun e => ⟨fun he => ?_, fun he => ?_⟩)⟩
    · match hsub e he, he with
      | ⟨y0, hy0, ey⟩, ⟨z, hz, ez⟩ =>
        exact (m2 s e).2 ⟨y0, ⟨(sm y0).2 ⟨hy0, z, hz, eqv_trans E K (eqv_symm E K ez) ey⟩, hy0⟩, ey⟩
    · match (m2 s e).1 he with
      | ⟨y, ⟨hys, _⟩, ey⟩ => match (sm y).1 hys with
        | ⟨_, z, hz, ezy⟩ => exact ⟨z, hz, eqv_trans E K ey (eqv_symm E K ezy)⟩

end ETCS

end ETB

end Found

#print axioms Found.ETB.ETCS.sumG
#print axioms Found.ETB.ETCS.extG
#print axioms Found.ETB.ETCS.test2
#print axioms Found.ETB.ETCS.pairing
#print axioms Found.ETB.ETCS.union
#print axioms Found.ETB.ETCS.empty
#print axioms Found.ETB.ETCS.power
