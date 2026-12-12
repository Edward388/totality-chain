/-
  T209 (Lawvere–Mitchell), direction B, part 12. found/EtB12 — the axiom of
  choice for candidate sets of an ETCS model: a set a of nonempty, pairwise
  disjoint sets has a choice set. The members of a are replaced by their
  bisimilarity classes (points of P X); the projection from the object of
  pairs (class, element) onto the object of classes is onto on points, so
  it splits by the choice axiom of ETCS; the chosen elements are collected.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.EtB11

namespace Found

namespace ETB

namespace ETCS

variable (E : ETCS)

theorem choice_model (K : CP.Classical') (a : Nd E) (hne : ∀ u, MemN E u a → ∃ z, MemN E z u)
    (hdis : ∀ u v, MemN E u a → MemN E v a → (∃ z, MemN E z u ∧ MemN E z v) → Eqv E u v) :
    ∃ c : Nd E, (∀ u, MemN E u a → ∃ z, MemN E z u ∧ MemN E z c ∧ ∀ z', MemN E z' u → MemN E z' c → Eqv E z' z) ∧
      (WFG E a.G → WFG E c.G) := by
  let G := a.G
  let X := G.X
  let L := Lc E K G G
  -- the class map
  match compr E (C := X) (A := X) (int_of_test E (C := E.prod X X) (φ := memT E (.pr (.ap E.p2 (.var .z)) (.ap E.p1 (.var .z))) (.cst L)) K) with
  | ⟨cls, hcls⟩ =>
  have clsm : ∀ y y', Mem E y' (E.comp cls y) ↔ EqvR G G y' y := fun y y' => (hcls y y').trans (by
    show E.comp E.ev (E.pair L (E.pair (E.comp E.p2 (E.pair y y')) (E.comp E.p1 (E.pair y y')))) = E.tru ↔ _
    rw [E.p1_pair, E.p2_pair]
    exact Lc_spec E K G G y' y)
  have cls_eq : ∀ y y', EqvR G G y y' → E.comp cls y = E.comp cls y' := fun y y' e =>
    pext E K (fun w => (clsm y w).trans ((Iff.intro (fun h => eqv_trans E K h e)
      (fun h => eqv_trans E K h (eqv_symm E K e))).trans (clsm y' w).symm))
  have cls_inv : ∀ y y', E.comp cls y = E.comp cls y' → EqvR G G y y' := fun y y' e =>
    (clsm y' y).1 (by rw [← e]; exact (clsm y y).2 (eqv_refl E K G y))
  -- the object of classes of members
  match sub_obj E (int_of_test E (C := P E X) (φ := .ex X (.and (edgeT E G (.var .z) (.cst a.x))
      (.eq (.var (.s .z)) (.ap cls (.var .z))))) K) with
  | ⟨SQ, mQ, mQm, hQ, fQ⟩ =>
  -- the object of pairs (class, element)
  match sub_obj E (int_of_test E (C := E.prod (P E X) X) (φ := .ex X (.and (edgeT E G (.var .z) (.cst a.x))
      (.and (.eq (.ap E.p1 (.var (.s .z))) (.ap cls (.var .z))) (edgeT E G (.ap E.p2 (.var (.s .z))) (.var .z))))) K) with
  | ⟨SD, mD, _, hD, _⟩ =>
  have dpt : ∀ d, ∃ y, Edge E G y a.x ∧ E.comp E.p1 (E.comp mD d) = E.comp cls y ∧
      Edge E G (E.comp E.p2 (E.comp mD d)) y := fun d => (hD _).2 ⟨d, rfl⟩
  -- the projection onto classes, onto on points, split
  match fQ (E.comp E.p1 mD) (fun d => match dpt d with
      | ⟨y, h1, h2, _⟩ => ⟨y, h1, by rw [← E.assoc]; exact h2⟩) with
  | ⟨π, hπ⟩ =>
  have onto : ∀ t : E.Hom E.one SQ, ∃ d, E.comp π d = t := by
    intro t
    match (hQ (E.comp mQ t)).2 ⟨t, rfl⟩ with
    | ⟨y, hy, ey⟩ =>
    match hne ⟨G, y⟩ ⟨y, hy, eqv_refl E K G y⟩ with
    | ⟨_, z, hz, _⟩ =>
    have hzD : semE E (Γ := [E.prod (P E X) X]) (.ex X (.and (edgeT E G (.var .z) (.cst a.x))
        (.and (.eq (.ap E.p1 (.var (.s .z))) (.ap cls (.var .z))) (edgeT E G (.ap E.p2 (.var (.s .z))) (.var .z)))))
        (E.pair (E.comp mQ t) z, ()) := by
      refine ⟨y, hy, ?_, ?_⟩
      · show E.comp E.p1 (E.pair (E.comp mQ t) z) = E.comp cls y
        rw [E.p1_pair]; exact ey
      · show E.comp G.R (E.pair (E.comp E.p2 (E.pair (E.comp mQ t) z)) y) = E.tru
        rw [E.p2_pair]; exact hz
    obtain ⟨d, hd⟩ := (hD _).1 hzD
    exact ⟨d, mQm _ _ (by rw [E.assoc, hπ, ← E.assoc, hd, E.p1_pair])⟩
  match split_of_surj E π onto with
  | ⟨sec, hsec⟩ =>
  have qt : ∀ t : E.Hom E.one SQ, E.comp mQ t = E.comp E.p1 (E.comp mD (E.comp sec t)) := fun t => by
    have : E.comp mQ t = E.comp mQ (E.comp (E.comp π sec) t) := by rw [hsec, E.id_l]
    rw [this, ← E.assoc π, E.assoc mQ, hπ, ← E.assoc]
  let ch : E.Hom SQ X := E.comp E.p2 (E.comp mD sec)
  have chp : ∀ t : E.Hom E.one SQ, ∃ y, Edge E G y a.x ∧ E.comp mQ t = E.comp cls y ∧ Edge E G (E.comp ch t) y := fun t =>
    match dpt (E.comp sec t) with
    | ⟨y, h1, h2, h3⟩ => ⟨y, h1, by rw [qt]; exact h2, by
        show Edge E G (E.comp (E.comp E.p2 (E.comp mD sec)) t) y
        rw [← E.assoc, ← E.assoc]; exact h3⟩
  -- the choice set
  match comprE E K (Γ := []) (A := X) (.ex SQ (.eq (.var (.s .z)) (.ap ch (.var .z)))) () with
  | ⟨S, hS⟩ =>
  match collect E K G S with
  | ⟨c, hc, wc⟩ =>
  refine ⟨c, fun u ⟨y0, hy0, eu⟩ => ?_, wc⟩
  match (hQ (E.comp cls y0)).1 ⟨y0, hy0, rfl⟩ with
  | ⟨t0, ht0⟩ =>
  match chp t0 with
  | ⟨y, _, e1, hz⟩ =>
  have eyy : EqvR G G y y0 := cls_inv y y0 (e1.symm.trans ht0)
  have z_in_y0 : MemN E ⟨G, E.comp ch t0⟩ ⟨G, y0⟩ := memN_r E K (b := ⟨G, y⟩) eyy ⟨_, hz, eqv_refl E K G _⟩
  refine ⟨⟨G, E.comp ch t0⟩, memN_r E K (eqv_symm E K eu) z_in_y0, (hc _).2 ⟨E.comp ch t0, (hS (E.comp ch t0)).2 ⟨t0, rfl⟩, eqv_refl E K G _⟩,
    fun z' hz'u hz'c => ?_⟩
  match (hc z').1 hz'c with
  | ⟨z1, hz1S, ez1⟩ =>
  match (hS z1).1 hz1S with
  | ⟨t1, e⟩ =>
  have e' : z1 = E.comp ch t1 := e
  match chp t1 with
  | ⟨y1, hy1, e2, hz1⟩ =>
  have z'y1 : MemN E z' ⟨G, y1⟩ := ⟨E.comp ch t1, hz1, by rw [← e']; exact ez1⟩
  have euv : Eqv E u ⟨G, y1⟩ := hdis u ⟨G, y1⟩ ⟨y0, hy0, eu⟩ ⟨y1, hy1, eqv_refl E K G y1⟩ ⟨z', hz'u, z'y1⟩
  have ey : EqvR G G y0 y1 := eqv_trans E K (eqv_symm E K eu) euv
  have et : t1 = t0 := mQm _ _ (by rw [e2, ht0]; exact (cls_eq y0 y1 ey).symm)
  have : Eqv E z' ⟨G, E.comp ch t1⟩ := by rw [← e']; exact ez1
  rw [et] at this
  exact this

end ETCS

end ETB

end Found

#print axioms Found.ETB.ETCS.choice_model
