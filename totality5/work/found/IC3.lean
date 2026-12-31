/-
  T153 ((infinity,1)-categories), part 3. found/IC3 — equivalences and
  infinity-groupoids: an edge of a quasi-category is an equivalence when it
  is invertible in the homotopy category; in any setoid category a map with a
  left and a right inverse is invertible; in a Kan complex the outer horns
  Lambda^2_0 and Lambda^2_2 give left and right inverses, so the homotopy
  category of a Kan complex is a groupoid (Kan complexes are
  infinity-groupoids).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC2

namespace Found

namespace IC

open Simp

universe w

/-- a map with a left and a right inverse: the left inverse is two-sided -/
theorem ECat.inv_of_lr {C : ECat.{u, v}} {a b : C.Ob} (f : C.Hom a b) (g h : C.Hom b a)
    (hg : C.heq (C.comp f g) (C.id a)) (hh : C.heq (C.comp h f) (C.id b)) :
    C.heq g h ∧ C.heq (C.comp g f) (C.id b) :=
  have e : C.heq g h :=
    C.htrans (C.hsymm (C.id_comp g)) (C.htrans (C.comp_resp (C.hsymm hh) (C.hrefl g))
      (C.htrans (C.assoc h f g) (C.htrans (C.comp_resp (C.hrefl h) hg) (C.comp_id h))))
  ⟨e, C.htrans (C.comp_resp e (C.hrefl f)) hh⟩

/-- isomorphisms of a setoid category -/
def ECat.IsIso {C : ECat.{u, v}} {a b : C.Ob} (f : C.Hom a b) : Prop :=
  ∃ g : C.Hom b a, C.heq (C.comp f g) (C.id a) ∧ C.heq (C.comp g f) (C.id b)

/-- groupoids: every map is an isomorphism -/
def ECat.Groupoid (C : ECat.{u, v}) : Prop := ∀ {a b : C.Ob} (f : C.Hom a b), ECat.IsIso f

variable {X : SSet.{w}}

/-- the outer horn Lambda^2_0 with d1 = a, d2 = b -/
def h20 (a b : (E X).car) (e : (V X).eqv (dd X 1 b) (dd X 1 a)) : Horn X 0 0 where
  x i := match i with
    | 0 => a
    | 1 => a
    | _ + 2 => b
  compat i j hij hj hi hj1 := match i, j, hij, hj, hi, hj1 with
    | 0, _, _, _, h, _ => absurd rfl h
    | 1, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero 0)
    | 1, 1, _, _, _, _ => e
    | 1, _ + 2, _, h, _, _ => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
    | _ + 2, _, h, hj, _, _ => absurd (Nat.le_of_succ_le_succ (Nat.le_trans h hj)) (Nat.not_succ_le_zero _)

/-- the outer horn Lambda^2_2 with d0 = a, d1 = b -/
def h22 (a b : (E X).car) (e : (V X).eqv (dd X 0 b) (dd X 0 a)) : Horn X 0 2 where
  x i := match i with
    | 0 => a
    | 1 => b
    | _ + 2 => a
  compat i j hij hj hi hj1 := match i, j, hij, hj, hi, hj1 with
    | 0, 0, _, _, _, _ => e
    | 0, 1, _, _, _, h => absurd rfl h
    | 1, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero 0)
    | 1, 1, _, _, _, h => absurd rfl h
    | 0, _ + 2, _, h, _, _ => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
    | 1, _ + 2, _, h, _, _ => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
    | _ + 2, _, h, hj, _, _ => absurd (Nat.le_of_succ_le_succ (Nat.le_trans h hj)) (Nat.not_succ_le_zero _)

theorem ne10 : (1 : Nat) ≠ 0 := fun h => Nat.noConfusion h
theorem ne20 : (2 : Nat) ≠ 0 := fun h => Nat.noConfusion h

variable (hK : Kan X)

include hK in
/-- in a Kan complex every edge has a left inverse up to homotopy: g with Tri f g id -/
theorem kan_left {x y : (V X).car} (f : Mor x y) : ∃ g : Mor y x, Tri X f.1 g.1 (idv X x) :=
  match hK 0 0 (Nat.zero_le 2) (h20 (idv X x) f.1 ((V X).trans f.2.1 ((V X).symm (d1_idv X x)))) with
  | ⟨σ, hσ⟩ =>
    have f1 := hσ 1 (Nat.le_succ 1) ne10
    have f2 := hσ 2 (Nat.le_refl 2) ne20
    ⟨⟨dd X 0 σ,
        (V X).trans ((V X).symm (dd_dd X (Nat.zero_le 1) σ)) ((V X).trans (X.map_eqv (face 0 0) f2) f.2.2),
        (V X).trans ((V X).symm (dd_dd X (Nat.le_refl 0) σ))
          ((V X).trans (X.map_eqv (face 0 0) f1) (d0_idv X x))⟩,
      ⟨σ, f2, (E X).refl _, f1⟩⟩

include hK in
/-- in a Kan complex every edge has a right inverse up to homotopy: h with Tri h f id -/
theorem kan_right {x y : (V X).car} (f : Mor x y) : ∃ h : Mor y x, Tri X h.1 f.1 (idv X y) :=
  match hK 0 2 (Nat.le_refl 2) (h22 f.1 (idv X y) ((V X).trans (d0_idv X y) ((V X).symm f.2.2))) with
  | ⟨σ, hσ⟩ =>
    have f0 := hσ 0 (Nat.zero_le 2) ne02
    have f1 := hσ 1 (Nat.le_succ 1) ne12
    ⟨⟨dd X 2 σ,
        (V X).trans (dd_dd X (Nat.le_refl 1) σ) ((V X).trans (X.map_eqv (face 0 1) f1) (d1_idv X y)),
        (V X).trans (dd_dd X (Nat.zero_le 1) σ) ((V X).trans (X.map_eqv (face 0 1) f0) f.2.1)⟩,
      ⟨σ, (E X).refl _, f0, f1⟩⟩

variable (c2 : (h : Horn X 0 1) → { σ // Fills h σ })

/-- equivalences of a quasi-category: edges invertible in the homotopy category -/
def IsEquiv (hQ : Quasi X) {x y : (V X).car} (f : Mor x y) : Prop := ECat.IsIso (C := hCat hQ c2) f

/-- infinity-groupoids: quasi-categories all of whose edges are equivalences -/
def InfGpd (hQ : Quasi X) : Prop := ECat.Groupoid (hCat hQ c2)

include hK in
/-- Kan complexes are infinity-groupoids -/
theorem kan_infGpd : InfGpd c2 (kan_quasi hK) := fun {x y} f =>
  match kan_left hK f, kan_right hK f with
  | ⟨g, tg⟩, ⟨h, th⟩ =>
    have hg : (hCat (kan_quasi hK) c2).heq ((hCat (kan_quasi hK) c2).comp f g) ((hCat (kan_quasi hK) c2).id x) :=
      tri_uniq (kan_quasi hK) g.2.2 (compS_tri c2 f g) tg
    have hh : (hCat (kan_quasi hK) c2).heq ((hCat (kan_quasi hK) c2).comp h f) ((hCat (kan_quasi hK) c2).id y) :=
      tri_uniq (kan_quasi hK) f.2.2 (compS_tri c2 h f) th
    ⟨g, hg, (ECat.inv_of_lr (C := hCat (kan_quasi hK) c2) f g h hg hh).2⟩

end IC

end Found

#print axioms Found.IC.ECat.inv_of_lr
#print axioms Found.IC.kan_left
#print axioms Found.IC.kan_right
#print axioms Found.IC.kan_infGpd
#print axioms Found.IC.ne10
#print axioms Found.IC.ne20
