/-
  Shared tool R1 (reflection), meta point. found/Refl1 — the cumulative
  hierarchy on Aczel's trees V (found/Mostowski), indexed by trees used as
  ordinals (only their rank matters):
  * Vlev (sup I f) = ⋃ᵢ P(Vlev (f i));
  * membership in a level: x ∈ Vlev (sup I f) iff x ⊆ Vlev (f i) for some i;
  * every level is transitive, levels of children are included in the level
    of the parent, every set is included in its own level, and every set is
    a member of the level of its singleton.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: impredicative Prop (power sets of trees).
-/
import found.IZF

namespace Found

namespace RF

open WF

universe u

/-- x ⊆ y -/
def Subs (x y : V.{u}) : Prop := ∀ z, Mem z x → Mem z y

/-- the cumulative hierarchy -/
def Vlev : V.{u} → V.{u}
  | .sup I f => IZF.union (.sup I (fun i => IZF.power (Vlev (f i))))

theorem mem_Vlev (I : Type u) (f : I → V.{u}) (x : V.{u}) :
    Mem x (Vlev (.sup I f)) ↔ ∃ i, Subs x (Vlev (f i)) :=
  ⟨fun h => match (IZF.union_spec _ x).1 h with
    | ⟨_, ⟨i, e⟩, hx⟩ => ⟨i, (IZF.power_spec _ x).1 (mem_resp_right hx e)⟩,
   fun ⟨i, hs⟩ => (IZF.union_spec _ x).2 ⟨IZF.power (Vlev (f i)), ⟨i, eq_refl _⟩, (IZF.power_spec _ x).2 hs⟩⟩

theorem subs_resp {x x' y : V.{u}} (e : Eq' x x') (h : Subs x y) : Subs x' y := fun z m =>
  h z (mem_resp_right m (eq_symm _ _ e))

/-- every level is transitive -/
theorem trans_Vlev : (b : V.{u}) → ∀ x y, Mem y x → Mem x (Vlev b) → Mem y (Vlev b)
  | .sup I f, x, y, hy, hx => match (mem_Vlev I f x).1 hx with
    | ⟨i, hs⟩ =>
      have hyi : Mem y (Vlev (f i)) := hs y hy
      (mem_Vlev I f y).2 ⟨i, fun z hz => trans_Vlev (f i) y z hz hyi⟩

/-- the level of a child is included in the level of the parent -/
theorem child_sub (I : Type u) (f : I → V.{u}) (i : I) : Subs (Vlev (f i)) (Vlev (.sup I f)) := fun y hy =>
  (mem_Vlev I f y).2 ⟨i, fun z hz => trans_Vlev (f i) y z hz hy⟩

/-- every set is included in its level -/
theorem sub_Vlev : (x : V.{u}) → Subs x (Vlev x)
  | .sup I f => fun z ⟨i, e⟩ => (mem_Vlev I f z).2 ⟨i, subs_resp (eq_symm _ _ e) (sub_Vlev (f i))⟩

/-- the singleton tree {y} -/
def sgl (y : V.{u}) : V.{u} := .sup PUnit (fun _ => y)

theorem mem_sgl_lev (y : V.{u}) : Mem y (Vlev (sgl y)) := (mem_Vlev PUnit _ y).2 ⟨⟨⟩, sub_Vlev y⟩

/-- membership in a level is invariant under bisimilarity of the member -/
theorem lev_resp {x x' b : V.{u}} (e : Eq' x x') (h : Mem x (Vlev b)) : Mem x' (Vlev b) := mem_resp_left e h

end RF

end Found

#print axioms Found.RF.mem_Vlev
#print axioms Found.RF.trans_Vlev
#print axioms Found.RF.child_sub
#print axioms Found.RF.sub_Vlev
#print axioms Found.RF.mem_sgl_lev
#print axioms Found.RF.subs_resp
#print axioms Found.RF.lev_resp
