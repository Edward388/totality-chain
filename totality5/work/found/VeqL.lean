/-
  T169. found/VeqL — V = L as a point: the constructible hierarchy
  L₀ = ∅, L_{α+1} = Def(L_α), and V = L as a condition on the set
  coordinate (with GCH, ◊ consequences, cited).
  Here: the definable-power-set operator Def on Aczel's V (T109), for the
  quantifier-free fragment with parameters from x (the Gödel-operation
  core):
  * every member of Def(x) is a subset of x (Def(x) ⊆ 𝒫(x));
  * if x is transitive then x ⊆ Def(x) (each y ∈ x is {z ∈ x | z ∈ y}),
    so the L-hierarchy is increasing on transitive stages.
  The full first-order Def, absoluteness of L and V = L ⇒ GCH are cited.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: impredicative Prop (separation).
-/
import found.IZF

namespace Found

namespace VL

open WF

/-- quantifier-free formulas in the bound variable z and parameters pₙ -/
inductive QF where
  | memP : Nat → QF          -- z ∈ pₙ
  | eqP : Nat → QF           -- z ≈ pₙ
  | neg : QF → QF
  | and : QF → QF → QF

def ev (ρ : Nat → V.{0}) : QF → V.{0} → Prop
  | .memP n, z => Mem z (ρ n)
  | .eqP n, z => Eq' z (ρ n)
  | .neg a, z => ¬ ev ρ a z
  | .and a b, z => ev ρ a z ∧ ev ρ b z

theorem ev_resp (ρ : Nat → V.{0}) : (a : QF) → IZF.Resp (ev ρ a)
  | .memP _ => fun _ _ e h => mem_resp_left e h
  | .eqP _ => fun _ _ e h => eq_trans _ _ _ (eq_symm _ _ e) h
  | .neg a => fun x y e h h' => h (ev_resp ρ a y x (eq_symm _ _ e) h')
  | .and a b => fun x y e h => ⟨ev_resp ρ a x y e h.1, ev_resp ρ b x y e h.2⟩

/-- definable subsets of x with parameters from x -/
def Def (x : V.{0}) : V.{0} :=
  .sup (QF × (Nat → x.I)) (fun p => IZF.sep x (ev (fun n => x.f (p.2 n)) p.1))

theorem def_sub (x w : V.{0}) (hw : Mem w (Def x)) : ∀ z, Mem z w → Mem z x :=
  match hw with
  | ⟨⟨φ, _⟩, e⟩ => fun z m =>
    ((IZF.sep_spec x _ (ev_resp _ φ) z).mp (mem_resp_right m e)).1

def Transitive (x : V.{0}) : Prop := ∀ y z, Mem z y → Mem y x → Mem z x

theorem sub_def (x : V.{0}) (ht : Transitive x) (y : V.{0}) (hy : Mem y x) : Mem y (Def x) :=
  match x, hy with
  | .sup I f, ⟨i, ei⟩ => ⟨⟨.memP 0, fun _ => i⟩, extensionality _ _ (fun z =>
      ⟨fun m => (IZF.sep_spec (.sup I f) _ (ev_resp _ (.memP 0)) z).mpr
          ⟨ht y z m ⟨i, ei⟩, mem_resp_right m ei⟩,
       fun m => mem_resp_right ((IZF.sep_spec (.sup I f) _ (ev_resp _ (.memP 0)) z).mp m).2 (eq_symm _ _ ei)⟩)⟩

end VL

end Found

#print axioms Found.VL.ev_resp
#print axioms Found.VL.def_sub
#print axioms Found.VL.sub_def
