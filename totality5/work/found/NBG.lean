/-
  T91. found/NBG — NBG and Morse–Kelley as points: classes over the IZF
  point V (T88) are ≈-respecting predicates.

  * Classes, class extensionality (a setoid), sets as classes.
  * Comprehension: every respecting predicate is a class — Morse–Kelley's
    impredicative comprehension holds because predicates live in Prop
    (CIC); NBG restricts comprehension to formulas quantifying over sets
    only (its conservativity over ZF is the known line NBG → ZF, cited).
  * A subclass of a set is a set (separation, T88 reused).
  * The universal class (= Russell's class, by foundation T109) is proper.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: impredicative Prop (MK comprehension).
-/
import found.IZF


universe u

namespace Found

namespace NBG

open WF

structure Cls where
  p : V.{u} → Prop
  resp : IZF.Resp p

def ClsEq (A B : Cls) : Prop := ∀ x : V.{u}, A.p x ↔ B.p x

theorem clsEq_refl (A : Cls) : ClsEq A A := fun _ => Iff.rfl
theorem clsEq_symm {A B : Cls} (h : ClsEq A B) : ClsEq B A := fun x => (h x).symm
theorem clsEq_trans {A B C : Cls} (h : ClsEq A B) (k : ClsEq B C) : ClsEq A C := fun x => (h x).trans (k x)

/-- every set is a class -/
def ofSet (a : V.{u}) : Cls := ⟨fun z => Mem z a, fun _ _ e m => mem_resp_left e m⟩

/-- comprehension (Morse–Kelley form): any respecting predicate is a class -/
def compr (φ : V.{u} → Prop) (h : IZF.Resp φ) : Cls := ⟨φ, h⟩

theorem compr_spec (φ : V.{u} → Prop) (h : IZF.Resp φ) (x : V.{u}) : (compr φ h).p x ↔ φ x := Iff.rfl

/-- a subclass of a set is a set (separation reused) -/
theorem subclass_set (A : Cls) (a : V.{u}) (hA : ∀ x : V.{u}, A.p x → Mem x a) :
    ∃ s : V.{u}, ∀ x : V.{u}, Mem x s ↔ A.p x :=
  ⟨IZF.sep a A.p, fun x => ⟨fun m => ((IZF.sep_spec a A.p A.resp x).mp m).2,
    fun h => (IZF.sep_spec a A.p A.resp x).mpr ⟨hA x h, h⟩⟩⟩

def univ : Cls := ⟨fun _ => True, fun _ _ _ _ => trivial⟩

def russell : Cls := ⟨fun x => ¬ Mem x x,
  fun _ _ e h m => h (mem_resp_left (eq_symm _ _ e) (mem_resp_right m (eq_symm _ _ e)))⟩

/-- by foundation, Russell's class is the universe -/
theorem russell_univ : ClsEq russell univ := fun x => ⟨fun _ => trivial, fun _ => not_mem_self x⟩

/-- the universe is a proper class -/
theorem univ_proper : ¬ ∃ s : V.{u}, ∀ x : V.{u}, Mem x s ↔ univ.p x :=
  fun ⟨s, h⟩ => not_mem_self s ((h s).mpr trivial)

end NBG

end Found

#print axioms Found.NBG.clsEq_trans
#print axioms Found.NBG.ofSet
#print axioms Found.NBG.compr_spec
#print axioms Found.NBG.subclass_set
#print axioms Found.NBG.russell
#print axioms Found.NBG.russell_univ
#print axioms Found.NBG.univ_proper
#print axioms Found.NBG.clsEq_refl
#print axioms Found.NBG.clsEq_symm
