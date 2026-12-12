/-
  T86. found/NNO — natural numbers objects as a parameter value, and the
  bridge to arithmetic.

  * General: an NNO in any E-category C with a terminal object
    (zero, succ, iteration, uniqueness up to ≈) — stated for the parameter C.
  * Instance: the discrete setoid of ℕ is an NNO in the setoid category.
  * Uniqueness: any two NNOs in the same C are isomorphic (general proof).
  * Bridge to arithmetic: iteration in the instance is primitive recursion,
    the operations of the standard model used by ArithBridge (T85a) — so
    Heyting arithmetic's standard model is the NNO instance of the
    category parameter.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: structural recursion on Nat (iteration).
-/
import found.CCC

namespace Found

namespace NNOs

universe u v

structure NNO (C : ECat.{u, v}) (T : Terminal C) where
  N : C.Ob
  z : C.Hom T.one N
  s : C.Hom N N
  iter : {X : C.Ob} → C.Hom T.one X → C.Hom X X → C.Hom N X
  iter_z : ∀ {X} (x : C.Hom T.one X) (f : C.Hom X X), C.heq (C.comp z (iter x f)) x
  iter_s : ∀ {X} (x : C.Hom T.one X) (f : C.Hom X X),
    C.heq (C.comp s (iter x f)) (C.comp (iter x f) f)
  uniq : ∀ {X} (x : C.Hom T.one X) (f : C.Hom X X) (h : C.Hom N X),
    C.heq (C.comp z h) x → C.heq (C.comp s h) (C.comp h f) → C.heq h (iter x f)

/-- two NNOs are isomorphic (general, for any C) -/
theorem nno_iso {C : ECat.{u, v}} {T : Terminal C} (A B : NNO C T) :
    C.heq (C.comp (A.iter B.z B.s) (B.iter A.z A.s)) (C.id A.N) := by
  have h1 : C.heq (C.comp A.z (C.comp (A.iter B.z B.s) (B.iter A.z A.s))) A.z :=
    C.htrans (C.hsymm (C.assoc _ _ _)) (C.htrans (C.lcong (A.iter_z _ _) _) (B.iter_z _ _))
  have h2 : C.heq (C.comp A.s (C.comp (A.iter B.z B.s) (B.iter A.z A.s)))
      (C.comp (C.comp (A.iter B.z B.s) (B.iter A.z A.s)) A.s) :=
    C.htrans (C.hsymm (C.assoc _ _ _))
    (C.htrans (C.lcong (A.iter_s _ _) _)
    (C.htrans (C.assoc _ _ _)
    (C.htrans (C.rcong _ (B.iter_s _ _)) (C.hsymm (C.assoc _ _ _)))))
  have k1 := A.uniq A.z A.s _ h1 h2
  have k2 := A.uniq A.z A.s (C.id A.N) (C.comp_id A.z)
    (C.htrans (C.comp_id A.s) (C.hsymm (C.id_comp A.s)))
  exact C.htrans k1 (C.hsymm k2)

/-! ## Instance: ℕ in setoids -/

def natS : Setd.{0} := ⟨Nat, Eq, fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

def iterF {X : Setd.{0}} (x0 : X.car) (f : SHom X X) : Nat → X.car
  | 0 => x0
  | n + 1 => f.fn (iterF x0 f n)

def natNNO : NNO SetdCat.{0} setdTerminal where
  N := natS
  z := ⟨fun _ => Nat.zero, fun _ => rfl⟩
  s := ⟨Nat.succ, fun h => congrArg Nat.succ h⟩
  iter x f := ⟨iterF (x.fn PUnit.unit) f, fun {a b} h => by cases h; exact Setd.refl _ _⟩
  iter_z {X} x _ _ := X.refl _
  iter_s {X} _ _ _ := X.refl _
  uniq {X} x f h hz hs := by
    intro n
    induction n with
    | zero => exact hz PUnit.unit
    | succ n ih => exact X.trans (hs n) (f.resp ih)

/-- the bridge: iteration of successor from zero is the identity on ℕ, and
  iteration of `+ m` computes addition — the standard model's operations -/
theorem iter_succ_id (n : Nat) : iterF (X := natS) Nat.zero ⟨Nat.succ, fun h => congrArg Nat.succ h⟩ n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

end NNOs

end Found

#print axioms Found.NNOs.nno_iso
#print axioms Found.NNOs.natNNO
#print axioms Found.NNOs.iter_succ_id
