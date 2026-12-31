/-
  T193 line. found/Enriched — enriched categories as a point: a category
  enriched in a monoidal preorder V (Lawvere).  Hom objects live in V,
  identities are I ≤ C(a,a), composition is C(a,b) ⊗ C(b,c) ≤ C(a,c).
  * V = (Prop, ∧, True): V-categories are exactly preorders (both ways).
  * V = (ℕ, +, 0) ordered by ≥: V-categories are Lawvere (generalized)
    metric spaces: d(a,a) = 0 and the triangle inequality.
  * Change of base along a lax monoidal monotone map V → W; the map
    ℕ → Prop, d ↦ (d = 0), turns a metric space into its specialization
    preorder.
  * V-functors compose; non-expansive maps are the ℕ-functors.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Enr

universe u v

structure MonPre where
  car : Type u
  le : car → car → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  ten : car → car → car
  unit : car
  ten_mono : ∀ {a a' b b'}, le a a' → le b b' → le (ten a b) (ten a' b')

structure VCat (V : MonPre.{u}) where
  Ob : Type v
  hom : Ob → Ob → V.car
  id : ∀ a, V.le V.unit (hom a a)
  comp : ∀ a b c, V.le (V.ten (hom a b) (hom b c)) (hom a c)

structure VFun {V : MonPre.{u}} (C D : VCat.{u, v} V) where
  obj : C.Ob → D.Ob
  map : ∀ a b, V.le (C.hom a b) (D.hom (obj a) (obj b))

def VFun.id' {V : MonPre.{u}} (C : VCat.{u, v} V) : VFun C C := ⟨fun a => a, fun _ _ => V.refl _⟩

def VFun.comp' {V : MonPre.{u}} {C D E : VCat.{u, v} V} (F : VFun C D) (G : VFun D E) : VFun C E :=
  ⟨fun a => G.obj (F.obj a), fun a b => V.trans (F.map a b) (G.map _ _)⟩

/-! ## V = truth values -/

def PropV : MonPre.{0} where
  car := Prop
  le p q := p → q
  refl _ h := h
  trans h k x := k (h x)
  ten p q := p ∧ q
  unit := True
  ten_mono h k x := ⟨h x.1, k x.2⟩

structure Preord where
  P : Type
  le : P → P → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c

def ofPreord (Q : Preord) : VCat.{0, 0} PropV where
  Ob := Q.P
  hom := Q.le
  id a _ := Q.refl a
  comp _ _ _ h := Q.trans h.1 h.2

def toPreord (C : VCat.{0, 0} PropV) : Preord where
  P := C.Ob
  le := C.hom
  refl a := C.id a trivial
  trans {a b c} h k := C.comp a b c ⟨h, k⟩

theorem round_le (Q : Preord) (a b : Q.P) : (toPreord (ofPreord Q)).le a b ↔ Q.le a b := Iff.rfl
theorem round_hom (C : VCat.{0, 0} PropV) (a b : C.Ob) : (ofPreord (toPreord C)).hom a b ↔ C.hom a b := Iff.rfl

/-- monotone maps are exactly the Prop-functors -/
def monoFun (Q R : Preord) (f : Q.P → R.P) (hf : ∀ a b, Q.le a b → R.le (f a) (f b)) :
    VFun (ofPreord Q) (ofPreord R) := ⟨f, hf⟩

/-! ## V = distances (Lawvere metric spaces) -/

def NatV : MonPre.{0} where
  car := Nat
  le x y := y ≤ x
  refl x := Nat.le_refl x
  trans h k := Nat.le_trans k h
  ten x y := x + y
  unit := 0
  ten_mono h k := Nat.add_le_add h k

structure LMetric where
  X : Type
  d : X → X → Nat
  zero : ∀ a, d a a = 0
  tri : ∀ a b c, d a c ≤ d a b + d b c

def ofMetric (M : LMetric) : VCat.{0, 0} NatV where
  Ob := M.X
  hom := M.d
  id a := by
    show M.d a a ≤ 0
    rw [M.zero a]
    exact Nat.le_refl 0
  comp a b c := M.tri a b c

def toMetric (C : VCat.{0, 0} NatV) : LMetric where
  X := C.Ob
  d := C.hom
  zero a := Nat.le_antisymm (C.id a) (Nat.zero_le _)
  tri a b c := C.comp a b c

/-- non-expansive maps are the ℕ-functors -/
def nonexp (M N : LMetric) (f : M.X → N.X) (hf : ∀ a b, N.d (f a) (f b) ≤ M.d a b) :
    VFun (ofMetric M) (ofMetric N) := ⟨f, hf⟩

/-! ## change of base -/

structure LaxMon (V W : MonPre.{u}) where
  f : V.car → W.car
  mono : ∀ {a b}, V.le a b → W.le (f a) (f b)
  unit : W.le W.unit (f V.unit)
  ten : ∀ a b, W.le (W.ten (f a) (f b)) (f (V.ten a b))

def base {V W : MonPre.{u}} (φ : LaxMon V W) (C : VCat.{u, v} V) : VCat.{u, v} W where
  Ob := C.Ob
  hom a b := φ.f (C.hom a b)
  id a := W.trans φ.unit (φ.mono (C.id a))
  comp a b c := W.trans (φ.ten _ _) (φ.mono (C.comp a b c))

theorem le_zero {x : Nat} (h : x ≤ 0) : x = 0 := Nat.le_antisymm h (Nat.zero_le x)

def zf (d : Nat) : Prop := d = 0

theorem zf_mono {a b : Nat} (h : b ≤ a) (ha : zf a) : zf b := le_zero (show b ≤ 0 from ha ▸ h)

theorem zf_ten (a b : Nat) (h : zf a ∧ zf b) : zf (a + b) := by
  show a + b = 0
  rw [h.1, h.2]

/-- d ↦ (d = 0): distance zero is a lax monoidal map ℕ → Prop -/
def isZero : LaxMon NatV PropV where
  f := zf
  mono h ha := zf_mono h ha
  unit _ := rfl
  ten a b h := zf_ten a b h

/-- the specialization preorder of a metric space -/
theorem spec_preorder (M : LMetric) (a b : M.X) :
    (base isZero (ofMetric M)).hom a b ↔ M.d a b = 0 := Iff.rfl

end Enr

end Found

#print axioms Found.Enr.VFun.comp'
#print axioms Found.Enr.ofPreord
#print axioms Found.Enr.toPreord
#print axioms Found.Enr.round_le
#print axioms Found.Enr.round_hom
#print axioms Found.Enr.ofMetric
#print axioms Found.Enr.toMetric
#print axioms Found.Enr.nonexp
#print axioms Found.Enr.base
#print axioms Found.Enr.isZero
#print axioms Found.Enr.spec_preorder
#print axioms Found.Enr.le_zero
#print axioms Found.Enr.zf_mono
#print axioms Found.Enr.zf_ten
