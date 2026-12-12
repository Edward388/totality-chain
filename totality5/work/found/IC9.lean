/-
  T153 ((infinity,1)-categories), part 9. found/IC9 — simplicial sets are
  cartesian closed: the standard simplices Delta^n (in any universe),
  products, composition of simplicial maps, the function complex Fun(K, X)
  (n-simplices = maps Delta^n x K -> X), evaluation Fun(K, X) x K -> X and
  currying, with ev (curry α x id) = α.  Fun(C, X) is the
  infinity-category of functors used for presheaf infinity-categories.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC8

namespace Found

namespace IC

open Simp

universe w

/-- the standard n-simplex -/
def Simp (n : Nat) : SSet.{w} where
  obj := fun (m : Nat) => ⟨ULift.{w} (DHom m n), fun a b => ∀ i, i ≤ m → a.down.f i = b.down.f i,
    fun _ _ _ => rfl, fun h i hi => (h i hi).symm, fun h k i hi => (h i hi).trans (k i hi)⟩
  map g a := ⟨dComp g a.down⟩
  map_eqv {_ _} g {_ _} h := fun i hi => h _ (g.bound i hi)
  map_resp {_ _ _ _} a e := fun i hi => congrArg a.down.f (e i hi)
  map_id _ _ := fun _ _ => rfl
  map_comp _ _ _ := fun _ _ => rfl

/-- products of simplicial sets -/
def SProd (X Y : SSet.{w}) : SSet.{w} where
  obj := fun (n : Nat) => ⟨(X.obj n).car × (Y.obj n).car,
    fun a b => (X.obj n).eqv a.1 b.1 ∧ (Y.obj n).eqv a.2 b.2,
    fun a => ⟨(X.obj n).refl a.1, (Y.obj n).refl a.2⟩,
    fun h => ⟨(X.obj n).symm h.1, (Y.obj n).symm h.2⟩,
    fun h k => ⟨(X.obj n).trans h.1 k.1, (Y.obj n).trans h.2 k.2⟩⟩
  map f a := (X.map f a.1, Y.map f a.2)
  map_eqv {_ _} f {_ _} h := ⟨X.map_eqv f h.1, Y.map_eqv f h.2⟩
  map_resp {_ _ _ _} a e := ⟨X.map_resp a.1 e, Y.map_resp a.2 e⟩
  map_id n a := ⟨X.map_id n a.1, Y.map_id n a.2⟩
  map_comp f g a := ⟨X.map_comp f g a.1, Y.map_comp f g a.2⟩

/-- composition of simplicial maps -/
def pcomp {A B C : SSet.{w}} (α : PNat A B) (β : PNat B C) : PNat A C where
  app n x := β.app n (α.app n x)
  app_eqv n {_ _} h := β.app_eqv n (α.app_eqv n h)
  nat f x := (C.obj _).trans (β.app_eqv _ (α.nat f x)) (β.nat f _)

/-- δ x id : Delta^n' x K -> Delta^n x K -/
def dProd {n' n : Nat} (δ : DHom n' n) (K : SSet.{w}) : PNat (SProd (Simp.{w} n') K) (SProd (Simp.{w} n) K) where
  app _ z := (⟨dComp z.1.down δ⟩, z.2)
  app_eqv _ {_ _} h := ⟨fun i hi => congrArg δ.f (h.1 i hi), h.2⟩
  nat _ _ := ⟨fun _ _ => rfl, (K.obj _).refl _⟩

/-- the function complex Fun(K, X) -/
def FunS (K X : SSet.{w}) : SSet.{w} where
  obj := fun (n : Nat) => ⟨PNat (SProd (Simp.{w} n) K) X,
    fun φ ψ => ∀ (m : Nat) z, (X.obj (m : Nat)).eqv (φ.app (m : Nat) z) (ψ.app (m : Nat) z),
    fun _ _ _ => (X.obj _).refl _, fun h m z => (X.obj _).symm (h m z),
    fun h k m z => (X.obj _).trans (h m z) (k m z)⟩
  map δ φ := pcomp (dProd δ K) φ
  map_eqv {_ _} _ {_ _} h := fun m z => h m _
  map_resp {_ _ _ _} φ e := fun _ z => φ.app_eqv _ ⟨fun i _ => e _ (z.1.down.bound i ‹_›), (K.obj _).refl _⟩
  map_id _ φ := fun _ z => φ.app_eqv _ ⟨fun _ _ => rfl, (K.obj _).refl _⟩
  map_comp _ _ φ := fun _ z => φ.app_eqv _ ⟨fun _ _ => rfl, (K.obj _).refl _⟩

variable {K X A : SSet.{w}}

/-- evaluation Fun(K, X) x K -> X -/
def ev : PNat (SProd (FunS K X) K) X where
  app n z := z.1.app n (⟨dId n⟩, z.2)
  app_eqv n {_ b} h := (X.obj _).trans (h.1 n _) (b.1.app_eqv n ⟨fun _ _ => rfl, h.2⟩)
  nat {_ n} f z := (X.obj _).trans (z.1.app_eqv _ ⟨fun _ _ => rfl, (K.obj _).refl _⟩) (z.1.nat f (⟨dId n⟩, z.2))

/-- currying A x K -> X to A -> Fun(K, X) -/
def curry (α : PNat (SProd A K) X) : PNat A (FunS K X) where
  app n a := {
    app := fun m z => α.app m (A.map (a := m) (b := n) z.1.down a, z.2)
    app_eqv := fun m {_ _} h => α.app_eqv m ⟨A.map_resp a h.1, h.2⟩
    nat := fun {m' _} f z => (X.obj m').trans (b := α.app m' (A.map f (A.map z.1.down a), K.map f z.2))
      (α.app_eqv m' ⟨A.map_comp f z.1.down a, (K.obj m').refl _⟩) (α.nat f (A.map z.1.down a, z.2)) }
  app_eqv _ {_ _} h := fun m z => α.app_eqv m ⟨A.map_eqv z.1.down h, (K.obj _).refl _⟩
  nat f a := fun m z => α.app_eqv m ⟨(A.obj _).symm (A.map_comp z.1.down f a), (K.obj _).refl _⟩

/-- ev (curry α x id) = α -/
theorem ev_curry (α : PNat (SProd A K) X) (n : Nat) (a : (A.obj (n : Nat)).car) (k : (K.obj (n : Nat)).car) :
    (X.obj (n : Nat)).eqv (ev.app (n : Nat) ((curry α).app (n : Nat) a, k)) (α.app (n : Nat) (a, k)) :=
  α.app_eqv _ ⟨A.map_id _ a, (K.obj _).refl _⟩

/-- φ x id -/
def prodMap {B : SSet.{w}} (φ : PNat A B) (K : SSet.{w}) : PNat (SProd A K) (SProd B K) where
  app m z := (φ.app m z.1, z.2)
  app_eqv m {_ _} h := ⟨φ.app_eqv m h.1, h.2⟩
  nat f z := ⟨φ.nat f z.1, (K.obj _).refl _⟩

/-- curry (ev ∘ (φ x id)) = φ -/
theorem curry_ev (φ : PNat A (FunS K X)) (n : Nat) (a : (A.obj (n : Nat)).car) :
    ((FunS K X).obj (n : Nat)).eqv ((curry (pcomp (prodMap φ K) ev)).app (n : Nat) a) (φ.app (n : Nat) a) :=
  fun m z => (X.obj _).trans (φ.nat z.1.down a m (⟨dId m⟩, z.2))
    ((φ.app _ a).app_eqv m ⟨fun _ _ => rfl, (K.obj _).refl _⟩)

end IC

end Found

#print axioms Found.IC.FunS
#print axioms Found.IC.ev
#print axioms Found.IC.curry
#print axioms Found.IC.ev_curry
#print axioms Found.IC.curry_ev
