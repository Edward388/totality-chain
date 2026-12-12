/-
  T92. found/SetTopos — sets ↔ toposes: the setoid stem is an elementary
  topos with a natural numbers object, assembled from the core:
  * finite limits: terminal and products (T62), equalizers (here, a
    subobject from the core);
  * exponentials (T62's setdCCC); subobject classifier (T97, unique);
  * NNO (T86).
  With the classical condition and choice this is the ETCS point (T107);
  the other direction (a well-pointed topos with NNO and choice gives a
  model of bounded Zermelo, Mac Lane) is the line T209.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Classifier
import found.NNO

namespace Found

namespace SetTopos

open Core

/-- equalizers in setoids -/
def eqz {X Y : Setd.{0}} (f g : SHom X Y) : Setd.{0} := Core.subU X (fun x => Y.eqv (f.fn x) (g.fn x))

def eqzMap {X Y : Setd.{0}} (f g : SHom X Y) : SHom (eqz f g) X := ⟨fun x => x.val, fun h => h⟩

theorem eqz_comm {X Y : Setd.{0}} (f g : SHom X Y) :
    SetdCat.heq (SetdCat.comp (eqzMap f g) f) (SetdCat.comp (eqzMap f g) g) := fun x => x.property

def eqzLift {X Y Z : Setd.{0}} (f g : SHom X Y) (h : SHom Z X)
    (hh : SetdCat.heq (SetdCat.comp h f) (SetdCat.comp h g)) : SHom Z (eqz f g) :=
  ⟨fun z => ⟨h.fn z, hh z⟩, fun e => h.resp e⟩

theorem eqzLift_comm {X Y Z : Setd.{0}} (f g : SHom X Y) (h : SHom Z X)
    (hh : SetdCat.heq (SetdCat.comp h f) (SetdCat.comp h g)) :
    SetdCat.heq (SetdCat.comp (eqzLift f g h hh) (eqzMap f g)) h := fun z => X.refl (h.fn z)

theorem eqzLift_uniq {X Y Z : Setd.{0}} (f g : SHom X Y) (h : SHom Z X)
    (hh : SetdCat.heq (SetdCat.comp h f) (SetdCat.comp h g)) (k : SHom Z (eqz f g))
    (hk : SetdCat.heq (SetdCat.comp k (eqzMap f g)) h) : SetdCat.heq k (eqzLift f g h hh) := hk

/-- the topos data, assembled -/
structure ToposNNO where
  term : Terminal SetdCat.{0}
  prod : ∀ X Y : Setd.{0}, Product SetdCat.{0} X Y
  ccc : CCC SetdCat.{0}
  omega : Classif.Classifier.{0}
  nno : NNOs.NNO SetdCat.{0} setdTerminal

def setoids : ToposNNO := ⟨setdTerminal, setdProduct, setdCCC, Classif.coreOmega, NNOs.natNNO⟩

end SetTopos

end Found

#print axioms Found.SetTopos.eqz_comm
#print axioms Found.SetTopos.eqzLift_comm
#print axioms Found.SetTopos.eqzLift_uniq
#print axioms Found.SetTopos.setoids
