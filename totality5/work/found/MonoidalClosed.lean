/-
  T150. found/MonoidalClosed — closed (monoidal) structure as a value on the
  category parameter: for each object b an adjunction (− ⊗ b) ⊣ (b ⊸ −)
  (T61's Adj; coherence of ⊗ is not needed for the statements here).

  Instances (no re-proofs):
  * every CCC (T62): ⊗ = ×, ⊸ = ⇒, the adjunction K.adj;
  * every residuated order with ! (T68's CRL) seen as a thin category:
    the linear-logic models are exactly the order shadows — the line
    linear logic (T68) ↔ closed monoidal categories.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: homs of a thin category = PLift (Prop) (morphism equivalence = True by proof irrelevance).
-/
import found.CCC
import found.Linear

namespace Found

namespace MonClosed

universe u v

structure Closed (C : ECat.{u, v}) where
  F : C.Ob → EFun C C
  G : C.Ob → EFun C C
  adj : ∀ b, Adj (F b) (G b)

/-- every CCC is closed -/
def ofCCC {C : ECat.{u, v}} (K : CCC C) : Closed C :=
  ⟨K.prodF, K.expF, K.adj⟩

/-! ## a preorder as a thin category -/

def thin (M : Lin.CRL.{u}) : ECat.{u, 0} where
  Ob := M.car
  Hom a b := PLift (M.le a b)
  heq _ _ := True
  hrefl _ := trivial
  hsymm _ := trivial
  htrans _ _ := trivial
  id a := ⟨M.le_refl a⟩
  comp f g := ⟨M.le_trans f.down g.down⟩
  comp_resp _ _ := trivial
  id_comp _ := trivial
  comp_id _ := trivial
  assoc _ _ _ := trivial

def tensF (M : Lin.CRL.{u}) (b : M.car) : EFun (thin M) (thin M) where
  obj a := M.tens a b
  map h := ⟨M.tens_mono h.down (M.le_refl b)⟩
  map_resp _ := trivial
  map_id _ := trivial
  map_comp _ _ := trivial

def lolliF (M : Lin.CRL.{u}) (b : M.car) : EFun (thin M) (thin M) where
  obj c := M.lolli b c
  map h := ⟨M.adj.mp (M.le_trans (M.adj.mpr (M.le_refl _)) h.down)⟩
  map_resp _ := trivial
  map_id _ := trivial
  map_comp _ _ := trivial

/-- every residuated order is closed (as a thin category) -/
def ofCRL (M : Lin.CRL.{u}) : Closed (thin M) where
  F := tensF M
  G := lolliF M
  adj b :=
    { phi := fun h => ⟨M.adj.mp (M.le_trans (M.tens_comm b _) h.down)⟩
      psi := fun h => ⟨M.le_trans (M.tens_comm _ b) (M.adj.mpr h.down)⟩
      phi_resp := fun _ => trivial
      psi_resp := fun _ => trivial
      phi_psi := fun _ => trivial
      psi_phi := fun _ => trivial
      nat_l := fun _ _ => trivial
      nat_r := fun _ _ => trivial }

/-- the residuation law read back from the closed structure -/
theorem residuation (M : Lin.CRL.{u}) (a b c : M.car) :
    M.le (M.tens a b) c → M.le a (M.lolli b c) :=
  fun h => ((ofCRL M).adj b).phi (a := a) (b := c) ⟨h⟩ |>.down

end MonClosed

end Found

#print axioms Found.MonClosed.ofCCC
#print axioms Found.MonClosed.thin
#print axioms Found.MonClosed.ofCRL
#print axioms Found.MonClosed.residuation
