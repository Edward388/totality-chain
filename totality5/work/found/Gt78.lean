/-
  T194 (classifying topos), part 78. found/Gt78 — the inverse image of a
  flat F preserves the terminal sheaf: any two triples of 1 ⊗ F are locally
  equivalent (flatness, pairing), and triples exist locally (local
  nonemptiness), so they form a global element of (1 ⊗ F)⁺.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt77

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} {D : ECat.{0, 0}} (J : GTop C) (K : GTop D) (F : EFun C (ShCat K)) (hF : FlatF K F)
  (Kc : CP.Classical') (hC : ContF J K F)

include hF in
theorem one_loc {c : D.Ob} (t t' : Tri K F (oneP (C := C)) c) : LocEq K F (oneP (C := C)) t t' :=
  cov_mono K (hF.pair t.x t'.x) (fun _ _ ⟨E, u, v, z, h1, h2⟩ => ⟨E, u, v, z, h1, h2, trivial⟩)

def pickOne {c d : D.Ob} {g : D.Hom d c} (hg : (NeS K F c).S g) : Tri K F (oneP (C := C)) d :=
  let w := Kc.ch (fun (_ : Σ' (A : C.Ob), ((F.obj A).1.obj d).car) => True)
    (match hg with | ⟨A, x, _⟩ => ⟨⟨A, x⟩, trivial⟩)
  ⟨w.1, PUnit.unit, w.2⟩

def oneElt (c : D.Ob) : PElt K (TensP K F (oneP (C := C)) hF) c :=
  ⟨NeS K F c, hF.ne c, ⟨fun _ hg => pickOne K F Kc hg, fun _ _ _ => one_loc K F hF _ _,
    fun _ _ _ => one_loc K F hF _ _⟩⟩

def oneMap : PNat (oneP (C := D)) (Plus K (TensP K F (oneP (C := C)) hF)) where
  app c _ := oneElt K F hF Kc c
  app_eqv _ {_ _} _ := peq_refl K _ _
  nat {_ c} f _ := ⟨meetS (NeS K F _) (pullS f (NeS K F c)), cov_meet K (hF.ne _) (K.pull f (hF.ne c)),
    fun _ _ r => ⟨r.1, r.2⟩, fun _ _ _ _ _ => one_loc K F hF _ _⟩

theorem inv_term : ∃ g : (ShCat K).Hom (shTerminal K).one ((InvF J K F hF Kc).obj (shTerminal J).one),
    (ShCat K).heq ((ShCat K).comp g ((shTerminal K).bang _)) ((ShCat K).id _) :=
  ⟨oneMap K F hF Kc, fun _ _ => trivial⟩

end Gt

end Found

#print axioms Found.Gt.oneMap
#print axioms Found.Gt.inv_term
#print axioms Found.Gt.one_loc
