/-
  T153 ((infinity,1)-categories), part 4. found/IC4 — maps of simplicial
  sets (natural maps of setoid presheaves on the simplex category) are the
  functors of quasi-categories: they carry triangles to triangles, edges
  x -> y to edges Fx -> Fy, homotopies to homotopies, and induce a functor of
  homotopy categories h(F) : hX -> hY.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC3

namespace Found

namespace IC

open Simp

universe w

variable {X Y : SSet.{w}} (F : PNat X Y)

/-- F commutes with faces -/
theorem app_dd {n : Nat} (i : Nat) (x : (X.obj (n + 1 : Nat)).car) :
    (Y.obj (n : Nat)).eqv (F.app (n : Nat) (dd X i x)) (dd Y i (F.app (n + 1 : Nat) x)) :=
  F.nat (face n i) x

theorem app_idv (x : (V X).car) : (E Y).eqv (F.app (1 : Nat) (idv X x)) (idv Y (F.app (0 : Nat) x)) :=
  F.nat (degen 0 0 (Nat.le_refl 0)) x

theorem app_tri {a b c : (E X).car} (t : Tri X a b c) :
    Tri Y (F.app (1 : Nat) a) (F.app (1 : Nat) b) (F.app (1 : Nat) c) :=
  match t with
  | ⟨σ, h2, h0, h1⟩ => ⟨F.app (2 : Nat) σ,
      (E Y).trans ((E Y).symm (app_dd F 2 σ)) (F.app_eqv (1 : Nat) h2),
      (E Y).trans ((E Y).symm (app_dd F 0 σ)) (F.app_eqv (1 : Nat) h0),
      (E Y).trans ((E Y).symm (app_dd F 1 σ)) (F.app_eqv (1 : Nat) h1)⟩

/-- the image of an edge x -> y -/
def appMor {x y : (V X).car} (f : Mor x y) : Mor (F.app (0 : Nat) x) (F.app (0 : Nat) y) :=
  ⟨F.app (1 : Nat) f.1,
    (V Y).trans ((V Y).symm (app_dd F 1 f.1)) (F.app_eqv (0 : Nat) f.2.1),
    (V Y).trans ((V Y).symm (app_dd F 0 f.1)) (F.app_eqv (0 : Nat) f.2.2)⟩

variable {hQX : Quasi X} {hQY : Quasi Y}
  (cX : (h : Horn X 0 1) → { σ // Fills h σ }) (cY : (h : Horn Y 0 1) → { σ // Fills h σ })

/-- the induced functor of homotopy categories -/
def hFun (hQX : Quasi X) (hQY : Quasi Y) : EFun (hCat hQX cX) (hCat hQY cY) where
  obj x := F.app (0 : Nat) x
  map f := appMor F f
  map_resp {_ y} {_ _} h :=
    tri_resp (app_tri F h) ((E Y).refl _) (app_idv F y) ((E Y).refl _)
  map_id x :=
    tri_resp (tri_ids (F.app (0 : Nat) x)) ((E Y).symm (app_idv F x)) ((E Y).refl _) ((E Y).refl _)
  map_comp f g :=
    tri_uniq hQY (appMor F g).2.2
      (app_tri F (compS_tri cX f g)) (compS_tri cY (appMor F f) (appMor F g))

end IC

end Found

#print axioms Found.IC.app_tri
#print axioms Found.IC.hFun
#print axioms Found.IC.app_dd
#print axioms Found.IC.app_idv
