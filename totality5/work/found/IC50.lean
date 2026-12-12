/-
  T153 ((infinity,1)-categories), part 50. found/IC50 — localizations,
  presentable infinity-categories and Grothendieck infinity-topoi.
  * equivalences (edges with a two-sided inverse up to 2-simplices),
    natural transformations as maps Delta^1 x X -> Y, natural equivalences,
    categorical equivalences of simplicial sets;
  * localization functors (L, alpha : id -> L with L(alpha_x) and
    alpha_(Lx) equivalences), local objects, the full subcategory of local
    objects (a quasi-category when X is);
  * presentable (kappa): equivalent to the local objects of an accessible
    localization of P(C), C kappa-small; Grothendieck infinity-topos: the
    same with a left exact localization (kappa and smallness are free
    parameters);
  * P(C) itself is a Grothendieck infinity-topos (the identity
    localization), hence presentable; every topos is presentable.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC49

namespace Found

namespace IC

open Simp

universe w

/-! ## equivalences and natural transformations -/

/-- an equivalence: an edge with a two-sided inverse up to 2-simplices -/
def EquivE {X : SSet.{w}} {x y : (V X).car} (f : Mor (X := X) x y) : Prop :=
  ∃ g : Mor (X := X) y x, Tri X f.1 g.1 (idv X x) ∧ Tri X g.1 f.1 (idv X y)

/-- the component of a transformation H : Delta^1 x X -> Y at a vertex -/
def cmpE {X Y : SSet.{w}} (H : PNat (SProd (Simp.{w} 1) X) Y) (x : (V X).car) : (E Y).car :=
  H.app (1 : Nat) (⟨dId 1⟩, idv X x)

/-- H : F => G is a natural equivalence -/
def NatEquiv {X Y : SSet.{w}} (F G : PNat X Y) (H : PNat (SProd (Simp.{w} 1) X) Y) : Prop :=
  (∀ (n : Nat) x, (Y.obj (n : Nat)).eqv (H.app n (⟨c0D n⟩, x)) (F.app n x)) ∧
  (∀ (n : Nat) x, (Y.obj (n : Nat)).eqv (H.app n (⟨c1D n⟩, x)) (G.app n x)) ∧
  ∀ x : (V X).car, ∃ f : Mor (X := Y) (F.app (0 : Nat) x) (G.app (0 : Nat) x), (E Y).eqv f.1 (cmpE H x) ∧ EquivE f

/-- categorical equivalence -/
def CatEquiv (X Y : SSet.{w}) : Prop :=
  ∃ (F : PNat X Y) (G : PNat Y X) (H1 : PNat (SProd (Simp.{w} 1) X) X) (H2 : PNat (SProd (Simp.{w} 1) Y) Y),
    NatEquiv (idN X) (pcomp F G) H1 ∧ NatEquiv (idN Y) (pcomp G F) H2

/-- identities are equivalences -/
theorem idv_equiv {X : SSet.{w}} {x y : (V X).car} (h : (V X).eqv x y) :
    ∃ f : Mor (X := X) x y, (E X).eqv f.1 (idv X x) ∧ EquivE f :=
  ⟨⟨idv X x, d1_idv X x, (V X).trans (d0_idv X x) h⟩, (E X).refl _,
    ⟨⟨idv X x, (V X).trans (d1_idv X x) h, d0_idv X x⟩, tri_ids x,
      tri_resp (tri_ids x) ((E X).refl _) ((E X).refl _) (idv_eqv h)⟩⟩

/-- the projection Delta^1 x X -> X -/
def prS (X : SSet.{w}) : PNat (SProd (Simp.{w} 1) X) X where
  app _ z := z.2
  app_eqv _ {_ _} h := h.2
  nat _ _ := (X.obj _).refl _

/-! ## localizations -/

/-- a localization functor: alpha : id => L with L(alpha_x) and alpha_(Lx) equivalences -/
structure Loc (X : SSet.{w}) where
  L : PNat X X
  H : PNat (SProd (Simp.{w} 1) X) X
  h0 : ∀ (n : Nat) x, (X.obj (n : Nat)).eqv (H.app n (⟨c0D n⟩, x)) x
  h1 : ∀ (n : Nat) x, (X.obj (n : Nat)).eqv (H.app n (⟨c1D n⟩, x)) (L.app n x)
  idem1 : ∀ x : (V X).car, ∃ f : Mor (X := X) (L.app (0 : Nat) x) (L.app (0 : Nat) (L.app (0 : Nat) x)),
    (E X).eqv f.1 (cmpE H (L.app (0 : Nat) x)) ∧ EquivE f
  idem2 : ∀ x : (V X).car, ∃ f : Mor (X := X) (L.app (0 : Nat) x) (L.app (0 : Nat) (L.app (0 : Nat) x)),
    (E X).eqv f.1 (L.app (1 : Nat) (cmpE H x)) ∧ EquivE f

variable {X : SSet.{w}}

/-- local objects: alpha_x is an equivalence -/
def Local (Lc : Loc X) (x : (V X).car) : Prop :=
  ∃ f : Mor (X := X) x (Lc.L.app (0 : Nat) x), (E X).eqv f.1 (cmpE Lc.H x) ∧ EquivE f

theorem local_eqv (Lc : Loc X) {x x' : (V X).car} (h : (V X).eqv x x') (hl : Local Lc x) : Local Lc x' :=
  match hl with
  | ⟨f, hf, ⟨g, t1, t2⟩⟩ =>
    have hL : (V X).eqv (Lc.L.app (0 : Nat) x) (Lc.L.app (0 : Nat) x') := Lc.L.app_eqv _ h
    ⟨⟨f.1, (V X).trans f.2.1 h, (V X).trans f.2.2 hL⟩,
      (E X).trans hf (Lc.H.app_eqv _ ⟨fun _ _ => rfl, idv_eqv h⟩),
      ⟨⟨g.1, (V X).trans g.2.1 hL, (V X).trans g.2.2 h⟩,
        tri_resp t1 ((E X).refl _) ((E X).refl _) (idv_eqv h),
        tri_resp t2 ((E X).refl _) ((E X).refl _) (idv_eqv hL)⟩⟩

/-- the full subcategory of local objects -/
def LocSub (Lc : Loc X) : SSet.{w} := FullSub X (Local Lc) (local_eqv Lc)

theorem locSub_quasi (Lc : Loc X) (hQ : Quasi X) : Quasi (LocSub Lc) := quasi_full X _ _ hQ

variable (X)

/-- the identity localization -/
def idLoc : Loc X where
  L := idN X
  H := prS X
  h0 _ _ := (X.obj _).refl _
  h1 _ _ := (X.obj _).refl _
  idem1 x := idv_equiv ((V X).refl x)
  idem2 x := idv_equiv ((V X).refl x)

theorem local_id (x : (V X).car) : Local (idLoc X) x := idv_equiv ((V X).refl x)

/-- a full subcategory containing every vertex is equivalent to X -/
theorem catEquiv_full_all (P : (V X).car → Prop) (hP : ∀ {x x' : (V X).car}, (V X).eqv x x' → P x → P x')
    (hall : ∀ x, P x) : CatEquiv X (FullSub X P hP) :=
  ⟨{ app := fun _ σ => ⟨σ, fun _ _ => hall _⟩, app_eqv := fun _ {_ _} h => h, nat := fun _ _ => (X.obj _).refl _ },
    fullIncl X P hP, prS X, prS (FullSub X P hP),
    ⟨fun _ _ => (X.obj _).refl _, fun _ _ => (X.obj _).refl _, fun x => idv_equiv ((V X).refl x)⟩,
    ⟨fun _ _ => (X.obj _).refl _, fun _ _ => (X.obj _).refl _,
      fun x => idv_equiv (X := FullSub X P hP) ((V X).refl x.1)⟩⟩

variable {X}

/-! ## presentable infinity-categories and Grothendieck infinity-topoi -/

/-- presentable: the local objects of an accessible localization of P(C), C kappa-small -/
def Presentable (κ : SSet.{w + 1} → Prop) (Y : SSet.{w + 1}) : Prop :=
  ∃ C : SSet.{w + 1}, κ C ∧ ∃ Lc : Loc (PshS.{w} C), Accessible κ Lc.L ∧ CatEquiv Y (LocSub Lc)

/-- Grothendieck infinity-topos: the local objects of an accessible left exact localization of P(C) -/
def GrothTopos (κ : SSet.{w + 1} → Prop) (Y : SSet.{w + 1}) : Prop :=
  ∃ C : SSet.{w + 1}, κ C ∧ ∃ Lc : Loc (PshS.{w} C), Accessible κ Lc.L ∧ LeftExact Lc.L ∧ CatEquiv Y (LocSub Lc)

/-- every Grothendieck infinity-topos is presentable -/
theorem topos_presentable {κ : SSet.{w + 1} → Prop} {Y : SSet.{w + 1}} (h : GrothTopos κ Y) : Presentable κ Y :=
  match h with
  | ⟨C, hC, Lc, ha, _, he⟩ => ⟨C, hC, Lc, ha, he⟩

/-- presheaves of spaces on a kappa-small simplicial set form a Grothendieck infinity-topos -/
theorem psh_topos (κ : SSet.{w + 1} → Prop) (C : SSet.{w + 1}) (hC : κ C) : GrothTopos κ (PshS.{w} C) :=
  ⟨C, hC, idLoc _, id_accessible κ _, id_leftExact _,
    catEquiv_full_all _ (Local (idLoc _)) (local_eqv (idLoc _)) (local_id _)⟩

/-- the local objects of a localization of P(C) form a quasi-category -/
theorem locSub_psh_quasi (Kw : ClW.{w}) (Kw' : ClW.{w + 1}) (Kc : CP.Classical') {C : SSet.{w + 1}}
    (Lc : Loc (PshS.{w} C)) : Quasi (LocSub Lc) :=
  locSub_quasi Lc (psh_quasi Kw Kw' Kc C)

end IC

end Found

#print axioms Found.IC.idv_equiv
#print axioms Found.IC.local_eqv
#print axioms Found.IC.locSub_quasi
#print axioms Found.IC.idLoc
#print axioms Found.IC.local_id
#print axioms Found.IC.catEquiv_full_all
#print axioms Found.IC.topos_presentable
#print axioms Found.IC.psh_topos
#print axioms Found.IC.locSub_psh_quasi
