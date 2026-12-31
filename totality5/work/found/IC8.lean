/-
  T153 ((infinity,1)-categories), part 8. found/IC8 — coslices and colimits,
  and the empty diagram.  The coslice X_p/ has n-simplices K * Delta^n -> X
  extending p (K in front); a colimit of p is an initial object of X_p/.
  Terminal and initial objects transfer along maps F : Y -> X having a map
  G back with F G = id; the slice and coslice over the empty diagram are
  isomorphic to X, so limits of the empty diagram are exactly terminal
  objects and colimits of the empty diagram exactly initial objects.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC7

namespace Found

namespace IC

open Simp

universe w

variable {K X : SSet.{w}} (p : PNat K X)

/-- n-simplices of the coslice X_p/ -/
structure CoS (n : Nat) : Type w where
  σ : (X.obj (n : Nat)).car
  ψ : (m : Nat) → (K.obj (m : Nat)).car → (X.obj (m + 1 + n : Nat)).car
  ψ_eqv : ∀ m {τ τ'}, (K.obj (m : Nat)).eqv τ τ' → (X.obj (m + 1 + n : Nat)).eqv (ψ m τ) (ψ m τ')
  ψ_nat : ∀ {m m'} (g : DHom m' m) τ,
    (X.obj (m' + 1 + n : Nat)).eqv (ψ m' (mp K g τ)) (mp X (J g (dId n)) (ψ m τ))
  ψ_K : ∀ m τ, (X.obj (m : Nat)).eqv (mp X (inD m n) (ψ m τ)) (p.app (m : Nat) τ)
  ψ_D : ∀ m τ, (X.obj (n : Nat)).eqv (mp X (inK m n) (ψ m τ)) σ

variable {p}

def CoS.eqv {n : Nat} (s s' : CoS p n) : Prop :=
  (X.obj (n : Nat)).eqv s.σ s'.σ ∧ ∀ m τ, (X.obj (m + 1 + n : Nat)).eqv (s.ψ m τ) (s'.ψ m τ)

def CoS.act {n' n : Nat} (δ : DHom n' n) (s : CoS p n) : CoS p n' where
  σ := mp X δ s.σ
  ψ m τ := mp X (J (dId m) δ) (s.ψ m τ)
  ψ_eqv m {_ _} h := mp_eqv X _ (s.ψ_eqv m h)
  ψ_nat {m m'} g τ :=
    (X.obj _).trans (mp_eqv X _ (s.ψ_nat g τ))
      ((X.obj _).trans (mp_comp X _ _ _)
        ((X.obj _).trans
          (mp_resp X (fun i hi => (J_comp (dId m') g δ (dId n) i hi).trans
            ((J_resp (x := dComp (dId m') g) (x' := dComp g (dId m)) (y := dComp δ (dId n)) (y' := dComp (dId n') δ)
              (fun _ _ => rfl) (fun _ _ => rfl) i hi).trans (J_comp g (dId m) (dId n') δ i hi).symm)) _)
          ((X.obj _).symm (mp_comp X _ _ _))))
  ψ_K m τ :=
    (X.obj _).trans (mp_comp X _ _ _)
      ((X.obj _).trans (mp_resp X (g := inD m n) (fun _ hi => jmap_front (dId m) δ (Nat.lt_succ_of_le hi)) _)
        (s.ψ_K m τ))
  ψ_D m τ :=
    (X.obj _).trans (mp_comp X _ _ _)
      ((X.obj _).trans (mp_resp X (g := dComp δ (inK m n)) (fun j _ =>
          (jmap_back (dId m) δ j).trans (Nat.add_comm _ _)) _)
        ((X.obj _).trans ((X.obj _).symm (mp_comp X _ _ _)) (mp_eqv X δ (s.ψ_D m τ))))

variable (p)

/-- the coslice simplicial set X_p/ -/
def Coslice : SSet.{w} where
  obj := fun (n : Nat) => ⟨CoS p n, CoS.eqv,
    fun _ => ⟨(X.obj n).refl _, fun m _ => (X.obj (m + 1 + n : Nat)).refl _⟩,
    fun h => ⟨(X.obj _).symm h.1, fun m τ => (X.obj _).symm (h.2 m τ)⟩,
    fun h k => ⟨(X.obj _).trans h.1 k.1, fun m τ => (X.obj _).trans (h.2 m τ) (k.2 m τ)⟩⟩
  map δ s := CoS.act δ s
  map_eqv {_ _} δ {_ _} h := ⟨mp_eqv X δ h.1, fun m τ => mp_eqv X _ (h.2 m τ)⟩
  map_resp {_ _ _ _} s e :=
    ⟨mp_resp X e s.σ, fun m _ => mp_resp X (J_resp (x := dId m) (x' := dId m) (fun _ _ => rfl) e) _⟩
  map_id n s := ⟨X.map_id _ s.σ, fun m _ => mp_idl X _ (J_id m n) _⟩
  map_comp {_ _ _} f g s :=
    ⟨X.map_comp f g s.σ, fun m _ =>
      (X.obj _).trans
        (mp_resp X (f := J (dId m) (dComp f g)) (g := dComp (J (dId m) f) (J (dId m) g))
          (fun i hi => ((J_comp (dId m) (dId m) f g i hi).symm)) _)
        ((X.obj _).symm (mp_comp X _ _ _))⟩

/-- cocones under p and colimits: initial objects of the coslice -/
abbrev Cocone := (V (Coslice p)).car

def IsColimit (c : Cocone p) : Prop := Init (X := Coslice p) c

/-! ## transfer of terminal and initial objects -/

variable {Y : SSet.{w}} (F : PNat Y X) (G : PNat X Y)
  (hFG : ∀ (n : Nat) x, (X.obj (n : Nat)).eqv (F.app (n : Nat) (G.app (n : Nat) x)) x)

def bdryMap {n : Nat} (b : Bdry X n) : Bdry Y n where
  x i := G.app (n + 1 : Nat) (b.x i)
  compat i j hij hj :=
    (Y.obj _).trans ((Y.obj _).symm (app_dd G i _))
      ((Y.obj _).trans (G.app_eqv _ (b.compat i j hij hj)) (app_dd G j _))

def morMapT {x : (V X).car} {y : (V Y).car} (f : Mor (G.app (0 : Nat) x) y) : Mor x (F.app (0 : Nat) y) :=
  ⟨F.app (1 : Nat) f.1,
    (V X).trans ((V X).symm (app_dd F 1 f.1)) ((V X).trans (F.app_eqv _ f.2.1) (hFG 0 x)),
    (V X).trans ((V X).symm (app_dd F 0 f.1)) (F.app_eqv _ f.2.2)⟩

def morMapI {x : (V X).car} {y : (V Y).car} (f : Mor y (G.app (0 : Nat) x)) : Mor (F.app (0 : Nat) y) x :=
  ⟨F.app (1 : Nat) f.1,
    (V X).trans ((V X).symm (app_dd F 1 f.1)) (F.app_eqv _ f.2.1),
    (V X).trans ((V X).symm (app_dd F 0 f.1)) ((V X).trans (F.app_eqv _ f.2.2) (hFG 0 x))⟩

include hFG in
/-- terminal objects transfer along F when G F y = y -/
theorem term_transfer {y : (V Y).car} (hGF : (V Y).eqv (G.app (0 : Nat) (F.app (0 : Nat) y)) y)
    (hT : Term y) : Term (X := X) (F.app (0 : Nat) y) :=
  ⟨fun x => match hT.1 (G.app (0 : Nat) x) with
    | ⟨f⟩ => ⟨morMapT F G hFG f⟩,
   fun n b hb => match hT.2 n (bdryMap G b)
      ((V Y).trans ((V Y).symm (G.nat (cstL (n + 1)) (b.x 0))) ((V Y).trans (G.app_eqv _ hb) hGF)) with
    | ⟨σ, hσ⟩ => ⟨F.app _ σ, fun i hi =>
        (X.obj _).trans ((X.obj _).symm (app_dd F i σ)) ((X.obj _).trans (F.app_eqv _ (hσ i hi)) (hFG _ _))⟩⟩

include hFG in
/-- initial objects transfer along F when G F y = y -/
theorem init_transfer {y : (V Y).car} (hGF : (V Y).eqv (G.app (0 : Nat) (F.app (0 : Nat) y)) y)
    (hI : Init y) : Init (X := X) (F.app (0 : Nat) y) :=
  ⟨fun x => match hI.1 (G.app (0 : Nat) x) with
    | ⟨f⟩ => ⟨morMapI F G hFG f⟩,
   fun n b hb => match hI.2 n (bdryMap G b)
      ((V Y).trans ((V Y).symm (G.nat (cst0 (n + 1)) (b.x (n + 2)))) ((V Y).trans (G.app_eqv _ hb) hGF)) with
    | ⟨σ, hσ⟩ => ⟨F.app _ σ, fun i hi =>
        (X.obj _).trans ((X.obj _).symm (app_dd F i σ)) ((X.obj _).trans (F.app_eqv _ (hσ i hi)) (hFG _ _))⟩⟩

omit hFG in
theorem term_eqv {Z : SSet.{w}} {y y' : (V Z).car} (e : (V Z).eqv y y') (hT : Term y) : Term y' :=
  ⟨fun x => match hT.1 x with
    | ⟨f⟩ => ⟨⟨f.1, f.2.1, (V Z).trans f.2.2 e⟩⟩,
   fun n b hb => hT.2 n b ((V Z).trans hb ((V Z).symm e))⟩

omit hFG in
theorem init_eqv {Z : SSet.{w}} {y y' : (V Z).car} (e : (V Z).eqv y y') (hI : Init y) : Init y' :=
  ⟨fun x => match hI.1 x with
    | ⟨f⟩ => ⟨⟨f.1, (V Z).trans f.2.1 e, f.2.2⟩⟩,
   fun n b hb => hI.2 n b ((V Z).trans hb ((V Z).symm e))⟩

/-! ## the empty diagram -/

/-- the empty simplicial set -/
def K0 : SSet.{w} where
  obj _ := ⟨PEmpty, fun _ _ => True, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  map _ x := x
  map_eqv {_ _} _ {_ _} _ := trivial
  map_resp _ _ := trivial
  map_id _ _ := trivial
  map_comp _ _ _ := trivial

def p0 (X : SSet.{w}) : PNat K0 X where
  app _ e := PEmpty.elim e
  app_eqv _ {e _} _ := PEmpty.elim e
  nat _ e := PEmpty.elim e

def slF (X : SSet.{w}) : PNat (Slice (p0 X)) X where
  app _ s := s.σ
  app_eqv _ {_ _} h := h.1
  nat _ _ := (X.obj _).refl _

def slG (X : SSet.{w}) : PNat X (Slice (p0 X)) where
  app _ x := ⟨x, fun _ e => PEmpty.elim e, fun _ {e _} _ => PEmpty.elim e, fun _ e => PEmpty.elim e,
    fun _ e => PEmpty.elim e, fun _ e => PEmpty.elim e⟩
  app_eqv _ {_ _} h := ⟨h, fun _ e => PEmpty.elim e⟩
  nat _ _ := ⟨(X.obj _).refl _, fun _ e => PEmpty.elim e⟩

def coF (X : SSet.{w}) : PNat (Coslice (p0 X)) X where
  app _ s := s.σ
  app_eqv _ {_ _} h := h.1
  nat _ _ := (X.obj _).refl _

def coG (X : SSet.{w}) : PNat X (Coslice (p0 X)) where
  app _ x := ⟨x, fun _ e => PEmpty.elim e, fun _ {e _} _ => PEmpty.elim e, fun _ e => PEmpty.elim e,
    fun _ e => PEmpty.elim e, fun _ e => PEmpty.elim e⟩
  app_eqv _ {_ _} h := ⟨h, fun _ e => PEmpty.elim e⟩
  nat _ _ := ⟨(X.obj _).refl _, fun _ e => PEmpty.elim e⟩

/-- limits of the empty diagram are exactly the terminal objects -/
theorem limit_empty_iff (c : Cone (p0 X)) : IsLimit (p0 X) c ↔ Term (X := X) c.σ :=
  ⟨fun h => term_transfer (slF X) (slG X) (fun _ _ => (X.obj _).refl _)
      ⟨(X.obj _).refl _, fun _ e => PEmpty.elim e⟩ h,
   fun h => term_eqv (y := (slG X).app (0 : Nat) c.σ) ⟨(X.obj _).refl _, fun _ e => PEmpty.elim e⟩
      (term_transfer (slG X) (slF X) (fun _ _ => ⟨(X.obj _).refl _, fun _ e => PEmpty.elim e⟩)
        ((X.obj _).refl _) h)⟩

/-- colimits of the empty diagram are exactly the initial objects -/
theorem colimit_empty_iff (c : Cocone (p0 X)) : IsColimit (p0 X) c ↔ Init (X := X) c.σ :=
  ⟨fun h => init_transfer (coF X) (coG X) (fun _ _ => (X.obj _).refl _)
      ⟨(X.obj _).refl _, fun _ e => PEmpty.elim e⟩ h,
   fun h => init_eqv (y := (coG X).app (0 : Nat) c.σ) ⟨(X.obj _).refl _, fun _ e => PEmpty.elim e⟩
      (init_transfer (coG X) (coF X) (fun _ _ => ⟨(X.obj _).refl _, fun _ e => PEmpty.elim e⟩)
        ((X.obj _).refl _) h)⟩

end IC

end Found

#print axioms Found.IC.Coslice
#print axioms Found.IC.term_transfer
#print axioms Found.IC.init_transfer
#print axioms Found.IC.limit_empty_iff
#print axioms Found.IC.colimit_empty_iff
#print axioms Found.IC.term_eqv
#print axioms Found.IC.init_eqv
