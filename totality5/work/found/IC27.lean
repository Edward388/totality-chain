/-
  T153 ((infinity,1)-categories), part 27. found/IC27 — extension along
  Lambda^2_1 x B ∪ Delta^2 x A ⊂ Delta^2 x B for a subcomplex A of B, I:
  the simplicial set EL over B whose n-simplices over β are maps
  Delta^2 x Delta^n -> X agreeing with the given F on the pullback of
  Lambda^2_1 x B ∪ Delta^2 x A along id x β; a section of EL -> B gives the
  extension (ext_of_sec).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC26

namespace Found

namespace IC

open Simp

universe w

/-- Lambda^2_1 as a condition on a map to [2] -/
def Lam {q : Nat} (u : DHom q 2) : Prop := (∀ r, r ≤ q → u.f r ≠ 0) ∨ (∀ r, r ≤ q → u.f r ≠ 2)

theorem lam_map {q' q : Nat} (g : DHom q' q) {u : DHom q 2} (h : Lam u) : Lam (dComp g u) :=
  h.elim (fun h => .inl fun r hr => h _ (g.bound r hr)) (fun h => .inr fun r hr => h _ (g.bound r hr))

theorem lam_eqv {q : Nat} {u u' : DHom q 2} (e : ∀ r, r ≤ q → u.f r = u'.f r) (h : Lam u) : Lam u' :=
  h.elim (fun h => .inl fun r hr e' => h r hr ((e r hr).trans e'))
    (fun h => .inr fun r hr e' => h r hr ((e r hr).trans e'))

variable {B : SSet.{w}}

/-- Lambda^2_1 x B ∪ Delta^2 x A -/
def LA (A : Sub B) : Sub (SProd (Simp.{w} 2) B) where
  P q z := Lam z.1.down ∨ A.P q z.2
  P_eqv q {_ _} e h := h.elim (fun h => .inl (lam_eqv e.1 h)) (fun h => .inr (A.P_eqv q e.2 h))
  P_map g _ h := h.elim (fun h => .inl (lam_map g h)) (fun h => .inr (A.P_map g _ h))

/-- the point (u, v^* β) of Delta^2 x B -/
def pt {n q : Nat} (z : ((Pr.{w} n).obj (q : Nat)).car) (β : (B.obj (n : Nat)).car) :
    ((SProd (Simp.{w} 2) B).obj (q : Nat)).car := (z.1, mp B (prV z) β)

/-- id x g : Delta^2 x Delta^n' -> Delta^2 x Delta^n -/
def sMap {n' n : Nat} (g : DHom n' n) : PNat (Pr.{w} n') (Pr.{w} n) where
  app _ z := (z.1, ⟨dComp z.2.down g⟩)
  app_eqv _ {_ _} h := ⟨h.1, fun i hi => congrArg g.f (h.2 i hi)⟩
  nat _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable {X : SSet.{w}} (A : Sub B) (F : PMap (LA A) X)

/-- an n-simplex of EL: a simplex β of B and a map Delta^2 x Delta^n -> X agreeing with F over β -/
structure EL (n : Nat) : Type w where
  β : (B.obj (n : Nat)).car
  φ : PNat (Pr.{w} n) X
  agree : ∀ q (z : ((Pr.{w} n).obj (q : Nat)).car) (h : (LA A).P q (pt z β)),
    (X.obj (q : Nat)).eqv (φ.app q z) (F.app q (pt z β) h)

variable {A F}

theorem pt_comp {n' n q : Nat} (g : DHom n' n) (z : ((Pr.{w} n').obj (q : Nat)).car) (β : (B.obj (n : Nat)).car) :
    ((SProd (Simp.{w} 2) B).obj (q : Nat)).eqv (pt z (mp B g β)) (pt ((sMap g).app q z) β) :=
  ⟨fun _ _ => rfl, mp_comp B _ g β⟩

def EL.act {n' n : Nat} (g : DHom n' n) (e : EL A F n) : EL A F n' where
  β := mp B g e.β
  φ := pcomp (sMap g) e.φ
  agree q z h :=
    have h' := (LA A).P_eqv q (pt_comp g z e.β) h
    (X.obj _).trans (e.agree q _ h') (F.app_eqv q (((SProd (Simp.{w} 2) B).obj _).symm (pt_comp g z e.β)) h' h)

variable (A F)

/-- the simplicial set EL -/
def ELS : SSet.{w} where
  obj := fun (n : Nat) => ⟨EL A F n, fun e e' => (B.obj n).eqv e.β e'.β ∧
      ∀ q (z : ((Pr.{w} n).obj (q : Nat)).car), (X.obj (q : Nat)).eqv (e.φ.app q z) (e'.φ.app q z),
    fun _ => ⟨(B.obj n).refl _, fun _ _ => (X.obj _).refl _⟩,
    fun h => ⟨(B.obj n).symm h.1, fun q z => (X.obj _).symm (h.2 q z)⟩,
    fun h h' => ⟨(B.obj n).trans h.1 h'.1, fun q z => (X.obj _).trans (h.2 q z) (h'.2 q z)⟩⟩
  map g e := EL.act g e
  map_eqv {_ _} _ {_ _} h := ⟨B.map_eqv _ h.1, fun q _ => h.2 q _⟩
  map_resp {_ _ _ _} e hfg := ⟨B.map_resp e.β hfg, fun q z => e.φ.app_eqv q
    ⟨fun _ _ => rfl, fun i hi => hfg _ (z.2.down.bound i hi)⟩⟩
  map_id _ e := ⟨B.map_id _ e.β, fun q _ => e.φ.app_eqv q ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  map_comp _ _ e := ⟨B.map_comp _ _ e.β, fun q _ => e.φ.app_eqv q ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- the projection EL -> B -/
def piL : PNat (ELS A F) B where
  app _ e := e.β
  app_eqv _ {_ _} h := h.1
  nat _ _ := (B.obj _).refl _

/-- the identity simplex of Delta^q, paired with u -/
def idz {q : Nat} (u : ((Simp.{w} 2).obj (q : Nat)).car) : ((Pr.{w} q).obj (q : Nat)).car := (u, ⟨dId q⟩)

/-- a section of EL -> B gives an extension of F to Delta^2 x B -/
theorem ext_of_sec (s : PNat B (ELS A F))
    (hs : ∀ (n : Nat) (β : (B.obj (n : Nat)).car), (B.obj (n : Nat)).eqv ((s.app (n : Nat) β).β) β) :
    ∃ Φ : PNat (SProd (Simp.{w} 2) B) X, ∀ q (z : ((SProd (Simp.{w} 2) B).obj (q : Nat)).car)
      (h : (LA A).P q z), (X.obj (q : Nat)).eqv (Φ.app q z) (F.app q z h) :=
  ⟨{ app := fun q z => (s.app q z.2).φ.app q (idz z.1)
     app_eqv := fun q {_ z'} e => (X.obj _).trans ((s.app_eqv q e.2).2 q _)
       ((s.app q z'.2).φ.app_eqv q ⟨e.1, fun _ _ => rfl⟩)
     nat := fun {_ _} g z => (X.obj _).trans ((s.nat g z.2).2 _ _)
       ((X.obj _).trans ((s.app _ z.2).φ.app_eqv _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
         ((s.app _ z.2).φ.nat g (idz z.1))) },
   fun q z h =>
    have e1 : ((SProd (Simp.{w} 2) B).obj (q : Nat)).eqv z (pt (idz z.1) ((s.app q z.2).β)) :=
      ⟨fun _ _ => rfl, (B.obj _).symm ((B.obj _).trans (mp_idl B (dId q) (fun _ _ => rfl) _) (hs q z.2))⟩
    (X.obj _).trans ((s.app q z.2).agree q (idz z.1) ((LA A).P_eqv q e1 h))
      (F.app_eqv q ((SProd (Simp.{w} 2) B).obj _ |>.symm e1) _ h)⟩

end IC

end Found

#print axioms Found.IC.LA
#print axioms Found.IC.ELS
#print axioms Found.IC.piL
#print axioms Found.IC.ext_of_sec
#print axioms Found.IC.lam_map
#print axioms Found.IC.lam_eqv
#print axioms Found.IC.pt_comp
