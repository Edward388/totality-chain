/-
  T153 ((infinity,1)-categories), part 35. found/IC35 — extension along
  {0} x B ∪ Delta^1 x A ⊂ Delta^1 x B into a Kan complex, for every
  subcomplex A of a simplicial set B (lam1_ext): the argument of IC27–IC29
  (the simplicial set EL1 over B of prism extensions, boundary lifting by
  the canonical values and the Delta^1 prism IC34, a section by IC15) with
  Delta^1 and {0} in place of Delta^2 and Lambda^2_1.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC34

namespace Found

namespace IC

open Simp

universe w

/-- {0} as a condition on a map to [1] -/
def Lam1 {q : Nat} (u : DHom q 1) : Prop := ∀ r, r ≤ q → u.f r ≠ 1

theorem lam1_map {q' q : Nat} (g : DHom q' q) {u : DHom q 1} (h : Lam1 u) : Lam1 (dComp g u) :=
  fun r hr => h _ (g.bound r hr)

theorem lam1_eqv {q : Nat} {u u' : DHom q 1} (e : ∀ r, r ≤ q → u.f r = u'.f r) (h : Lam1 u) : Lam1 u' :=
  fun r hr e' => h r hr ((e r hr).trans e')

section part27

variable {B : SSet.{w}}

/-- {0} x B ∪ Delta^1 x A -/
def LA1 (A : Sub B) : Sub (SProd (Simp.{w} 1) B) where
  P q z := Lam1 z.1.down ∨ A.P q z.2
  P_eqv q {_ _} e h := h.elim (fun h => .inl (lam1_eqv e.1 h)) (fun h => .inr (A.P_eqv q e.2 h))
  P_map g _ h := h.elim (fun h => .inl (lam1_map g h)) (fun h => .inr (A.P_map g _ h))

/-- the point (u, v^* β) of Delta^1 x B -/
def pt1 {n q : Nat} (z : ((Pr1.{w} n).obj (q : Nat)).car) (β : (B.obj (n : Nat)).car) :
    ((SProd (Simp.{w} 1) B).obj (q : Nat)).car := (z.1, mp B (p1V z) β)

/-- id x g : Delta^1 x Delta^n' -> Delta^1 x Delta^n -/
def sMap1 {n' n : Nat} (g : DHom n' n) : PNat (Pr1.{w} n') (Pr1.{w} n) where
  app _ z := (z.1, ⟨dComp z.2.down g⟩)
  app_eqv _ {_ _} h := ⟨h.1, fun i hi => congrArg g.f (h.2 i hi)⟩
  nat _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable {X : SSet.{w}} (A : Sub B) (F : PMap (LA1 A) X)

/-- an n-simplex of EL1: a simplex β of B and a map Delta^1 x Delta^n -> X agreeing with F over β -/
structure EL1 (n : Nat) : Type w where
  β : (B.obj (n : Nat)).car
  φ : PNat (Pr1.{w} n) X
  agree : ∀ q (z : ((Pr1.{w} n).obj (q : Nat)).car) (h : (LA1 A).P q (pt1 z β)),
    (X.obj (q : Nat)).eqv (φ.app q z) (F.app q (pt1 z β) h)

variable {A F}

theorem pt1_comp {n' n q : Nat} (g : DHom n' n) (z : ((Pr1.{w} n').obj (q : Nat)).car) (β : (B.obj (n : Nat)).car) :
    ((SProd (Simp.{w} 1) B).obj (q : Nat)).eqv (pt1 z (mp B g β)) (pt1 ((sMap1 g).app q z) β) :=
  ⟨fun _ _ => rfl, mp_comp B _ g β⟩

def EL1.act {n' n : Nat} (g : DHom n' n) (e : EL1 A F n) : EL1 A F n' where
  β := mp B g e.β
  φ := pcomp (sMap1 g) e.φ
  agree q z h :=
    have h' := (LA1 A).P_eqv q (pt1_comp g z e.β) h
    (X.obj _).trans (e.agree q _ h') (F.app_eqv q (((SProd (Simp.{w} 1) B).obj _).symm (pt1_comp g z e.β)) h' h)

variable (A F)

/-- the simplicial set EL1 -/
def ELS1 : SSet.{w} where
  obj := fun (n : Nat) => ⟨EL1 A F n, fun e e' => (B.obj n).eqv e.β e'.β ∧
      ∀ q (z : ((Pr1.{w} n).obj (q : Nat)).car), (X.obj (q : Nat)).eqv (e.φ.app q z) (e'.φ.app q z),
    fun _ => ⟨(B.obj n).refl _, fun _ _ => (X.obj _).refl _⟩,
    fun h => ⟨(B.obj n).symm h.1, fun q z => (X.obj _).symm (h.2 q z)⟩,
    fun h h' => ⟨(B.obj n).trans h.1 h'.1, fun q z => (X.obj _).trans (h.2 q z) (h'.2 q z)⟩⟩
  map g e := EL1.act g e
  map_eqv {_ _} _ {_ _} h := ⟨B.map_eqv _ h.1, fun q _ => h.2 q _⟩
  map_resp {_ _ _ _} e hfg := ⟨B.map_resp e.β hfg, fun q z => e.φ.app_eqv q
    ⟨fun _ _ => rfl, fun i hi => hfg _ (z.2.down.bound i hi)⟩⟩
  map_id _ e := ⟨B.map_id _ e.β, fun q _ => e.φ.app_eqv q ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  map_comp _ _ e := ⟨B.map_comp _ _ e.β, fun q _ => e.φ.app_eqv q ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- the projection EL1 -> B -/
def piL1 : PNat (ELS1 A F) B where
  app _ e := e.β
  app_eqv _ {_ _} h := h.1
  nat _ _ := (B.obj _).refl _

/-- the identity simplex of Delta^q, paired with u -/
def idz1 {q : Nat} (u : ((Simp.{w} 1).obj (q : Nat)).car) : ((Pr1.{w} q).obj (q : Nat)).car := (u, ⟨dId q⟩)

/-- a section of EL1 -> B gives an extension of F to Delta^1 x B -/
theorem ext_of_sec1 (s : PNat B (ELS1 A F))
    (hs : ∀ (n : Nat) (β : (B.obj (n : Nat)).car), (B.obj (n : Nat)).eqv ((s.app (n : Nat) β).β) β) :
    ∃ Φ : PNat (SProd (Simp.{w} 1) B) X, ∀ q (z : ((SProd (Simp.{w} 1) B).obj (q : Nat)).car)
      (h : (LA1 A).P q z), (X.obj (q : Nat)).eqv (Φ.app q z) (F.app q z h) :=
  ⟨{ app := fun q z => (s.app q z.2).φ.app q (idz1 z.1)
     app_eqv := fun q {_ z'} e => (X.obj _).trans ((s.app_eqv q e.2).2 q _)
       ((s.app q z'.2).φ.app_eqv q ⟨e.1, fun _ _ => rfl⟩)
     nat := fun {_ _} g z => (X.obj _).trans ((s.nat g z.2).2 _ _)
       ((X.obj _).trans ((s.app _ z.2).φ.app_eqv _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
         ((s.app _ z.2).φ.nat g (idz1 z.1))) },
   fun q z h =>
    have e1 : ((SProd (Simp.{w} 1) B).obj (q : Nat)).eqv z (pt1 (idz1 z.1) ((s.app q z.2).β)) :=
      ⟨fun _ _ => rfl, (B.obj _).symm ((B.obj _).trans (mp_idl B (dId q) (fun _ _ => rfl) _) (hs q z.2))⟩
    (X.obj _).trans ((s.app q z.2).agree q (idz1 z.1) ((LA1 A).P_eqv q e1 h))
      (F.app_eqv q ((SProd (Simp.{w} 1) B).obj _ |>.symm e1) _ h)⟩



end part27

section part28

variable (Kw : ClW.{w}) (Kc : CP.Classical') {B X : SSet.{w}} {A : Sub B} {F : PMap (LA1 A) X} (hK : Kan X)

section glue

variable {M : Nat} (τ : (B.obj (M + 1 : Nat)).car) (xs : Nat → EL1 A F M)
  (hx : ∀ j, j ≤ M + 1 → (B.obj (M : Nat)).eqv (xs j).β (dd B j τ))
  (GC : ∀ q (u : DHom q 1) (w w' : DHom q M) (j j' : Nat), j < j' → j' ≤ M + 1 →
    (∀ r, r ≤ q → sk j (w.f r) = sk j' (w'.f r)) →
    (X.obj (q : Nat)).eqv ((xs j).φ.app q (⟨u⟩, ⟨w⟩)) ((xs j').φ.app q (⟨u⟩, ⟨w'⟩)))

/-- canonical values on A1: from a face, or from F on {0} x Delta^n -/
def Can1 {q : Nat} (z : ((Pr1.{w} (M + 1)).obj (q : Nat)).car) (x : (X.obj (q : Nat)).car) : Prop :=
  (∃ (j : Nat) (w : DHom q M), j ≤ M + 1 ∧ (∀ r, r ≤ q → (p1V z).f r = sk j (w.f r)) ∧
      (X.obj (q : Nat)).eqv x ((xs j).φ.app q (z.1, ⟨w⟩))) ∨
    (∃ hl : Lam1 z.1.down, (X.obj (q : Nat)).eqv x (F.app q (pt1 z τ) (.inl hl)))

include hx in
theorem pt1_face {q j : Nat} (hj : j ≤ M + 1) (z : ((Pr1.{w} (M + 1)).obj (q : Nat)).car) (w : DHom q M)
    (hw : ∀ r, r ≤ q → (p1V z).f r = sk j (w.f r)) :
    ((SProd (Simp.{w} 1) B).obj (q : Nat)).eqv (pt1 (B := B) ((z.1, ⟨w⟩) : ((Pr1.{w} M).obj (q : Nat)).car) (xs j).β)
      (pt1 z τ) :=
  ⟨fun _ _ => rfl, (B.obj _).trans (mp_eqv B w (hx j hj))
    ((B.obj _).trans (mp_comp B w (face M j) τ) (mp_resp B (fun r hr => (hw r hr).symm) τ))⟩

include hx in
theorem can1_F {q : Nat} {z : ((Pr1.{w} (M + 1)).obj (q : Nat)).car} {x : (X.obj (q : Nat)).car}
    (hc : Can1 τ xs z x) (h : (LA1 A).P q (pt1 z τ)) : (X.obj (q : Nat)).eqv x (F.app q (pt1 z τ) h) :=
  match hc with
  | .inl ⟨j, w, hj, hw, hxv⟩ =>
    have e := pt1_face τ xs hx hj z w hw
    (X.obj _).trans hxv ((X.obj _).trans ((xs j).agree q _ ((LA1 A).P_eqv q ((SProd (Simp.{w} 1) B).obj _ |>.symm e) h))
      (F.app_eqv q e _ h))
  | .inr ⟨_, hxv⟩ => (X.obj _).trans hxv (F.app_eqv q (((SProd (Simp.{w} 1) B).obj _).refl _) _ h)

include hx GC in
theorem can1_unique {q : Nat} {z : ((Pr1.{w} (M + 1)).obj (q : Nat)).car} {x y : (X.obj (q : Nat)).car}
    (hcx : Can1 τ xs z x) (hcy : Can1 τ xs z y) : (X.obj (q : Nat)).eqv x y :=
  match hcx, hcy with
  | .inl ⟨j, w, hj, hw, hxv⟩, .inl ⟨j', w', hj', hw', hyv⟩ =>
    have hww : ∀ r, r ≤ q → sk j (w.f r) = sk j' (w'.f r) := fun r hr => (hw r hr).symm.trans (hw' r hr)
    (X.obj _).trans hxv ((X.obj _).trans (match Nat.lt_or_ge j j' with
      | .inl h => GC q z.1.down w w' j j' h hj' hww
      | .inr h => match Nat.lt_or_ge j' j with
        | .inl h' => (X.obj _).symm (GC q z.1.down w' w j' j h' hj (fun r hr => (hww r hr).symm))
        | .inr h' => by
          have e : j = j' := Nat.le_antisymm h' h
          subst e
          exact (xs j).φ.app_eqv q ⟨fun _ _ => rfl, fun r hr => sk_inj (hww r hr)⟩) ((X.obj _).symm hyv))
  | .inl ⟨j, w, hj, hw, hxv⟩, .inr ⟨hl, hyv⟩ =>
    (X.obj _).trans (can1_F τ xs hx (.inl ⟨j, w, hj, hw, hxv⟩) (.inl hl)) ((X.obj _).symm hyv)
  | .inr ⟨hl, hxv⟩, .inl ⟨j, w, hj, hw, hyv⟩ =>
    (X.obj _).trans hxv ((X.obj _).symm (can1_F τ xs hx (.inl ⟨j, w, hj, hw, hyv⟩) (.inl hl)))
  | .inr ⟨_, hxv⟩, .inr ⟨_, hyv⟩ => (X.obj _).trans hxv ((X.obj _).symm hyv)

theorem can1_eqv {q : Nat} {z z' : ((Pr1.{w} (M + 1)).obj (q : Nat)).car} {x : (X.obj (q : Nat)).car}
    (e : ((Pr1.{w} (M + 1)).obj (q : Nat)).eqv z z') (hc : Can1 τ xs z x) : Can1 τ xs z' x :=
  match hc with
  | .inl ⟨j, w, hj, hw, hxv⟩ => .inl ⟨j, w, hj, fun r hr => (e.2 r hr).symm.trans (hw r hr),
      (X.obj _).trans hxv ((xs j).φ.app_eqv q ⟨e.1, fun _ _ => rfl⟩)⟩
  | .inr ⟨hl, hxv⟩ => .inr ⟨lam1_eqv e.1 hl, (X.obj _).trans hxv
      (F.app_eqv q ⟨e.1, mp_resp B e.2 τ⟩ _ _)⟩

theorem can1_map {q' q : Nat} (g : DHom q' q) {z : ((Pr1.{w} (M + 1)).obj (q : Nat)).car} {x : (X.obj (q : Nat)).car}
    (hc : Can1 τ xs z x) : Can1 τ xs (mp (Pr1.{w} (M + 1)) g z) (mp X g x) :=
  match hc with
  | .inl ⟨j, w, hj, hw, hxv⟩ => .inl ⟨j, dComp g w, hj, fun r hr => hw (g.f r) (g.bound r hr),
      (X.obj _).trans (mp_eqv X g hxv) ((X.obj _).symm ((xs j).φ.nat g (z.1, ⟨w⟩)))⟩
  | .inr ⟨hl, hxv⟩ => .inr ⟨lam1_map g hl, (X.obj _).trans (mp_eqv X g hxv)
      ((X.obj _).trans ((X.obj _).symm (F.nat g _ _)) (F.app_eqv q' (z := mp (SProd (Simp.{w} 1) B) g (pt1 z τ)) (z' := pt1 (mp (Pr1.{w} (M + 1)) g z) τ)
        ⟨fun _ _ => rfl, mp_comp B g (p1V z) τ⟩ _ _))⟩

theorem can1_ex {q : Nat} (z : ((Pr1.{w} (M + 1)).obj (q : Nat)).car) (h : (A1.{w} (n := M + 1)).P q z) :
    ∃ x, Can1 τ xs z x :=
  match h with
  | .inl h0 => ⟨_, .inr ⟨h0, (X.obj _).refl _⟩⟩
  | .inr ⟨y, hy, hv⟩ => ⟨_, .inl ⟨y, unsk (p1V z) y hy, hy, unsk_spec (p1V z) hy hv, (X.obj _).refl _⟩⟩

/-- the partial map on A1 given by the canonical values -/
def canMap1 : PMap (A1.{w} (n := M + 1)) X where
  app _ z h := Kw.ch (Can1 τ xs z) (can1_ex τ xs z h)
  app_eqv _ {z z'} e h h' := can1_unique τ xs hx GC (can1_eqv τ xs e (Kw.ch_spec (Can1 τ xs z) (can1_ex τ xs z h)))
    (Kw.ch_spec (Can1 τ xs z') (can1_ex τ xs z' h'))
  nat {_ _} g z h := can1_unique τ xs hx GC
    (Kw.ch_spec (Can1 τ xs (mp (Pr1.{w} (M + 1)) g z)) (can1_ex τ xs _ ((A1.{w} (n := M + 1)).P_map g z h)))
    (can1_map τ xs g (Kw.ch_spec (Can1 τ xs z) (can1_ex τ xs z h)))

theorem canMap1_spec {q : Nat} (z : ((Pr1.{w} (M + 1)).obj (q : Nat)).car) (h : (A1.{w} (n := M + 1)).P q z) :
    Can1 τ xs z ((canMap1 Kw τ xs hx GC).app q z h) :=
  Kw.ch_spec _ _

include Kw Kc in
/-- a simplex of Delta^(M+1) whose pullback of τ lies in A misses a vertex, unless τ lies in A -/
theorem miss_or_A1 {q : Nat} (v : DHom q (M + 1)) (hA : A.P q (mp B v τ)) (nA : ¬ A.P (M + 1) τ) :
    ∃ y, y ≤ M + 1 ∧ ∀ r, r ≤ q → v.f r ≠ y :=
  match Kw.lem (∃ y, y ≤ M + 1 ∧ ∀ r, r ≤ q → v.f r ≠ y) with
  | .inl h => h
  | .inr hn =>
    have hs : Surj v := fun j hj => match Kw.lem (∃ a, a ≤ q ∧ v.f a = j) with
      | .inl h => h
      | .inr h => absurd ⟨j, hj, fun r hr e => h ⟨r, hr, e⟩⟩ hn
    absurd (A.P_eqv (M + 1) (sec_pull Kc v hs (Nat.zero_le q) τ) (A.P_map _ _ hA)) nA

include Kw Kc hK hx GC in
/-- boundary lifting for EL1 -> B -/
theorem liftEL1 : ∃ e : EL1 A F (M + 1), (B.obj (M + 1 : Nat)).eqv e.β τ ∧
    ∀ j, j ≤ M + 1 → ((ELS1 A F).obj (M : Nat)).eqv (dd (ELS1 A F) j e) (xs j) :=
  match Kw.lem (A.P (M + 1) τ) with
  | .inl hA => ⟨⟨τ, { app := fun q z => F.app q (pt1 z τ) (.inr (A.P_map (p1V z) τ hA))
                      app_eqv := fun q {_ _} e => F.app_eqv q ⟨e.1, mp_resp B e.2 τ⟩ _ _
                      nat := fun {q' _} g z => (X.obj _).trans
                        (F.app_eqv q' (z := pt1 (mp (Pr1.{w} (M + 1)) g z) τ) (z' := mp (SProd (Simp.{w} 1) B) g (pt1 z τ))
                          ⟨fun _ _ => rfl, (B.obj _).symm (mp_comp B g (p1V z) τ)⟩ _ _)
                        (F.nat g (pt1 z τ) (.inr (A.P_map (p1V z) τ hA))) },
      fun q _ h => F.app_eqv q (((SProd (Simp.{w} 1) B).obj _).refl _) _ h⟩,
    (B.obj _).refl _,
    fun j hj => ⟨(B.obj _).symm (hx j hj), fun q z =>
      have e := pt1_face τ xs hx (z := (sMap1 (face M j)).app q z) hj z.2.down (fun _ _ => rfl)
      (X.obj _).trans (F.app_eqv q ((SProd (Simp.{w} 1) B).obj _ |>.symm e) _
          ((LA1 A).P_eqv q ((SProd (Simp.{w} 1) B).obj _ |>.symm e) (.inr (A.P_map _ τ hA))))
        ((X.obj _).symm ((xs j).agree q z _))⟩⟩
  | .inr nA => match prism1_ext Kw hK _ (canMap1 Kw τ xs hx GC) with
    | ⟨φ, hφ⟩ => ⟨⟨τ, φ, fun q z h =>
        have h0 : (A1.{w} (n := M + 1)).P q z := match Kw.lem (∃ y, y ≤ M + 1 ∧ ∀ r, r ≤ q → (p1V z).f r ≠ y) with
          | .inl hy => .inr hy
          | .inr hn => match h with
            | .inl hl => .inl hl
            | .inr hAv => absurd (miss_or_A1 Kw Kc τ (p1V z) hAv nA) hn
        (X.obj _).trans (hφ q z h0) (can1_F τ xs hx (canMap1_spec Kw τ xs hx GC z h0) h)⟩,
      (B.obj _).refl _,
      fun j hj => ⟨(B.obj _).symm (hx j hj), fun q z =>
        have h0 : (A1.{w} (n := M + 1)).P q ((sMap1 (face M j)).app q z) :=
          .inr ⟨j, hj, fun r _ => sk_ne j (z.2.down.f r)⟩
        (X.obj _).trans (hφ q _ h0) (can1_unique τ xs hx GC (canMap1_spec Kw τ xs hx GC _ h0)
          (.inl ⟨j, z.2.down, hj, fun _ _ => rfl, (X.obj _).refl _⟩))⟩⟩

end glue



end part28

section part29

variable (Kw : ClW.{w}) (Kc : CP.Classical') {B X : SSet.{w}} {A : Sub B} {F : PMap (LA1 A) X} (hK : Kan X)

/-- over a simplex of A the extension is F itself -/
def elA1 {n : Nat} (β : (B.obj (n : Nat)).car) (hA : A.P n β) : EL1 A F n :=
  ⟨β, { app := fun q z => F.app q (pt1 z β) (.inr (A.P_map (p1V z) β hA))
        app_eqv := fun q {_ _} e => F.app_eqv q ⟨e.1, mp_resp B e.2 β⟩ _ _
        nat := fun {q' _} g z => (X.obj _).trans
          (F.app_eqv q' (z := pt1 (mp (Pr1.{w} n) g z) β) (z' := mp (SProd (Simp.{w} 1) B) g (pt1 z β))
            ⟨fun _ _ => rfl, (B.obj _).symm (mp_comp B g (p1V z) β)⟩ _ _)
          (F.nat g (pt1 z β) (.inr (A.P_map (p1V z) β hA))) },
    fun q _ h => F.app_eqv q (((SProd (Simp.{w} 1) B).obj _).refl _) _ h⟩

section vertex

variable (β : (B.obj (0 : Nat)).car)

def Can10 {q : Nat} (z : ((Pr1.{w} 0).obj (q : Nat)).car) (x : (X.obj (q : Nat)).car) : Prop :=
  ∃ hl : Lam1 z.1.down, (X.obj (q : Nat)).eqv x (F.app q (pt1 z β) (.inl hl))

theorem lam1_of_A1 {q : Nat} {z : ((Pr1.{w} 0).obj (q : Nat)).car} (h : (A1.{w} (n := 0)).P q z) : Lam1 z.1.down :=
  match h with
  | .inl h0 => h0
  | .inr ⟨_, hy, hv⟩ =>
    have e0 : (p1V z).f 0 = 0 := Nat.eq_zero_of_le_zero ((p1V z).bound 0 (Nat.zero_le q))
    absurd (e0.trans (Nat.eq_zero_of_le_zero hy).symm) (hv 0 (Nat.zero_le q))

def canMap10 : PMap (A1.{w} (n := 0)) X where
  app q z h := F.app q (pt1 z β) (.inl (lam1_of_A1 h))
  app_eqv q {_ _} e _ _ := F.app_eqv q ⟨e.1, mp_resp B e.2 β⟩ _ _
  nat {q' _} g z _ := (X.obj _).trans
    (F.app_eqv q' (z := pt1 (mp (Pr1.{w} 0) g z) β) (z' := mp (SProd (Simp.{w} 1) B) g (pt1 z β))
      ⟨fun _ _ => rfl, (B.obj _).symm (mp_comp B g (p1V z) β)⟩ _ _) (F.nat g _ _)

include Kw hK in
theorem liftEL10 : ∃ e : EL1 A F 0, (B.obj (0 : Nat)).eqv e.β β :=
  match Kw.lem (A.P 0 β) with
  | .inl hA => ⟨elA1 β hA, (B.obj _).refl _⟩
  | .inr nA => match prism1_ext Kw hK _ (canMap10 β (F := F)) with
    | ⟨φ, hφ⟩ => ⟨⟨β, φ, fun q z h => match h with
        | .inl hl => (X.obj _).trans (hφ q z (.inl hl))
            (F.app_eqv q (((SProd (Simp.{w} 1) B).obj _).refl _) _ _)
        | .inr hAv =>
          have e : (B.obj (0 : Nat)).eqv (mp B (v0 q) (mp B (p1V z) β)) β :=
            (B.obj _).trans (mp_comp B _ _ β) (mp_idl B _ (fun _ hi =>
              (Nat.eq_zero_of_le_zero ((p1V z).bound 0 (Nat.zero_le q))).trans (Nat.eq_zero_of_le_zero hi).symm) β)
          absurd (A.P_eqv 0 e (A.P_map (v0 q) _ hAv)) nA⟩, (B.obj _).refl _⟩

end vertex

/-- the faces x_j of an edge of EL1 agree trivially -/
theorem gc1K (xs : Nat → EL1 A F 0) : ∀ q (u : DHom q 1) (w w' : DHom q 0) (j j' : Nat), j < j' → j' ≤ 0 + 1 →
    (∀ r, r ≤ q → sk j (w.f r) = sk j' (w'.f r)) →
    (X.obj (q : Nat)).eqv ((xs j).φ.app q (⟨u⟩, ⟨w⟩)) ((xs j').φ.app q (⟨u⟩, ⟨w'⟩))
  | q, _, w, w', j, j', hjj, hj', hw => by
    have e := hw 0 (Nat.zero_le q)
    rw [Nat.eq_zero_of_le_zero (w.bound 0 (Nat.zero_le q)), Nat.eq_zero_of_le_zero (w'.bound 0 (Nat.zero_le q))] at e
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hjj hj'))
    have hj1 : j' = 1 := Nat.le_antisymm hj' (Nat.lt_of_le_of_lt (Nat.zero_le j) hjj)
    subst hj0; subst hj1
    rw [sk_ge (Nat.le_refl 0), sk_lt (Nat.succ_pos 0)] at e
    exact Nat.noConfusion e

/-- the faces of a boundary of EL1 agree where they meet -/
theorem gcBK {n : Nat} (b : Bdry (ELS1 A F) n) : ∀ q (u : DHom q 1) (w w' : DHom q (n + 1)) (j j' : Nat), j < j' →
    j' ≤ n + 1 + 1 → (∀ r, r ≤ q → sk j (w.f r) = sk j' (w'.f r)) →
    (X.obj (q : Nat)).eqv ((b.x j).φ.app q (⟨u⟩, ⟨w⟩)) ((b.x j').φ.app q (⟨u⟩, ⟨w'⟩))
  | _, _, _, _, _, 0, hjj, _, _ => absurd hjj (Nat.not_lt_zero _)
  | q, u, w, w', j, J + 1, hjj, hj', hw =>
    have hjJ : j ≤ J := Nat.le_of_lt_succ hjj
    have hJ : J ≤ n + 1 := Nat.le_of_succ_le_succ hj'
    have hj : j ≤ n + 1 := Nat.le_trans hjJ hJ
    have hmiss : ∀ r, r ≤ q → w'.f r ≠ j := fun r hr e => sk_ne j (w.f r) (by
      rw [hw r hr, e, sk_lt (Nat.lt_succ_of_le hjJ)])
    have ht := unsk_spec w' hj hmiss
    have hwt : ∀ r, r ≤ q → w.f r = sk J ((unsk w' j hj).f r) := fun r hr =>
      sk_inj ((hw r hr).trans (by rw [ht r hr]; exact sk_sk hjJ _))
    let t := unsk w' j hj
    have m1 : (X.obj (q : Nat)).eqv ((b.x j).φ.app q (⟨u⟩, ⟨w⟩)) ((b.x j).φ.app q (⟨u⟩, ⟨dComp t (face n J)⟩)) :=
      (b.x j).φ.app_eqv q (x := (⟨u⟩, ⟨w⟩)) (y := (⟨u⟩, ⟨dComp t (face n J)⟩)) ⟨fun _ _ => rfl, hwt⟩
    have m2 : (X.obj (q : Nat)).eqv ((b.x j).φ.app q (⟨u⟩, ⟨dComp t (face n J)⟩))
        ((b.x (J + 1)).φ.app q (⟨u⟩, ⟨dComp t (face n j)⟩)) :=
      (X.obj _).symm ((b.compat j J hjJ hJ).2 q (⟨u⟩, ⟨t⟩))
    have m3 : (X.obj (q : Nat)).eqv ((b.x (J + 1)).φ.app q (⟨u⟩, ⟨dComp t (face n j)⟩))
        ((b.x (J + 1)).φ.app q (⟨u⟩, ⟨w'⟩)) :=
      (b.x (J + 1)).φ.app_eqv q (x := (⟨u⟩, ⟨dComp t (face n j)⟩)) (y := (⟨u⟩, ⟨w'⟩))
        ⟨fun _ _ => rfl, fun r hr => (ht r hr).symm⟩
    (X.obj _).trans m1 ((X.obj _).trans m2 m3)

include Kw Kc hK in
/-- {0} x B ∪ Delta^1 x A ⊂ Delta^1 x B: Kan complexes extend along it -/
theorem lam1_ext (A : Sub B) (F : PMap (LA1 A) X) :
    ∃ Φ : PNat (SProd (Simp.{w} 1) B) X, ∀ q (z : ((SProd (Simp.{w} 1) B).obj (q : Nat)).car)
      (h : (LA1 A).P q z), (X.obj (q : Nat)).eqv (Φ.app q z) (F.app q z h) :=
  have L0 : ∀ β : (B.obj (0 : Nat)).car, ∃ e : ((ELS1 A F).obj (0 : Nat)).car,
      (B.obj (0 : Nat)).eqv ((piL1 A F).app (0 : Nat) e) β := fun β => liftEL10 Kw hK β
  have L1 : ∀ (τ : (B.obj (1 : Nat)).car) (b0 b1 : ((ELS1 A F).obj (0 : Nat)).car),
      (B.obj (0 : Nat)).eqv ((piL1 A F).app (0 : Nat) b0) (dd B 0 τ) →
      (B.obj (0 : Nat)).eqv ((piL1 A F).app (0 : Nat) b1) (dd B 1 τ) →
      ∃ e : ((ELS1 A F).obj (1 : Nat)).car, (B.obj (1 : Nat)).eqv ((piL1 A F).app (1 : Nat) e) τ ∧
        ((ELS1 A F).obj (0 : Nat)).eqv (dd (ELS1 A F) 0 e) b0 ∧ ((ELS1 A F).obj (0 : Nat)).eqv (dd (ELS1 A F) 1 e) b1 :=
    fun τ b0 b1 h0 h1 =>
      match liftEL1 Kw Kc hK (M := 0) τ (fun j => match j with | 0 => b0 | _ + 1 => b1)
          (fun j hj => match j, hj with
            | 0, _ => h0
            | 1, _ => h1
            | _ + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _))
          (gc1K _) with
      | ⟨e, he, hf⟩ => ⟨e, he, hf 0 (Nat.zero_le _), hf 1 (Nat.le_refl _)⟩
  have L2 : ∀ (n : Nat) (τ : (B.obj (n + 2 : Nat)).car) (b : Bdry (ELS1 A F) n),
      (∀ j, j ≤ n + 2 → (B.obj (n + 1 : Nat)).eqv ((piL1 A F).app (n + 1 : Nat) (b.x j)) (dd B j τ)) →
      ∃ e : ((ELS1 A F).obj (n + 2 : Nat)).car, (B.obj (n + 2 : Nat)).eqv ((piL1 A F).app (n + 2 : Nat) e) τ ∧
        BFills b e :=
    fun n τ b hb => match liftEL1 Kw Kc hK (M := n + 1) τ b.x hb (gcBK b) with
      | ⟨e, he, hf⟩ => ⟨e, he, hf⟩
  ext_of_sec1 A F (secN Kw Kc (piL1 A F) L0 L1 L2) (fun n β => secN_proj Kw Kc (piL1 A F) L0 L1 L2 n β)

end part29

end IC

end Found

#print axioms Found.IC.ELS1
#print axioms Found.IC.ext_of_sec1
#print axioms Found.IC.liftEL1
#print axioms Found.IC.liftEL10
#print axioms Found.IC.gcBK
#print axioms Found.IC.lam1_ext
#print axioms Found.IC.lam1_map
#print axioms Found.IC.lam1_eqv
#print axioms Found.IC.pt1_comp
#print axioms Found.IC.pt1_face
#print axioms Found.IC.can1_F
#print axioms Found.IC.can1_unique
#print axioms Found.IC.can1_eqv
#print axioms Found.IC.can1_map
#print axioms Found.IC.can1_ex
#print axioms Found.IC.canMap1_spec
#print axioms Found.IC.miss_or_A1
#print axioms Found.IC.lam1_of_A1
#print axioms Found.IC.gc1K
