/-
  T153 ((infinity,1)-categories), part 28. found/IC28 — extension along
  Lambda^2_1 x B ∪ Delta^2 x A ⊂ Delta^2 x B, II: boundary lifting for
  EL -> B.  Given τ in B_(M+1) and simplices x_j of EL over the faces of τ
  that agree where two faces meet (GC), the canonical values (x_j on
  Delta^2 x (j-th face), F on Lambda^2_1 x Delta^(M+1)) form a partial map
  on A0 = Lambda^2_1 x Delta^(M+1) ∪ Delta^2 x ∂Delta^(M+1); the prism
  extension (IC26) fills it, and the result agrees with F over τ because a
  surjection has a section (when τ is not in A); when τ is in A the filler
  is F itself.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC27

namespace Found

namespace IC

open Simp

universe w

theorem sk_inj {i a b : Nat} (h : sk i a = sk i b) : a = b :=
  match Nat.lt_or_ge a i, Nat.lt_or_ge b i with
  | .inl ha, .inl hb => by rw [sk_lt ha, sk_lt hb] at h; exact h
  | .inl ha, .inr hb => by
    rw [sk_lt ha, sk_ge hb] at h
    have hba : b < a := Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_of_eq h.symm)
    exact absurd (Nat.lt_trans (Nat.lt_of_lt_of_le ha hb) hba) (Nat.lt_irrefl a)
  | .inr ha, .inl hb => by
    rw [sk_ge ha, sk_lt hb] at h
    have hab : a < b := Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_of_eq h)
    exact absurd (Nat.lt_trans (Nat.lt_of_lt_of_le hb ha) hab) (Nat.lt_irrefl b)
  | .inr ha, .inr hb => by rw [sk_ge ha, sk_ge hb] at h; exact congrArg Nat.pred h

/-- a map that misses j factors through the j-th face -/
def unsk {q M : Nat} (v : DHom q (M + 1)) (j : Nat) (hj : j ≤ M + 1) : DHom q M :=
  dComp v (degen M (Nat.pred j) (Nat.pred_le_pred hj))

theorem unsk_spec {q M : Nat} (v : DHom q (M + 1)) {j : Nat} (hj : j ≤ M + 1) (hv : ∀ r, r ≤ q → v.f r ≠ j) :
    ∀ r, r ≤ q → v.f r = sk j ((unsk v j hj).f r) := fun r hr => (sk_dg (hv r hr)).symm

variable (Kw : ClW.{w}) (Kc : CP.Classical') {B X : SSet.{w}} {A : Sub B} {F : PMap (LA A) X} (hQ : Quasi X)

section glue

variable {M : Nat} (τ : (B.obj (M + 1 : Nat)).car) (xs : Nat → EL A F M)
  (hx : ∀ j, j ≤ M + 1 → (B.obj (M : Nat)).eqv (xs j).β (dd B j τ))
  (GC : ∀ q (u : DHom q 2) (w w' : DHom q M) (j j' : Nat), j < j' → j' ≤ M + 1 →
    (∀ r, r ≤ q → sk j (w.f r) = sk j' (w'.f r)) →
    (X.obj (q : Nat)).eqv ((xs j).φ.app q (⟨u⟩, ⟨w⟩)) ((xs j').φ.app q (⟨u⟩, ⟨w'⟩)))

/-- canonical values on A0: from a face, or from F on Lambda^2_1 -/
def Can {q : Nat} (z : ((Pr.{w} (M + 1)).obj (q : Nat)).car) (x : (X.obj (q : Nat)).car) : Prop :=
  (∃ (j : Nat) (w : DHom q M), j ≤ M + 1 ∧ (∀ r, r ≤ q → (prV z).f r = sk j (w.f r)) ∧
      (X.obj (q : Nat)).eqv x ((xs j).φ.app q (z.1, ⟨w⟩))) ∨
    (∃ hl : Lam z.1.down, (X.obj (q : Nat)).eqv x (F.app q (pt z τ) (.inl hl)))

include hx in
theorem pt_face {q j : Nat} (hj : j ≤ M + 1) (z : ((Pr.{w} (M + 1)).obj (q : Nat)).car) (w : DHom q M)
    (hw : ∀ r, r ≤ q → (prV z).f r = sk j (w.f r)) :
    ((SProd (Simp.{w} 2) B).obj (q : Nat)).eqv (pt (B := B) ((z.1, ⟨w⟩) : ((Pr.{w} M).obj (q : Nat)).car) (xs j).β)
      (pt z τ) :=
  ⟨fun _ _ => rfl, (B.obj _).trans (mp_eqv B w (hx j hj))
    ((B.obj _).trans (mp_comp B w (face M j) τ) (mp_resp B (fun r hr => (hw r hr).symm) τ))⟩

include hx in
theorem can_F {q : Nat} {z : ((Pr.{w} (M + 1)).obj (q : Nat)).car} {x : (X.obj (q : Nat)).car}
    (hc : Can τ xs z x) (h : (LA A).P q (pt z τ)) : (X.obj (q : Nat)).eqv x (F.app q (pt z τ) h) :=
  match hc with
  | .inl ⟨j, w, hj, hw, hxv⟩ =>
    have e := pt_face τ xs hx hj z w hw
    (X.obj _).trans hxv ((X.obj _).trans ((xs j).agree q _ ((LA A).P_eqv q ((SProd (Simp.{w} 2) B).obj _ |>.symm e) h))
      (F.app_eqv q e _ h))
  | .inr ⟨_, hxv⟩ => (X.obj _).trans hxv (F.app_eqv q (((SProd (Simp.{w} 2) B).obj _).refl _) _ h)

include hx GC in
theorem can_unique {q : Nat} {z : ((Pr.{w} (M + 1)).obj (q : Nat)).car} {x y : (X.obj (q : Nat)).car}
    (hcx : Can τ xs z x) (hcy : Can τ xs z y) : (X.obj (q : Nat)).eqv x y :=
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
    (X.obj _).trans (can_F τ xs hx (.inl ⟨j, w, hj, hw, hxv⟩) (.inl hl)) ((X.obj _).symm hyv)
  | .inr ⟨hl, hxv⟩, .inl ⟨j, w, hj, hw, hyv⟩ =>
    (X.obj _).trans hxv ((X.obj _).symm (can_F τ xs hx (.inl ⟨j, w, hj, hw, hyv⟩) (.inl hl)))
  | .inr ⟨_, hxv⟩, .inr ⟨_, hyv⟩ => (X.obj _).trans hxv ((X.obj _).symm hyv)

theorem can_eqv {q : Nat} {z z' : ((Pr.{w} (M + 1)).obj (q : Nat)).car} {x : (X.obj (q : Nat)).car}
    (e : ((Pr.{w} (M + 1)).obj (q : Nat)).eqv z z') (hc : Can τ xs z x) : Can τ xs z' x :=
  match hc with
  | .inl ⟨j, w, hj, hw, hxv⟩ => .inl ⟨j, w, hj, fun r hr => (e.2 r hr).symm.trans (hw r hr),
      (X.obj _).trans hxv ((xs j).φ.app_eqv q ⟨e.1, fun _ _ => rfl⟩)⟩
  | .inr ⟨hl, hxv⟩ => .inr ⟨lam_eqv e.1 hl, (X.obj _).trans hxv
      (F.app_eqv q ⟨e.1, mp_resp B e.2 τ⟩ _ _)⟩

theorem can_map {q' q : Nat} (g : DHom q' q) {z : ((Pr.{w} (M + 1)).obj (q : Nat)).car} {x : (X.obj (q : Nat)).car}
    (hc : Can τ xs z x) : Can τ xs (mp (Pr.{w} (M + 1)) g z) (mp X g x) :=
  match hc with
  | .inl ⟨j, w, hj, hw, hxv⟩ => .inl ⟨j, dComp g w, hj, fun r hr => hw (g.f r) (g.bound r hr),
      (X.obj _).trans (mp_eqv X g hxv) ((X.obj _).symm ((xs j).φ.nat g (z.1, ⟨w⟩)))⟩
  | .inr ⟨hl, hxv⟩ => .inr ⟨lam_map g hl, (X.obj _).trans (mp_eqv X g hxv)
      ((X.obj _).trans ((X.obj _).symm (F.nat g _ _)) (F.app_eqv q' (z := mp (SProd (Simp.{w} 2) B) g (pt z τ)) (z' := pt (mp (Pr.{w} (M + 1)) g z) τ)
        ⟨fun _ _ => rfl, mp_comp B g (prV z) τ⟩ _ _))⟩

theorem can_ex {q : Nat} (z : ((Pr.{w} (M + 1)).obj (q : Nat)).car) (h : (A0.{w} (n := M + 1)).P q z) :
    ∃ x, Can τ xs z x :=
  match h with
  | .inl (.inl h0) => ⟨_, .inr ⟨.inl h0, (X.obj _).refl _⟩⟩
  | .inl (.inr h2) => ⟨_, .inr ⟨.inr h2, (X.obj _).refl _⟩⟩
  | .inr ⟨y, hy, hv⟩ => ⟨_, .inl ⟨y, unsk (prV z) y hy, hy, unsk_spec (prV z) hy hv, (X.obj _).refl _⟩⟩

/-- the partial map on A0 given by the canonical values -/
def canMap : PMap (A0.{w} (n := M + 1)) X where
  app _ z h := Kw.ch (Can τ xs z) (can_ex τ xs z h)
  app_eqv _ {z z'} e h h' := can_unique τ xs hx GC (can_eqv τ xs e (Kw.ch_spec (Can τ xs z) (can_ex τ xs z h)))
    (Kw.ch_spec (Can τ xs z') (can_ex τ xs z' h'))
  nat {_ _} g z h := can_unique τ xs hx GC
    (Kw.ch_spec (Can τ xs (mp (Pr.{w} (M + 1)) g z)) (can_ex τ xs _ ((A0.{w} (n := M + 1)).P_map g z h)))
    (can_map τ xs g (Kw.ch_spec (Can τ xs z) (can_ex τ xs z h)))

theorem canMap_spec {q : Nat} (z : ((Pr.{w} (M + 1)).obj (q : Nat)).car) (h : (A0.{w} (n := M + 1)).P q z) :
    Can τ xs z ((canMap Kw τ xs hx GC).app q z h) :=
  Kw.ch_spec _ _

include Kw Kc in
/-- a simplex of Delta^(M+1) whose pullback of τ lies in A misses a vertex, unless τ lies in A -/
theorem miss_or_A {q : Nat} (v : DHom q (M + 1)) (hA : A.P q (mp B v τ)) (nA : ¬ A.P (M + 1) τ) :
    ∃ y, y ≤ M + 1 ∧ ∀ r, r ≤ q → v.f r ≠ y :=
  match Kw.lem (∃ y, y ≤ M + 1 ∧ ∀ r, r ≤ q → v.f r ≠ y) with
  | .inl h => h
  | .inr hn =>
    have hs : Surj v := fun j hj => match Kw.lem (∃ a, a ≤ q ∧ v.f a = j) with
      | .inl h => h
      | .inr h => absurd ⟨j, hj, fun r hr e => h ⟨r, hr, e⟩⟩ hn
    absurd (A.P_eqv (M + 1) (sec_pull Kc v hs (Nat.zero_le q) τ) (A.P_map _ _ hA)) nA

include Kw Kc hQ hx GC in
/-- boundary lifting for EL -> B -/
theorem liftEL : ∃ e : EL A F (M + 1), (B.obj (M + 1 : Nat)).eqv e.β τ ∧
    ∀ j, j ≤ M + 1 → ((ELS A F).obj (M : Nat)).eqv (dd (ELS A F) j e) (xs j) :=
  match Kw.lem (A.P (M + 1) τ) with
  | .inl hA => ⟨⟨τ, { app := fun q z => F.app q (pt z τ) (.inr (A.P_map (prV z) τ hA))
                      app_eqv := fun q {_ _} e => F.app_eqv q ⟨e.1, mp_resp B e.2 τ⟩ _ _
                      nat := fun {q' _} g z => (X.obj _).trans
                        (F.app_eqv q' (z := pt (mp (Pr.{w} (M + 1)) g z) τ) (z' := mp (SProd (Simp.{w} 2) B) g (pt z τ))
                          ⟨fun _ _ => rfl, (B.obj _).symm (mp_comp B g (prV z) τ)⟩ _ _)
                        (F.nat g (pt z τ) (.inr (A.P_map (prV z) τ hA))) },
      fun q _ h => F.app_eqv q (((SProd (Simp.{w} 2) B).obj _).refl _) _ h⟩,
    (B.obj _).refl _,
    fun j hj => ⟨(B.obj _).symm (hx j hj), fun q z =>
      have e := pt_face τ xs hx (z := (sMap (face M j)).app q z) hj z.2.down (fun _ _ => rfl)
      (X.obj _).trans (F.app_eqv q ((SProd (Simp.{w} 2) B).obj _ |>.symm e) _
          ((LA A).P_eqv q ((SProd (Simp.{w} 2) B).obj _ |>.symm e) (.inr (A.P_map _ τ hA))))
        ((X.obj _).symm ((xs j).agree q z _))⟩⟩
  | .inr nA => match prism_ext Kw hQ (canMap Kw τ xs hx GC) with
    | ⟨φ, hφ⟩ => ⟨⟨τ, φ, fun q z h =>
        have h0 : (A0.{w} (n := M + 1)).P q z := match Kw.lem (∃ y, y ≤ M + 1 ∧ ∀ r, r ≤ q → (prV z).f r ≠ y) with
          | .inl hy => .inr hy
          | .inr hn => match h with
            | .inl (.inl hl) => .inl (.inl hl)
            | .inl (.inr hl) => .inl (.inr hl)
            | .inr hAv => absurd (miss_or_A Kw Kc τ (prV z) hAv nA) hn
        (X.obj _).trans (hφ q z h0) (can_F τ xs hx (canMap_spec Kw τ xs hx GC z h0) h)⟩,
      (B.obj _).refl _,
      fun j hj => ⟨(B.obj _).symm (hx j hj), fun q z =>
        have h0 : (A0.{w} (n := M + 1)).P q ((sMap (face M j)).app q z) :=
          .inr ⟨j, hj, fun r _ => sk_ne j (z.2.down.f r)⟩
        (X.obj _).trans (hφ q _ h0) (can_unique τ xs hx GC (canMap_spec Kw τ xs hx GC _ h0)
          (.inl ⟨j, z.2.down, hj, fun _ _ => rfl, (X.obj _).refl _⟩))⟩⟩

end glue

end IC

end Found

#print axioms Found.IC.sk_inj
#print axioms Found.IC.can_unique
#print axioms Found.IC.canMap
#print axioms Found.IC.miss_or_A
#print axioms Found.IC.liftEL
#print axioms Found.IC.unsk_spec
#print axioms Found.IC.pt_face
#print axioms Found.IC.can_F
#print axioms Found.IC.can_eqv
#print axioms Found.IC.can_map
#print axioms Found.IC.can_ex
#print axioms Found.IC.canMap_spec
