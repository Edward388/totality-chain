/-
  T153 ((infinity,1)-categories), part 33. found/IC33 — the attaching engine
  for any horn (IC22 generalised): a partial map on A into X extends over
  A ∪ <σ> when A ∩ <σ> is the horn Lambda^(e+2)_k (any k) and X fills that
  horn; e.g. X a Kan complex.  Packaged as one step ext_stepG.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC32

namespace Found

namespace IC

open Simp

universe w

section gattach

variable {B X : SSet.{w}}

variable (Kw : ClW.{w}) {A : Sub B} (F : PMap A X) {e k : Nat} (σ : (B.obj (e + 2 : Nat)).car)
  (d0 : Nat) (hd0 : d0 ≤ e + 2) (hd0k : d0 ≠ k) (fillH : ∀ h : Horn X e k, ∃ τ, Fills h τ)
  (inj : ∀ (q : Nat) (g g' : DHom q (e + 2)), (B.obj (q : Nat)).eqv (mp B g σ) (mp B g' σ) →
    ∀ r, r ≤ q → g.f r = g'.f r)
  (hornIn : ∀ (q : Nat) (g : DHom q (e + 2)), A.P q (mp B g σ) → ∃ i, i ≤ e + 2 ∧ i ≠ k ∧ ∀ r, r ≤ q → g.f r ≠ i)
  (hornOut : ∀ i, i ≤ e + 2 → i ≠ k → A.P (e + 1) (dd B i σ))

/-- the faces of σ, read through F -/
def faceValG (i : Nat) : (X.obj (e + 1 : Nat)).car :=
  Kw.ch (fun x => ∀ h : A.P (e + 1) (dd B i σ), (X.obj (e + 1 : Nat)).eqv x (F.app _ _ h))
    (match Kw.lem (A.P (e + 1) (dd B i σ)) with
      | .inl h => ⟨F.app _ _ h, fun h' => F.app_eqv _ ((B.obj _).refl _) h h'⟩
      | .inr h => ⟨F.app _ _ (hornOut d0 hd0 hd0k),
          fun h' => absurd h' h⟩)

include hd0 hd0k hornOut in
theorem faceVal_specG (i : Nat) (h : A.P (e + 1) (dd B i σ)) :
    (X.obj (e + 1 : Nat)).eqv (faceValG Kw F σ d0 hd0 hd0k hornOut i) (F.app _ _ h) :=
  Kw.ch_spec (fun x => ∀ h : A.P (e + 1) (dd B i σ), (X.obj (e + 1 : Nat)).eqv x (F.app _ _ h)) _ h

/-- the horn of X given by the faces of σ -/
def hornSG : Horn X e k where
  x := faceValG Kw F σ d0 hd0 hd0k hornOut
  compat i j hij hj hi hj1 :=
    have hi' := hornOut i (Nat.le_trans hij (Nat.le_succ_of_le hj)) hi
    have hj' := hornOut (j + 1) (Nat.succ_le_succ hj) hj1
    (X.obj _).trans (mp_eqv X _ (faceVal_specG Kw F σ d0 hd0 hd0k hornOut (j + 1) hj'))
      ((X.obj _).trans ((X.obj _).symm (F.nat (face e i) _ hj'))
        ((X.obj _).trans (F.app_eqv _ (dd_dd B hij σ) _ (A.P_map (face e j) _ hi'))
          ((X.obj _).trans (F.nat (face e j) _ hi')
            (mp_eqv X _ ((X.obj _).symm (faceVal_specG Kw F σ d0 hd0 hd0k hornOut i hi'))))))

variable (τ : (X.obj (e + 2 : Nat)).car) (hτ : Fills (hornSG Kw F σ d0 hd0 hd0k hornOut) τ)

include hornIn hτ in
/-- on A ∩ <σ>, F agrees with the pullbacks of the filler τ -/
theorem consistG (q : Nat) (g : DHom q (e + 2)) (hA : A.P q (mp B g σ)) :
    (X.obj (q : Nat)).eqv (F.app q (mp B g σ) hA) (mp X g τ) :=
  match hornIn q g hA with
  | ⟨i, hi, hik, hmiss⟩ =>
    have hf : ∀ r, r ≤ q → g.f r =
        (dComp (dComp g (degen (e + 1) (Nat.pred i) (Nat.pred_le_pred hi))) (face (e + 1) i)).f r :=
      fun r hr => (sk_dg (hmiss r hr)).symm
    have hi' := hornOut i hi hik
    (X.obj _).trans (F.app_eqv q (pull B hf σ) hA (A.P_map _ _ hi'))
      ((X.obj _).trans (F.nat _ _ hi')
        ((X.obj _).trans (mp_eqv X _ ((X.obj _).symm (faceVal_specG Kw F σ d0 hd0 hd0k hornOut i hi')))
          ((X.obj _).trans (mp_eqv X _ ((X.obj _).symm (hτ i hi hik)))
            ((X.obj _).symm (pull X hf τ)))))

/-- the defining property of the extended value -/
def extPG (q : Nat) (z : (B.obj (q : Nat)).car) (x : (X.obj (q : Nat)).car) : Prop :=
  (∀ hA : A.P q z, (X.obj (q : Nat)).eqv x (F.app q z hA)) ∧
  (∀ g : DHom q (e + 2), (B.obj (q : Nat)).eqv z (mp B g σ) → (X.obj (q : Nat)).eqv x (mp X g τ))

include hornIn hτ inj in
theorem extP_exG (q : Nat) (z : (B.obj (q : Nat)).car) (h : (genSub A σ).P q z) :
    ∃ x, extPG F σ τ q z x :=
  match Kw.lem (A.P q z) with
  | .inl hA => ⟨F.app q z hA, fun hA' => F.app_eqv q ((B.obj _).refl z) hA hA',
      fun g hg => (X.obj _).trans (F.app_eqv q hg hA (A.P_eqv q hg hA))
        (consistG Kw F σ d0 hd0 hd0k hornIn hornOut τ hτ q g (A.P_eqv q hg hA))⟩
  | .inr nA => match h with
    | .inl hA => absurd hA nA
    | .inr ⟨g, hg⟩ => ⟨mp X g τ, fun hA => absurd hA nA,
        fun g' hg' => mp_resp X (inj q g g' ((B.obj _).trans ((B.obj _).symm hg) hg')) τ⟩

/-- the extended value at a simplex of A ∪ <σ> -/
def extAG (q : Nat) (z : (B.obj (q : Nat)).car) (h : (genSub A σ).P q z) : (X.obj (q : Nat)).car :=
  Kw.ch (extPG F σ τ q z) (extP_exG Kw F σ d0 hd0 hd0k inj hornIn hornOut τ hτ q z h)

theorem extA_specG (q : Nat) (z : (B.obj (q : Nat)).car) (h : (genSub A σ).P q z) :
    extPG F σ τ q z (extAG Kw F σ d0 hd0 hd0k inj hornIn hornOut τ hτ q z h) :=
  Kw.ch_spec _ _

/-- the extension of F to A ∪ <σ> -/
def extMapG : PMap (genSub A σ) X where
  app := extAG Kw F σ d0 hd0 hd0k inj hornIn hornOut τ hτ
  app_eqv q {z z'} e hz hz' := match Kw.lem (A.P q z) with
    | .inl hA => (X.obj _).trans ((extA_specG Kw F σ d0 hd0 hd0k inj hornIn hornOut τ hτ q z hz).1 hA)
        ((X.obj _).trans (F.app_eqv q e hA (A.P_eqv q e hA))
          ((X.obj _).symm ((extA_specG Kw F σ d0 hd0 hd0k inj hornIn hornOut τ hτ q z' hz').1 (A.P_eqv q e hA))))
    | .inr nA => match hz with
      | .inl hA => absurd hA nA
      | .inr ⟨g, hg⟩ => (X.obj _).trans ((extA_specG Kw F σ d0 hd0 hd0k inj hornIn hornOut τ hτ q z hz).2 g hg)
          ((X.obj _).symm ((extA_specG Kw F σ d0 hd0 hd0k inj hornIn hornOut τ hτ q z' hz').2 g
            ((B.obj _).trans ((B.obj _).symm e) hg)))
  nat {q' q} f z hz := match Kw.lem (A.P q z) with
    | .inl hA => (X.obj _).trans
        ((extA_specG Kw F σ d0 hd0 hd0k inj hornIn hornOut τ hτ q' _ _).1 (A.P_map f z hA))
        ((X.obj _).trans (F.nat f z hA)
          (mp_eqv X f ((X.obj _).symm ((extA_specG Kw F σ d0 hd0 hd0k inj hornIn hornOut τ hτ q z hz).1 hA))))
    | .inr nA => match hz with
      | .inl hA => absurd hA nA
      | .inr ⟨g, hg⟩ => (X.obj _).trans
          ((extA_specG Kw F σ d0 hd0 hd0k inj hornIn hornOut τ hτ q' _ _).2 (dComp f g)
            ((B.obj _).trans (mp_eqv B f hg) (mp_comp B f g σ)))
          ((X.obj _).trans ((X.obj _).symm (mp_comp X f g τ))
            (mp_eqv X f ((X.obj _).symm ((extA_specG Kw F σ d0 hd0 hd0k inj hornIn hornOut τ hτ q z hz).2 g hg))))

include Kw hd0 hd0k fillH inj hornIn hornOut in
/-- the attaching step: a partial map on A into a quasi-category extends over an inner horn
    A ∩ <σ> = Λ^(e+2)_k to A ∪ <σ> -/
theorem attachG : ∃ G : PMap (genSub A σ) X,
    ∀ q (z : (B.obj (q : Nat)).car) (hA : A.P q z), (X.obj (q : Nat)).eqv (G.app q z (.inl hA)) (F.app q z hA) :=
  match fillH (hornSG Kw F σ d0 hd0 hd0k hornOut) with
  | ⟨τ, hτ⟩ => ⟨extMapG Kw F σ d0 hd0 hd0k inj hornIn hornOut τ hτ,
      fun q z hA => (extA_specG Kw F σ d0 hd0 hd0k inj hornIn hornOut τ hτ q z (.inl hA)).1 hA⟩

end gattach

section gstep

variable (Kw : ClW.{w}) {B X : SSet.{w}} (Z0 : Sub B) (F0 : PMap Z0 X)

include Kw in
theorem ext_stepG {S S' : Sub B} (hE : Ext Z0 F0 S) (hA0 : ∀ q z, Z0.P q z → S.P q z)
    {e k : Nat} (σ : (B.obj (e + 2 : Nat)).car) (d0 : Nat) (hd0 : d0 ≤ e + 2) (hd0k : d0 ≠ k)
    (fillH : ∀ h : Horn X e k, ∃ τ, Fills h τ)
    (inj : ∀ (q : Nat) (g g' : DHom q (e + 2)), (B.obj (q : Nat)).eqv (mp B g σ) (mp B g' σ) →
      ∀ r, r ≤ q → g.f r = g'.f r)
    (hornIn : ∀ (q : Nat) (g : DHom q (e + 2)), S.P q (mp B g σ) →
      ∃ i, i ≤ e + 2 ∧ i ≠ k ∧ ∀ r, r ≤ q → g.f r ≠ i)
    (hornOut : ∀ i, i ≤ e + 2 → i ≠ k → S.P (e + 1) (dd B i σ))
    (hincl : ∀ q z, S'.P q z → (genSub S σ).P q z) : Ext Z0 F0 S' :=
  match hE with
  | ⟨G, hG⟩ => match attachG Kw G σ d0 hd0 hd0k fillH inj hornIn hornOut with
    | ⟨G1, h1⟩ => ⟨pres G1 hincl, fun q z h0 _ =>
        (X.obj _).trans (G1.app_eqv q ((B.obj _).refl z) _ (.inl (hA0 q z h0)))
          ((X.obj _).trans (h1 q z (hA0 q z h0)) (hG q z h0 (hA0 q z h0)))⟩

end gstep

end IC

end Found

#print axioms Found.IC.hornSG
#print axioms Found.IC.extMapG
#print axioms Found.IC.attachG
#print axioms Found.IC.ext_stepG
#print axioms Found.IC.faceVal_specG
#print axioms Found.IC.consistG
#print axioms Found.IC.extP_exG
#print axioms Found.IC.extA_specG
