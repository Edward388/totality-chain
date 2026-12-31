/-
  T153 ((infinity,1)-categories), part 22. found/IC22 — the attaching engine
  (inside the classical point at universe w).  Subcomplexes are predicates
  on simplices closed under equivalence and under all simplicial operators;
  a partial map A -> X is a natural family on the simplices of A.  If σ is
  a d-simplex of B that is "injective" (g^*σ = g'^*σ forces g = g') and
  whose intersection with A is the inner horn Λ^d_k (a pullback g^*σ lies in
  A exactly when g misses some vertex i ≠ k), then every partial map on A
  into a quasi-category X extends to A ∪ <σ>.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC21

namespace Found

namespace IC

open Simp

universe w

/-- subcomplexes as predicates -/
structure Sub (B : SSet.{w}) where
  P : (q : Nat) → (B.obj (q : Nat)).car → Prop
  P_eqv : ∀ q {z z' : (B.obj (q : Nat)).car}, (B.obj (q : Nat)).eqv z z' → P q z → P q z'
  P_map : ∀ {q' q : Nat} (g : DHom q' q) (z : (B.obj (q : Nat)).car), P q z → P q' (mp B g z)

/-- partial maps defined on a subcomplex -/
structure PMap {B : SSet.{w}} (A : Sub B) (X : SSet.{w}) where
  app : (q : Nat) → (z : (B.obj (q : Nat)).car) → A.P q z → (X.obj (q : Nat)).car
  app_eqv : ∀ q {z z' : (B.obj (q : Nat)).car}, (B.obj (q : Nat)).eqv z z' → ∀ (hz : A.P q z) (hz' : A.P q z'),
    (X.obj (q : Nat)).eqv (app q z hz) (app q z' hz')
  nat : ∀ {q' q : Nat} (g : DHom q' q) (z : (B.obj (q : Nat)).car) (hz : A.P q z),
    (X.obj (q' : Nat)).eqv (app q' (mp B g z) (A.P_map g z hz)) (mp X g (app q z hz))

variable {B X : SSet.{w}}

/-- the subcomplex A ∪ <σ> -/
def genSub (A : Sub B) {d : Nat} (σ : (B.obj (d : Nat)).car) : Sub B where
  P q z := A.P q z ∨ ∃ g : DHom q d, (B.obj (q : Nat)).eqv z (mp B g σ)
  P_eqv q {_ _} e h := h.elim (fun h => .inl (A.P_eqv q e h))
    (fun ⟨g, h⟩ => .inr ⟨g, (B.obj _).trans ((B.obj _).symm e) h⟩)
  P_map g z h := h.elim (fun h => .inl (A.P_map g z h))
    (fun ⟨g', h⟩ => .inr ⟨dComp g g', (B.obj _).trans (mp_eqv B g h) (mp_comp B g g' σ)⟩)

variable (Kw : ClW.{w}) {A : Sub B} (F : PMap A X) {e k : Nat} (σ : (B.obj (e + 2 : Nat)).car)
  (hk0 : 0 < k) (hk : k < e + 2) (hQ : Quasi X)
  (inj : ∀ (q : Nat) (g g' : DHom q (e + 2)), (B.obj (q : Nat)).eqv (mp B g σ) (mp B g' σ) →
    ∀ r, r ≤ q → g.f r = g'.f r)
  (hornIn : ∀ (q : Nat) (g : DHom q (e + 2)), A.P q (mp B g σ) → ∃ i, i ≤ e + 2 ∧ i ≠ k ∧ ∀ r, r ≤ q → g.f r ≠ i)
  (hornOut : ∀ i, i ≤ e + 2 → i ≠ k → A.P (e + 1) (dd B i σ))

/-- the faces of σ, read through F -/
def faceVal (i : Nat) : (X.obj (e + 1 : Nat)).car :=
  Kw.ch (fun x => ∀ h : A.P (e + 1) (dd B i σ), (X.obj (e + 1 : Nat)).eqv x (F.app _ _ h))
    (match Kw.lem (A.P (e + 1) (dd B i σ)) with
      | .inl h => ⟨F.app _ _ h, fun h' => F.app_eqv _ ((B.obj _).refl _) h h'⟩
      | .inr h => ⟨F.app _ _ (hornOut 0 (Nat.zero_le _) (fun h0 : 0 = k => Nat.lt_irrefl 0 (h0.symm ▸ hk0 : 0 < 0))),
          fun h' => absurd h' h⟩)

include hk0 hornOut in
theorem faceVal_spec (i : Nat) (h : A.P (e + 1) (dd B i σ)) :
    (X.obj (e + 1 : Nat)).eqv (faceVal Kw F σ hk0 hornOut i) (F.app _ _ h) :=
  Kw.ch_spec (fun x => ∀ h : A.P (e + 1) (dd B i σ), (X.obj (e + 1 : Nat)).eqv x (F.app _ _ h)) _ h

/-- the horn of X given by the faces of σ -/
def hornS : Horn X e k where
  x := faceVal Kw F σ hk0 hornOut
  compat i j hij hj hi hj1 :=
    have hi' := hornOut i (Nat.le_trans hij (Nat.le_succ_of_le hj)) hi
    have hj' := hornOut (j + 1) (Nat.succ_le_succ hj) hj1
    (X.obj _).trans (mp_eqv X _ (faceVal_spec Kw F σ hk0 hornOut (j + 1) hj'))
      ((X.obj _).trans ((X.obj _).symm (F.nat (face e i) _ hj'))
        ((X.obj _).trans (F.app_eqv _ (dd_dd B hij σ) _ (A.P_map (face e j) _ hi'))
          ((X.obj _).trans (F.nat (face e j) _ hi')
            (mp_eqv X _ ((X.obj _).symm (faceVal_spec Kw F σ hk0 hornOut i hi'))))))

variable (τ : (X.obj (e + 2 : Nat)).car) (hτ : Fills (hornS Kw F σ hk0 hornOut) τ)

include hornIn hτ in
/-- on A ∩ <σ>, F agrees with the pullbacks of the filler τ -/
theorem consist (q : Nat) (g : DHom q (e + 2)) (hA : A.P q (mp B g σ)) :
    (X.obj (q : Nat)).eqv (F.app q (mp B g σ) hA) (mp X g τ) :=
  match hornIn q g hA with
  | ⟨i, hi, hik, hmiss⟩ =>
    have hf : ∀ r, r ≤ q → g.f r =
        (dComp (dComp g (degen (e + 1) (Nat.pred i) (Nat.pred_le_pred hi))) (face (e + 1) i)).f r :=
      fun r hr => (sk_dg (hmiss r hr)).symm
    have hi' := hornOut i hi hik
    (X.obj _).trans (F.app_eqv q (pull B hf σ) hA (A.P_map _ _ hi'))
      ((X.obj _).trans (F.nat _ _ hi')
        ((X.obj _).trans (mp_eqv X _ ((X.obj _).symm (faceVal_spec Kw F σ hk0 hornOut i hi')))
          ((X.obj _).trans (mp_eqv X _ ((X.obj _).symm (hτ i hi hik)))
            ((X.obj _).symm (pull X hf τ)))))

/-- the defining property of the extended value -/
def extP (q : Nat) (z : (B.obj (q : Nat)).car) (x : (X.obj (q : Nat)).car) : Prop :=
  (∀ hA : A.P q z, (X.obj (q : Nat)).eqv x (F.app q z hA)) ∧
  (∀ g : DHom q (e + 2), (B.obj (q : Nat)).eqv z (mp B g σ) → (X.obj (q : Nat)).eqv x (mp X g τ))

include hornIn hτ inj in
theorem extP_ex (q : Nat) (z : (B.obj (q : Nat)).car) (h : (genSub A σ).P q z) :
    ∃ x, extP F σ τ q z x :=
  match Kw.lem (A.P q z) with
  | .inl hA => ⟨F.app q z hA, fun hA' => F.app_eqv q ((B.obj _).refl z) hA hA',
      fun g hg => (X.obj _).trans (F.app_eqv q hg hA (A.P_eqv q hg hA))
        (consist Kw F σ hk0 hornIn hornOut τ hτ q g (A.P_eqv q hg hA))⟩
  | .inr nA => match h with
    | .inl hA => absurd hA nA
    | .inr ⟨g, hg⟩ => ⟨mp X g τ, fun hA => absurd hA nA,
        fun g' hg' => mp_resp X (inj q g g' ((B.obj _).trans ((B.obj _).symm hg) hg')) τ⟩

/-- the extended value at a simplex of A ∪ <σ> -/
def extA (q : Nat) (z : (B.obj (q : Nat)).car) (h : (genSub A σ).P q z) : (X.obj (q : Nat)).car :=
  Kw.ch (extP F σ τ q z) (extP_ex Kw F σ hk0 inj hornIn hornOut τ hτ q z h)

theorem extA_spec (q : Nat) (z : (B.obj (q : Nat)).car) (h : (genSub A σ).P q z) :
    extP F σ τ q z (extA Kw F σ hk0 inj hornIn hornOut τ hτ q z h) :=
  Kw.ch_spec _ _

/-- the extension of F to A ∪ <σ> -/
def extMap : PMap (genSub A σ) X where
  app := extA Kw F σ hk0 inj hornIn hornOut τ hτ
  app_eqv q {z z'} e hz hz' := match Kw.lem (A.P q z) with
    | .inl hA => (X.obj _).trans ((extA_spec Kw F σ hk0 inj hornIn hornOut τ hτ q z hz).1 hA)
        ((X.obj _).trans (F.app_eqv q e hA (A.P_eqv q e hA))
          ((X.obj _).symm ((extA_spec Kw F σ hk0 inj hornIn hornOut τ hτ q z' hz').1 (A.P_eqv q e hA))))
    | .inr nA => match hz with
      | .inl hA => absurd hA nA
      | .inr ⟨g, hg⟩ => (X.obj _).trans ((extA_spec Kw F σ hk0 inj hornIn hornOut τ hτ q z hz).2 g hg)
          ((X.obj _).symm ((extA_spec Kw F σ hk0 inj hornIn hornOut τ hτ q z' hz').2 g
            ((B.obj _).trans ((B.obj _).symm e) hg)))
  nat {q' q} f z hz := match Kw.lem (A.P q z) with
    | .inl hA => (X.obj _).trans
        ((extA_spec Kw F σ hk0 inj hornIn hornOut τ hτ q' _ _).1 (A.P_map f z hA))
        ((X.obj _).trans (F.nat f z hA)
          (mp_eqv X f ((X.obj _).symm ((extA_spec Kw F σ hk0 inj hornIn hornOut τ hτ q z hz).1 hA))))
    | .inr nA => match hz with
      | .inl hA => absurd hA nA
      | .inr ⟨g, hg⟩ => (X.obj _).trans
          ((extA_spec Kw F σ hk0 inj hornIn hornOut τ hτ q' _ _).2 (dComp f g)
            ((B.obj _).trans (mp_eqv B f hg) (mp_comp B f g σ)))
          ((X.obj _).trans ((X.obj _).symm (mp_comp X f g τ))
            (mp_eqv X f ((X.obj _).symm ((extA_spec Kw F σ hk0 inj hornIn hornOut τ hτ q z hz).2 g hg))))

include Kw hk0 hk hQ inj hornIn hornOut in
/-- the attaching step: a partial map on A into a quasi-category extends over an inner horn
    A ∩ <σ> = Λ^(e+2)_k to A ∪ <σ> -/
theorem attach : ∃ G : PMap (genSub A σ) X,
    ∀ q (z : (B.obj (q : Nat)).car) (hA : A.P q z), (X.obj (q : Nat)).eqv (G.app q z (.inl hA)) (F.app q z hA) :=
  match hQ e k hk0 hk (hornS Kw F σ hk0 hornOut) with
  | ⟨τ, hτ⟩ => ⟨extMap Kw F σ hk0 inj hornIn hornOut τ hτ,
      fun q z hA => (extA_spec Kw F σ hk0 inj hornIn hornOut τ hτ q z (.inl hA)).1 hA⟩

end IC

end Found

#print axioms Found.IC.genSub
#print axioms Found.IC.hornS
#print axioms Found.IC.consist
#print axioms Found.IC.extP_ex
#print axioms Found.IC.extMap
#print axioms Found.IC.attach
#print axioms Found.IC.faceVal_spec
#print axioms Found.IC.extA_spec
