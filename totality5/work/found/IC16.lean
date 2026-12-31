/-
  T153 ((infinity,1)-categories), part 16. found/IC16 — filling inner horns
  of a slice X_/p, I.  Given an inner horn H : Lambda^(n+2)_k -> X_/p and a
  filler σ of its Delta-part in X, the admissible values over K form a
  simplicial set EW -> K: an m-simplex is τ in K_m with w in X_(n+3+m)
  whose front faces are the ψ τ of the horn faces, whose back is p τ and
  whose front is σ.  Faces and degeneracies act through id * g.  The vertex
  lifting property of EW -> K is an inner horn of X (dimension n+3).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC15

namespace Found

namespace IC

open Simp

universe w

/-- pick the first c values from F, the rest from G (shifted) -/
def pick {A : Type w} (F G : Nat → A) : Nat → Nat → A
  | 0, i => G i
  | _ + 1, 0 => F 0
  | c + 1, i + 1 => pick (fun t => F (t + 1)) G c i

theorem pick_front {A : Type w} (G : Nat → A) : (c : Nat) → (F : Nat → A) → (i : Nat) → i < c → pick F G c i = F i
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, _, 0, _ => rfl
  | c + 1, F, i + 1, h => pick_front G c (fun t => F (t + 1)) i (Nat.lt_of_succ_lt_succ h)

theorem pick_back {A : Type w} (G : Nat → A) : (c : Nat) → (F : Nat → A) → (j : Nat) → pick F G c (j + c) = G j
  | 0, _, _ => rfl
  | c + 1, F, j => pick_back G c (fun t => F (t + 1)) j

/-- two composites with the same index function act the same -/
theorem mp_ceq' (X : SSet.{w}) {a b b' c : Nat} (u : DHom a b) (v : DHom b c) (u' : DHom a b') (v' : DHom b' c)
    (h : ∀ i, i ≤ a → v.f (u.f i) = v'.f (u'.f i)) (x : (X.obj (c : Nat)).car) :
    (X.obj (a : Nat)).eqv (mp X u (mp X v x)) (mp X u' (mp X v' x)) :=
  (X.obj _).trans (mp_comp X u v x) ((X.obj _).trans (mp_resp X (g := dComp u' v') h x)
    ((X.obj _).symm (mp_comp X u' v' x)))

variable {K X : SSet.{w}} {p : PNat K X} {n k : Nat} (H : Horn (Slice p) n k) (σ : (X.obj (n + 2 : Nat)).car)

/-- admissible values over an m-simplex of K -/
structure EW (m : Nat) : Type w where
  τ : (K.obj (m : Nat)).car
  w : (X.obj (n + 2 + 1 + m : Nat)).car
  front : ∀ i, i ≤ n + 2 → i ≠ k →
    (X.obj (n + 1 + 1 + m : Nat)).eqv (mp X (J (face (n + 1) i) (dId m)) w) ((H.x i).ψ m τ)
  back : (X.obj (m : Nat)).eqv (mp X (inK (n + 2) m) w) (p.app (m : Nat) τ)
  base : (X.obj (n + 2 : Nat)).eqv (mp X (inD (n + 2) m) w) σ

variable {H σ}

def EW.act {m' m : Nat} (g : DHom m' m) (e : EW H σ m) : EW H σ m' where
  τ := mp K g e.τ
  w := mp X (J (dId (n + 2)) g) e.w
  front i hi hik :=
    (X.obj _).trans (mp_ceq' X _ _ (J (dId (n + 1)) g) (J (face (n + 1) i) (dId m)) (fun q hq =>
        (J_comp (face (n + 1) i) (dId (n + 2)) (dId m') g q hq).trans
          ((J_resp (x' := dComp (dId (n + 1)) (face (n + 1) i)) (y' := dComp g (dId m)) (fun _ _ => rfl)
            (fun _ _ => rfl) q hq).trans (J_comp (dId (n + 1)) (face (n + 1) i) g (dId m) q hq).symm)) e.w)
      ((X.obj _).trans (mp_eqv X _ (e.front i hi hik)) ((X.obj _).symm ((H.x i).ψ_nat g e.τ)))
  back :=
    (X.obj _).trans (mp_ceq' X _ _ g (inK (n + 2) m) (fun j _ => by
        show jmap (dId (n + 2)) g (j + (n + 2 + 1)) = g.f j + (n + 2 + 1)
        rw [jmap_back]; exact Nat.add_comm _ _) e.w)
      ((X.obj _).trans (mp_eqv X g e.back) ((X.obj _).symm (p.nat g e.τ)))
  base :=
    (X.obj _).trans (mp_ceq' X (inD (n + 2) m') (J (dId (n + 2)) g) (dId (n + 2)) (inD (n + 2) m)
        (fun i hi => jmap_front _ _ (Nat.lt_succ_of_le hi)) e.w)
      ((X.obj _).trans (mp_idl X (dId (n + 2)) (fun _ _ => rfl) _) e.base)

variable (H σ)

/-- the simplicial set of admissible values -/
def EWS : SSet.{w} where
  obj := fun (m : Nat) => ⟨EW H σ m, fun e e' => (K.obj m).eqv e.τ e'.τ ∧ (X.obj (n + 2 + 1 + m : Nat)).eqv e.w e'.w,
    fun _ => ⟨(K.obj m).refl _, (X.obj _).refl _⟩, fun h => ⟨(K.obj m).symm h.1, (X.obj _).symm h.2⟩,
    fun h h' => ⟨(K.obj m).trans h.1 h'.1, (X.obj _).trans h.2 h'.2⟩⟩
  map g e := EW.act g e
  map_eqv {_ _} g {_ _} h := ⟨K.map_eqv g h.1, mp_eqv X _ h.2⟩
  map_resp {_ _ _ _} e h := ⟨K.map_resp e.τ h, mp_resp X (J_resp (fun _ _ => rfl) h) e.w⟩
  map_id m e := ⟨K.map_id m e.τ, mp_idl X _ (J_id (n + 2) m) e.w⟩
  map_comp f g e := ⟨K.map_comp f g e.τ,
    (X.obj _).trans (mp_resp X (f := J (dId (n + 2)) (dComp f g)) (g := dComp (J (dId (n + 2)) f) (J (dId (n + 2)) g))
      (fun i hi => (J_comp (dId (n + 2)) (dId (n + 2)) f g i hi).symm) e.w) ((X.obj _).symm (mp_comp X _ _ e.w))⟩

/-- the projection to K -/
def piW : PNat (EWS H σ) K where
  app _ e := e.τ
  app_eqv _ {_ _} h := h.1
  nat _ _ := (K.obj _).refl _

variable {H σ} (hσ : ∀ i, i ≤ n + 2 → i ≠ k → (X.obj (n + 1 : Nat)).eqv (dd X i σ) ((H.x i).σ))
  (hk0 : 0 < k) (hk : k < n + 2) (hQ : Quasi X)

theorem pickL {A : Type w} (F : Nat → A) (a : A) (c : Nat) : pick F (fun _ => a) c c = a := by
  have h := pick_back (fun _ => a) c F 0
  rw [Nat.zero_add] at h
  exact h

include hσ in
/-- the horn over a vertex of K -/
def hornV (τ : (K.obj (0 : Nat)).car) : Horn X (n + 1) k where
  x := pick (fun i => (H.x i).ψ 0 τ) (fun _ => σ) (n + 3)
  compat i j hij hj hi hj1 := match Nat.lt_or_ge (j + 1) (n + 3) with
    | .inl h => by
      rw [pick_front _ _ _ _ h, pick_front _ _ _ _ (Nat.lt_of_le_of_lt hij (Nat.lt_of_succ_lt h))]
      exact (X.obj _).trans (mp_resp X (g := J (face n i) (dId 0)) (fun q _ => (J_face_front 0 (Nat.le_trans hij
          (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h))) q).symm) _)
        ((X.obj _).trans ((H.compat i j hij (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h)) hi hj1).2 0 τ)
          (mp_resp X (g := face (n + 1) j) (fun q _ => J_face_front 0 (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h)) q) _))
    | .inr h => by
      have hj' : j = n + 2 := Nat.le_antisymm hj (Nat.le_of_succ_le_succ h)
      cases hj'
      have e1 : pick (fun i => (H.x i).ψ 0 τ) (fun _ => σ) (n + 3) (n + 2 + 1) = σ := pickL _ σ (n + 3)
      rw [e1, pick_front _ _ _ _ (Nat.lt_succ_of_le hij)]
      exact (X.obj _).trans (hσ i hij hi) ((X.obj _).symm ((X.obj _).trans
        (mp_resp X (g := inD (n + 1) 0) (fun q hq => sk_lt (Nat.lt_succ_of_le hq)) _) ((H.x i).ψ_D 0 τ)))

include hσ hk0 hk hQ in
/-- vertex lifts -/
theorem liftV (τ : (K.obj (0 : Nat)).car) :
    ∃ e : (EWS H σ).obj (0 : Nat) |>.car, (K.obj (0 : Nat)).eqv ((piW H σ).app (0 : Nat) e) τ :=
  match hQ (n + 1) k hk0 (Nat.lt_trans hk (Nat.lt_succ_self _)) (hornV hσ τ) with
  | ⟨t, ht⟩ =>
    have hne : ∀ i, i ≤ n + 2 → i ≠ k → (X.obj (n + 2 : Nat)).eqv (dd X i t) ((H.x i).ψ 0 τ) := fun i hi hik =>
      (pick_front (fun _ => σ) (n + 3) (fun i => (H.x i).ψ 0 τ) i (Nat.lt_succ_of_le hi)) ▸ ht i (Nat.le_succ_of_le hi) hik
    ⟨⟨τ, t,
      fun i hi hik => (X.obj _).trans (mp_resp X (g := face (n + 2) i) (fun q _ => J_face_front 0 hi q) t) (hne i hi hik),
      (X.obj _).trans (mp_ceq' X (inK (n + 1) 0) (face (n + 2) 0) (dId 0) (inK (n + 2) 0) (fun q hq => by
          show sk 0 (q + (n + 1 + 1)) = q + (n + 2 + 1)
          rw [sk_ge (Nat.zero_le _)]; rfl) t |> fun h => (X.obj _).trans ((X.obj _).symm (mp_idl X (dId 0) (fun _ _ => rfl) _))
            ((X.obj _).symm h))
        ((X.obj _).trans (mp_eqv X _ (hne 0 (Nat.zero_le _) (fun h : 0 = k => Nat.lt_irrefl 0 (h.symm ▸ hk0 : 0 < 0)))) ((H.x 0).ψ_K 0 τ)),
      (X.obj _).trans (mp_resp X (g := face (n + 2) (n + 3)) (fun q hq => (sk_lt (Nat.lt_succ_of_le hq)).symm) t)
        ((pickL (fun i => (H.x i).ψ 0 τ) σ (n + 3)) ▸
          ht (n + 3) (Nat.le_refl _) (fun h : n + 3 = k => Nat.not_lt_of_ge (Nat.le_succ (n + 2)) (h.symm ▸ hk : n + 3 < n + 2)))⟩,
     (K.obj _).refl _⟩

end IC

end Found

#print axioms Found.IC.EWS
#print axioms Found.IC.piW
#print axioms Found.IC.liftV
#print axioms Found.IC.pick_front
#print axioms Found.IC.pick_back
#print axioms Found.IC.mp_ceq'
#print axioms Found.IC.pickL
