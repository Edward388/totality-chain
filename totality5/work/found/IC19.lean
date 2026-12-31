/-
  T153 ((infinity,1)-categories), part 19. found/IC19 — filling inner horns
  of a coslice X_p/, I (mirror of IC16).  Given an inner horn
  H : Lambda^(n+2)_k -> X_p/ and a filler σ of its Delta-part, admissible
  values over an m-simplex τ of K are w in X_(m+1+(n+2)) whose back faces
  are the ψ τ of the horn faces, whose front is p τ and whose back is σ;
  they form a simplicial set over K, and vertex lifts are inner horns of X.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC18

namespace Found

namespace IC

open Simp

universe w

variable {K X : SSet.{w}} {p : PNat K X} {n k : Nat} (H : Horn (Coslice p) n k) (σ : (X.obj (n + 2 : Nat)).car)

/-- admissible values under an m-simplex of K -/
structure EWc (m : Nat) : Type w where
  τ : (K.obj (m : Nat)).car
  w : (X.obj (m + 1 + (n + 2) : Nat)).car
  front : ∀ i, i ≤ n + 2 → i ≠ k →
    (X.obj (m + 1 + (n + 1) : Nat)).eqv (mp X (J (dId m) (face (n + 1) i)) w) ((H.x i).ψ m τ)
  back : (X.obj (m : Nat)).eqv (mp X (inD m (n + 2)) w) (p.app (m : Nat) τ)
  base : (X.obj (n + 2 : Nat)).eqv (mp X (inK m (n + 2)) w) σ

variable {H σ}

def EWc.act {m' m : Nat} (g : DHom m' m) (e : EWc H σ m) : EWc H σ m' where
  τ := mp K g e.τ
  w := mp X (J g (dId (n + 2))) e.w
  front i hi hik :=
    (X.obj _).trans (mp_ceq' X _ _ (J g (dId (n + 1))) (J (dId m) (face (n + 1) i)) (fun q hq =>
        (J_comp (dId m') g (face (n + 1) i) (dId (n + 2)) q hq).trans
          ((J_resp (x' := dComp g (dId m)) (y' := dComp (dId (n + 1)) (face (n + 1) i)) (fun _ _ => rfl)
            (fun _ _ => rfl) q hq).trans (J_comp g (dId m) (dId (n + 1)) (face (n + 1) i) q hq).symm)) e.w)
      ((X.obj _).trans (mp_eqv X _ (e.front i hi hik)) ((X.obj _).symm ((H.x i).ψ_nat g e.τ)))
  back :=
    (X.obj _).trans (mp_ceq' X (inD m' (n + 2)) (J g (dId (n + 2))) g (inD m (n + 2))
        (fun _ hr => jmap_front g _ (Nat.lt_succ_of_le hr)) e.w)
      ((X.obj _).trans (mp_eqv X g e.back) ((X.obj _).symm (p.nat g e.τ)))
  base :=
    (X.obj _).trans (mp_ceq' X (inK m' (n + 2)) (J g (dId (n + 2))) (dId (n + 2)) (inK m (n + 2))
        (fun r _ => (jmap_back g (dId (n + 2)) r).trans (Nat.add_comm _ _)) e.w)
      ((X.obj _).trans (mp_idl X (dId (n + 2)) (fun _ _ => rfl) _) e.base)

variable (H σ)

def EWcS : SSet.{w} where
  obj := fun (m : Nat) => ⟨EWc H σ m, fun e e' => (K.obj m).eqv e.τ e'.τ ∧ (X.obj (m + 1 + (n + 2) : Nat)).eqv e.w e'.w,
    fun _ => ⟨(K.obj m).refl _, (X.obj _).refl _⟩, fun h => ⟨(K.obj m).symm h.1, (X.obj _).symm h.2⟩,
    fun h h' => ⟨(K.obj m).trans h.1 h'.1, (X.obj _).trans h.2 h'.2⟩⟩
  map g e := EWc.act g e
  map_eqv {_ _} g {_ _} h := ⟨K.map_eqv g h.1, mp_eqv X _ h.2⟩
  map_resp {_ _ _ _} e h := ⟨K.map_resp e.τ h, mp_resp X (J_resp h (fun _ _ => rfl)) e.w⟩
  map_id m e := ⟨K.map_id m e.τ, mp_idl X _ (J_id m (n + 2)) e.w⟩
  map_comp f g e := ⟨K.map_comp f g e.τ,
    (X.obj _).trans (mp_resp X (f := J (dComp f g) (dId (n + 2))) (g := dComp (J f (dId (n + 2))) (J g (dId (n + 2))))
      (fun i hi => (J_comp f g (dId (n + 2)) (dId (n + 2)) i hi).symm) e.w) ((X.obj _).symm (mp_comp X _ _ e.w))⟩

def piWc : PNat (EWcS H σ) K where
  app _ e := e.τ
  app_eqv _ {_ _} h := h.1
  nat _ _ := (K.obj _).refl _

variable {H σ} (hσ : ∀ i, i ≤ n + 2 → i ≠ k → (X.obj (n + 1 : Nat)).eqv (dd X i σ) ((H.x i).σ))
  (hk0 : 0 < k) (hk : k < n + 2) (hQ : Quasi X)

/-- identity maps between equal dimensions -/
def cv (a b : Nat) (h : a = b) : DHom a b := castD a b (Nat.le_of_eq h)

theorem one_add (n : Nat) : 0 + 1 + n = n + 1 := by rw [Nat.zero_add, Nat.add_comm]

include hσ in
/-- the horn under a vertex of K -/
def hornVc (τ : (K.obj (0 : Nat)).car) : Horn X (n + 1) (k + 1) where
  x := pick (fun _ => σ) (fun i => mp X (cv (n + 2) (0 + 1 + (n + 1)) (one_add (n + 1)).symm) ((H.x i).ψ 0 τ)) 1
  compat i j hij hj hi hj1 := match i, j, hij, hj, hi, hj1 with
    | 0, j, _, hj, _, hj1 => by
      have hjk : j ≠ k := fun h => hj1 (congrArg (· + 1) h)
      show (X.obj _).eqv (dd X 0 (pick _ _ 1 (j + 1))) (dd X j (pick _ _ 1 0))
      rw [pick_back _ 1 _ j, pick_front _ 1 _ 0 (Nat.succ_pos 0)]
      exact (X.obj _).trans (mp_comp X _ _ _) ((X.obj _).trans
        (mp_resp X (g := inK 0 (n + 1)) (fun r _ => sk_ge (Nat.zero_le r)) _)
        ((X.obj _).trans ((H.x j).ψ_D 0 τ) ((X.obj _).symm (hσ j hj hjk))))
    | i' + 1, j, hij, hj, hi, hj1 =>
      match j, hij, hj, hj1 with
      | 0, h, _, _ => absurd h (Nat.not_succ_le_zero _)
      | j' + 1, hij, hj, hj1 => by
        have hik : i' ≠ k := fun h => hi (congrArg (· + 1) h)
        have hjk : j' + 1 ≠ k := fun h => hj1 (congrArg (· + 1) h)
        show (X.obj _).eqv (dd X (i' + 1) (pick _ _ 1 (j' + 1 + 1))) (dd X (j' + 1) (pick _ _ 1 (i' + 1)))
        rw [pick_back _ 1 _ (j' + 1), pick_back _ 1 _ i']
        exact (X.obj _).trans (mp_comp X _ _ _) ((X.obj _).trans
          (mp_resp X (g := dComp (cv (n + 1) (0 + 1 + n) (one_add n).symm) (J (dId 0) (face n i')))
            (fun r _ => (J_face_back 0 r).symm) _)
          ((X.obj _).trans ((X.obj _).symm (mp_comp X _ _ _))
          ((X.obj _).trans (mp_eqv X _ ((H.compat i' j' (Nat.le_of_succ_le_succ hij)
              (Nat.le_of_succ_le_succ hj) hik hjk).2 0 τ))
          ((X.obj _).trans (mp_comp X _ _ _)
          ((X.obj _).trans (mp_resp X (g := dComp (face (n + 1) (j' + 1)) (cv (n + 2) (0 + 1 + (n + 1)) (one_add (n + 1)).symm))
            (fun r _ => J_face_back 0 r) _)
          ((X.obj _).symm (mp_comp X _ _ _)))))))

include hσ hk0 hk hQ in
/-- vertex lifts under K -/
theorem liftVc (τ : (K.obj (0 : Nat)).car) :
    ∃ e : ((EWcS H σ).obj (0 : Nat)).car, (K.obj (0 : Nat)).eqv ((piWc H σ).app (0 : Nat) e) τ :=
  match hQ (n + 1) (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk) (hornVc hσ τ) with
  | ⟨t, ht⟩ =>
    have hx0 : (X.obj (n + 2 : Nat)).eqv (dd X 0 t) σ :=
      (pick_front (fun i => mp X (cv (n + 2) (0 + 1 + (n + 1)) (one_add (n + 1)).symm) ((H.x i).ψ 0 τ)) 1
        (fun _ => σ) 0 (Nat.succ_pos 0)) ▸ ht 0 (Nat.zero_le _) (fun h => Nat.noConfusion h)
    have hxi : ∀ i, i ≤ n + 2 → i ≠ k → (X.obj (n + 2 : Nat)).eqv (dd X (i + 1) t)
        (mp X (cv (n + 2) (0 + 1 + (n + 1)) (one_add (n + 1)).symm) ((H.x i).ψ 0 τ)) := fun i hi hik =>
      (pick_back (fun i => mp X (cv (n + 2) (0 + 1 + (n + 1)) (one_add (n + 1)).symm) ((H.x i).ψ 0 τ)) 1
        (fun _ => σ) i) ▸ ht (i + 1) (Nat.succ_le_succ hi) (fun h => hik (Nat.noConfusion h id))
    ⟨⟨τ, mp X (cv (0 + 1 + (n + 2)) (n + 3) (one_add (n + 2))) t,
      fun i hi hik => (X.obj _).trans
        (mp_ceq' X _ _ (cv (0 + 1 + (n + 1)) (n + 2) (one_add (n + 1))) (face (n + 2) (i + 1))
          (fun r _ => J_face_back 0 r) t)
        ((X.obj _).trans (mp_eqv X _ (hxi i hi hik))
          ((X.obj _).trans (mp_comp X _ _ _) (mp_idl X _ (fun _ _ => rfl) _))),
      (X.obj _).trans
        (mp_ceq' X _ _ (dComp (inD 0 (n + 1)) (cv (0 + 1 + (n + 1)) (n + 2) (one_add (n + 1)))) (face (n + 2) 1)
          (fun _ hr => (sk_lt (Nat.lt_succ_of_le hr)).symm) t)
        ((X.obj _).trans (mp_eqv X _ (hxi 0 (Nat.zero_le _) (fun h : 0 = k => Nat.lt_irrefl 0 (h.symm ▸ hk0 : 0 < 0))))
          ((X.obj _).trans (mp_comp X _ _ _)
            ((X.obj _).trans (mp_resp X (g := inD 0 (n + 1)) (fun _ _ => rfl) _) ((H.x 0).ψ_K 0 τ)))),
      (X.obj _).trans
        (mp_ceq' X _ _ (dId (n + 2)) (face (n + 2) 0) (fun r _ => (sk_ge (Nat.zero_le r)).symm) t)
        ((X.obj _).trans (mp_idl X _ (fun _ _ => rfl) _) hx0)⟩,
     (K.obj _).refl _⟩

end IC

end Found

#print axioms Found.IC.EWcS
#print axioms Found.IC.hornVc
#print axioms Found.IC.liftVc
#print axioms Found.IC.one_add
