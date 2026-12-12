/-
  T153 ((infinity,1)-categories), part 21. found/IC21 — coslices of
  quasi-categories are quasi-categories (dual of IC18), inside the
  classical point: the filler of the horn of IC20 is an admissible value
  with the prescribed faces, so EWc -> K has the boundary lifting property,
  and its section with the Delta-part filler fills the given inner horn of
  X_p/.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC20

namespace Found

namespace IC

open Simp

universe w

variable {K X : SSet.{w}} {p : PNat K X} {n k : Nat} {H : Horn (Coslice p) n k} {σ : (X.obj (n + 2 : Nat)).car}
  (hk0 : 0 < k) (hk : k < n + 2) (hQ : Quasi X)

include hk0 hk hQ in
theorem liftGenC (m' : Nat) (τ : (K.obj (m' + 1 : Nat)).car) (b : Nat → EWc H σ m')
    (hb : ∀ j, j ≤ m' + 1 → (K.obj (m' : Nat)).eqv (b j).τ (dd K j τ))
    (BB : ∀ q q'', q ≤ q'' → q'' ≤ m' →
      (X.obj (m' + 1 + 1 + n : Nat)).eqv (dd X q (mp X (cvB m' n) (b (q'' + 1)).w))
        (dd X q'' (mp X (cvB m' n) (b q).w))) :
    ∃ e : EWc H σ (m' + 1), e.τ = τ ∧ ∀ j, j ≤ m' + 1 →
      ((EWcS H σ).obj (m' : Nat)).eqv ((EWcS H σ).map (a := (m' : Nat)) (b := (m' + 1 : Nat)) (face m' j) e) (b j) :=
  match hQ (m' + 1 + 1 + n) (k + (m' + 2)) (Nat.lt_of_lt_of_le hk0 (Nat.le_add_right _ _))
      (by rw [Nat.add_comm k (m' + 2)]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_of_eq rfl))
      (hornCH m' τ b hb BB) with
  | ⟨t, ht⟩ =>
    have hfr : ∀ i, i ≤ n + 2 → i ≠ k → (X.obj (m' + 1 + 1 + n + 1 : Nat)).eqv (dd X (i + (m' + 2)) t) ((H.x i).ψ (m' + 1) τ) :=
      fun i hi hik => (pick_back (fun i => (H.x i).ψ (m' + 1) τ) (m' + 2) (fun j => mp X (cvB m' n) (b j).w) i) ▸
        ht (i + (m' + 2)) (Nat.le_trans (Nat.add_le_add_right hi _) (Nat.le_of_eq (Nat.add_comm _ _)))
          (fun h => hik (add_cancel_r (m' + 2) h))
    have hbk : ∀ q, q ≤ m' + 1 → (X.obj (m' + 1 + 1 + n + 1 : Nat)).eqv (dd X q t) (mp X (cvB m' n) (b q).w) :=
      fun q hq => (pick_front (fun i => (H.x i).ψ (m' + 1) τ) (m' + 2) (fun j => mp X (cvB m' n) (b j).w) q
          (Nat.lt_succ_of_le hq)) ▸
        ht q (Nat.le_trans hq (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_add_right _ 2))))
          (fun h => Nat.not_le_of_gt (Nat.lt_succ_of_le hq) (Nat.le_trans (Nat.le_add_left _ k) (Nat.le_of_eq h.symm)))
    ⟨⟨τ, t,
      fun i hi hik => (X.obj _).trans (mp_resp X (g := face (m' + 1 + 1 + n + 1) (i + (m' + 2)))
          (fun r _ => J_face_back (m' + 1) r) t) (hfr i hi hik),
      (X.obj _).trans (mp_resp X (g := dComp (inD (m' + 1) (n + 1)) (face (m' + 1 + 1 + n + 1) (0 + (m' + 2))))
          (fun r hr => (sk_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hr) (Nat.le_of_eq (Nat.zero_add _).symm))).symm) t)
        ((X.obj _).trans ((X.obj _).symm (mp_comp X _ _ t))
          ((X.obj _).trans (mp_eqv X _ (hfr 0 (Nat.zero_le _) (fun h : 0 = k => Nat.lt_irrefl 0 (h.symm ▸ hk0 : 0 < 0))))
            ((H.x 0).ψ_K (m' + 1) τ))),
      (X.obj _).trans (mp_resp X (g := dComp (dComp (inK m' (n + 2)) (cvR m' n)) (face (m' + 1 + 1 + n + 1) 0))
          (fun r _ => by
            show r + (m' + 1 + 1) = sk 0 (r + (m' + 1))
            rw [sk_ge (Nat.zero_le _)]; rfl) t)
        ((X.obj _).trans ((X.obj _).symm (mp_comp X _ _ t))
          ((X.obj _).trans (mp_eqv X _ (hbk 0 (Nat.zero_le _)))
            ((X.obj _).trans (mp_comp X _ _ _)
              ((X.obj _).trans (mp_resp X (g := inK m' (n + 2)) (fun _ _ => rfl) _) (b 0).base))))⟩,
     rfl,
     fun j hj => ⟨(K.obj _).symm (hb j hj),
      (X.obj _).trans (mp_resp X (g := dComp (cvR m' n) (face (m' + 1 + 1 + n + 1) j))
          (fun r _ => J_face_front (n + 2) hj r) t)
        ((X.obj _).trans ((X.obj _).symm (mp_comp X _ _ t))
          ((X.obj _).trans (mp_eqv X _ (hbk j hj))
            ((X.obj _).trans (mp_comp X _ _ _) (mp_idl X _ (fun _ _ => rfl) _))))⟩⟩

def cvS (n : Nat) : DHom (0 + 1 + 1 + n) (n + 2) := cv _ _ (by rw [Nat.zero_add, Nat.add_comm])

include hk0 hk hQ in
theorem liftE1c (τ : (K.obj (1 : Nat)).car) (b0 b1 : ((EWcS H σ).obj (0 : Nat)).car)
    (h0 : (K.obj (0 : Nat)).eqv ((piWc H σ).app (0 : Nat) b0) (dd K 0 τ))
    (h1 : (K.obj (0 : Nat)).eqv ((piWc H σ).app (0 : Nat) b1) (dd K 1 τ)) :
    ∃ e : ((EWcS H σ).obj (1 : Nat)).car, (K.obj (1 : Nat)).eqv ((piWc H σ).app (1 : Nat) e) τ ∧
      ((EWcS H σ).obj (0 : Nat)).eqv (dd (EWcS H σ) 0 e) b0 ∧ ((EWcS H σ).obj (0 : Nat)).eqv (dd (EWcS H σ) 1 e) b1 :=
  have hbase : ∀ (c : EWc H σ 0), (X.obj (0 + 1 + 1 + n : Nat)).eqv (dd X 0 (mp X (cvB 0 n) c.w))
      (mp X (cvS n) σ) := fun c =>
    (X.obj _).trans (mp_ceq' X _ _ (cvS n) (inK 0 (n + 2))
        (fun r _ => by show sk 0 r = r + (0 + 1); rw [sk_ge (Nat.zero_le r)]) c.w)
      (mp_eqv X _ c.base)
  match liftGenC hk0 hk hQ 0 τ (fun j => match j with | 0 => b0 | _ + 1 => b1)
      (fun j hj => match j, hj with
        | 0, _ => h0
        | 1, _ => h1
        | _ + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _))
      (fun q q'' hq hq'' => match q, q'', hq, hq'' with
        | 0, 0, _, _ => (X.obj _).trans (hbase b1) ((X.obj _).symm (hbase b0))
        | _, _ + 1, _, h => absurd h (Nat.not_succ_le_zero _)
        | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)) with
  | ⟨e, he, hf⟩ => ⟨e, he ▸ (K.obj _).refl _, hf 0 (Nat.zero_le _), hf 1 (Nat.le_refl _)⟩

def castC (n n' : Nat) : DHom (n' + 1 + 1 + 1 + n) (n' + 1 + (n + 2)) :=
  cv _ _ ((succ_add' (n' + 1 + 1) n).trans (congrArg Nat.succ (succ_add' (n' + 1) n)))

include hk0 hk hQ in
theorem liftE2c (n' : Nat) (τ : (K.obj (n' + 2 : Nat)).car) (b : Bdry (EWcS H σ) n')
    (hb : ∀ j, j ≤ n' + 2 → (K.obj (n' + 1 : Nat)).eqv ((piWc H σ).app (n' + 1 : Nat) (b.x j)) (dd K j τ)) :
    ∃ e : ((EWcS H σ).obj (n' + 2 : Nat)).car, (K.obj (n' + 2 : Nat)).eqv ((piWc H σ).app (n' + 2 : Nat) e) τ ∧
      BFills b e :=
  match liftGenC hk0 hk hQ (n' + 1) τ b.x hb (fun q q'' hq hq'' =>
      (X.obj _).trans (mp_ceq' X _ _ (castC n n') (J (face n' q) (dId (n + 2)))
          (fun r _ => (J_face_front (n + 2) (Nat.le_trans hq hq'') r).symm) _)
        ((X.obj _).trans (mp_eqv X _ (b.compat q q'' hq hq'').2)
          (mp_ceq' X _ _ _ _ (fun r _ => J_face_front (n + 2) hq'' r) _))) with
  | ⟨e, he, hf⟩ => ⟨e, he ▸ (K.obj _).refl _, hf⟩

/-- coslices of quasi-categories are quasi-categories (in the classical point) -/
theorem coslice_quasi (Kw : ClW.{w}) (Kc : CP.Classical') {K X : SSet.{w}} (p : PNat K X) (hQ : Quasi X) :
    Quasi (Coslice p) := fun n k hk0 hk H =>
  match hQ n k hk0 hk ⟨fun i => (H.x i).σ, fun i j hij hj hi hj1 => (H.compat i j hij hj hi hj1).1⟩ with
  | ⟨σ, hσ⟩ =>
    have hp := secN_proj Kw Kc (piWc H σ) (liftVc hσ hk0 hk hQ) (liftE1c hk0 hk hQ)
      (fun n' τ b hb => liftE2c hk0 hk hQ n' τ b hb)
    let s := secN Kw Kc (piWc H σ) (liftVc hσ hk0 hk hQ) (liftE1c hk0 hk hQ)
      (fun n' τ b hb => liftE2c hk0 hk hQ n' τ b hb)
    ⟨⟨σ, fun m τ => (s.app m τ).w, fun m {_ _} h => (s.app_eqv m h).2, fun g τ => (s.nat g τ).2,
       fun m τ => (X.obj _).trans (s.app m τ).back (p.app_eqv _ (hp m τ)), fun m τ => (s.app m τ).base⟩,
     fun i hi hik => ⟨hσ i hi hik, fun m τ =>
       (X.obj _).trans ((s.app m τ).front i hi hik) ((H.x i).ψ_eqv m (hp m τ))⟩⟩

end IC

end Found

#print axioms Found.IC.liftGenC
#print axioms Found.IC.liftE1c
#print axioms Found.IC.liftE2c
#print axioms Found.IC.coslice_quasi
