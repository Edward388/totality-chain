/-
  T153 ((infinity,1)-categories), part 18. found/IC18 — slices of
  quasi-categories are quasi-categories (Joyal; Lurie HTT 2.1.2.2), inside
  the classical point.  The filler of the horn of IC17 is an admissible
  value with the prescribed faces, so EW -> K has the boundary lifting
  property; its section (IC15) together with the Delta-part filler σ is a
  simplex of X_/p filling the given inner horn.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC17

namespace Found

namespace IC

open Simp

universe w

variable {K X : SSet.{w}} {p : PNat K X} {n k : Nat} {H : Horn (Slice p) n k} {σ : (X.obj (n + 2 : Nat)).car}
  (hσ : ∀ i, i ≤ n + 2 → i ≠ k → (X.obj (n + 1 : Nat)).eqv (dd X i σ) ((H.x i).σ))
  (hk0 : 0 < k) (hk : k < n + 2) (hQ : Quasi X)

theorem ne_back {k n q : Nat} (hk : k < n + 2) : q + (n + 3) ≠ k := fun h =>
  Nat.not_le_of_gt hk (Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_add_left _ q)) (Nat.le_of_eq h))

include hk0 hk hQ in
/-- the general boundary lift over an (m'+1)-simplex -/
theorem liftGen (m' : Nat) (τ : (K.obj (m' + 1 : Nat)).car) (b : Nat → EW H σ m')
    (hb : ∀ j, j ≤ m' + 1 → (K.obj (m' : Nat)).eqv (b j).τ (dd K j τ))
    (BB : ∀ q q'', q ≤ q'' → q'' ≤ m' →
      (X.obj (n + 2 + m' : Nat)).eqv (dd X (q + (n + 3)) (mp X (castB n m') (b (q'' + 1)).w))
        (dd X (q'' + (n + 3)) (mp X (castB n m') (b q).w))) :
    ∃ e : EW H σ (m' + 1), e.τ = τ ∧ ∀ j, j ≤ m' + 1 →
      ((EWS H σ).obj (m' : Nat)).eqv ((EWS H σ).map (a := (m' : Nat)) (b := (m' + 1 : Nat)) (face m' j) e) (b j) :=
  match hQ (n + 2 + m') k hk0 (Nat.lt_of_lt_of_le hk (Nat.le_trans (Nat.le_add_right _ m') (Nat.le_add_right _ 2)))
      (hornBH m' τ b hb BB) with
  | ⟨t, ht⟩ =>
    have hfr : ∀ i, i ≤ n + 2 → i ≠ k → (X.obj (n + 2 + m' + 1 : Nat)).eqv (dd X i t) ((H.x i).ψ (m' + 1) τ) :=
      fun i hi hik => (front_eq m' τ b (Nat.lt_succ_of_le hi)) ▸
        ht i (Nat.le_trans hi (Nat.le_trans (Nat.le_add_right _ m') (Nat.le_add_right _ 2))) hik
    have hbk : ∀ q, q ≤ m' + 1 → (X.obj (n + 2 + m' + 1 : Nat)).eqv (dd X (q + (n + 3)) t) (mp X (castB n m') (b q).w) :=
      fun q hq => (back_eq m' τ b q) ▸ ht (q + (n + 3)) (Nat.le_trans (Nat.add_le_add_right hq _)
        (Nat.le_of_eq ((Nat.add_comm _ _).trans (congrArg Nat.succ (succ_add' (n + 2) m'))))) (ne_back hk)
    ⟨⟨τ, mp X (castT n m') t,
      fun i hi hik => (X.obj _).trans (mp_comp X _ _ _)
        ((X.obj _).trans (mp_resp X (g := face (n + 2 + m' + 1) i) (fun r _ => J_face_front (m' + 1) hi r) t)
          (hfr i hi hik)),
      (X.obj _).trans (mp_ceq' X _ _ (inK (n + 1) (m' + 1)) (face (n + 2 + m' + 1) 0) (fun r _ => by
          show r + (n + 2 + 1) = sk 0 (r + (n + 1 + 1))
          rw [sk_ge (Nat.zero_le _)]; rfl) t)
        ((X.obj _).trans (mp_eqv X _ (hfr 0 (Nat.zero_le _) (fun h : 0 = k => Nat.lt_irrefl 0 (h.symm ▸ hk0 : 0 < 0))))
          ((H.x 0).ψ_K (m' + 1) τ)),
      (X.obj _).trans (mp_ceq' X _ _ (dComp (inD (n + 2) m') (castR n m')) (face (n + 2 + m' + 1) (0 + (n + 3)))
          (fun r hr => (sk_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hr) (Nat.le_of_eq (Nat.zero_add _).symm))).symm) t)
        ((X.obj _).trans (mp_eqv X _ (hbk 0 (Nat.zero_le _)))
          ((X.obj _).trans (mp_comp X _ _ _) ((X.obj _).trans
            (mp_resp X (g := inD (n + 2) m') (fun _ _ => rfl) _) (b 0).base)))⟩,
     rfl,
     fun j hj => ⟨(K.obj _).symm (hb j hj),
      (X.obj _).trans (mp_ceq' X _ _ (castR n m') (face (n + 2 + m' + 1) (j + (n + 3)))
          (fun r _ => J_face_back (n + 2) r) t)
        ((X.obj _).trans (mp_eqv X _ (hbk j hj))
          ((X.obj _).trans (mp_comp X _ _ _) (mp_idl X _ (fun _ _ => rfl) _)))⟩⟩

include hk0 hk hQ in
theorem liftE1 (τ : (K.obj (1 : Nat)).car) (b0 b1 : ((EWS H σ).obj (0 : Nat)).car)
    (h0 : (K.obj (0 : Nat)).eqv ((piW H σ).app (0 : Nat) b0) (dd K 0 τ))
    (h1 : (K.obj (0 : Nat)).eqv ((piW H σ).app (0 : Nat) b1) (dd K 1 τ)) :
    ∃ e : ((EWS H σ).obj (1 : Nat)).car, (K.obj (1 : Nat)).eqv ((piW H σ).app (1 : Nat) e) τ ∧
      ((EWS H σ).obj (0 : Nat)).eqv (dd (EWS H σ) 0 e) b0 ∧ ((EWS H σ).obj (0 : Nat)).eqv (dd (EWS H σ) 1 e) b1 :=
  have hbase : ∀ (c : EW H σ 0), (X.obj (n + 2 + 0 : Nat)).eqv (dd X (0 + (n + 3)) (mp X (castB n 0) c.w)) σ :=
    fun c => (X.obj _).trans (mp_comp X _ _ _) ((X.obj _).trans (mp_resp X (g := inD (n + 2) 0) (fun _ hr =>
      sk_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hr) (Nat.le_of_eq (Nat.zero_add _).symm))) _) c.base)
  match liftGen hk0 hk hQ 0 τ (fun j => match j with | 0 => b0 | _ + 1 => b1)
      (fun j hj => match j, hj with
        | 0, _ => h0
        | 1, _ => h1
        | _ + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _))
      (fun q q'' hq hq'' => match q, q'', hq, hq'' with
        | 0, 0, _, _ => (X.obj _).trans (hbase b1) ((X.obj _).symm (hbase b0))
        | _, _ + 1, _, h => absurd h (Nat.not_succ_le_zero _)
        | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)) with
  | ⟨e, he, hf⟩ => ⟨e, he ▸ (K.obj _).refl _, hf 0 (Nat.zero_le _), hf 1 (Nat.le_refl _)⟩

def castBB (n n' : Nat) : DHom (n + 2 + (n' + 1)) (n + 2 + 1 + n') :=
  castD _ _ (Nat.le_of_eq (succ_add' (n + 2) n').symm)

include hk0 hk hQ in
theorem liftE2 (n' : Nat) (τ : (K.obj (n' + 2 : Nat)).car) (b : Bdry (EWS H σ) n')
    (hb : ∀ j, j ≤ n' + 2 → (K.obj (n' + 1 : Nat)).eqv ((piW H σ).app (n' + 1 : Nat) (b.x j)) (dd K j τ)) :
    ∃ e : ((EWS H σ).obj (n' + 2 : Nat)).car, (K.obj (n' + 2 : Nat)).eqv ((piW H σ).app (n' + 2 : Nat) e) τ ∧
      BFills b e :=
  match liftGen hk0 hk hQ (n' + 1) τ b.x hb (fun q q'' hq hq'' =>
      (X.obj _).trans (mp_ceq' X _ _ (castBB n n') (J (dId (n + 2)) (face n' q)) (fun r _ => (J_face_back (n + 2) r).symm) _)
        ((X.obj _).trans (mp_eqv X _ (b.compat q q'' hq hq'').2)
          (mp_ceq' X _ _ _ _ (fun r _ => J_face_back (n + 2) r) _))) with
  | ⟨e, he, hf⟩ => ⟨e, he ▸ (K.obj _).refl _, hf⟩

/-- slices of quasi-categories are quasi-categories (in the classical point) -/
theorem slice_quasi (Kw : ClW.{w}) (Kc : CP.Classical') {K X : SSet.{w}} (p : PNat K X) (hQ : Quasi X) :
    Quasi (Slice p) := fun n k hk0 hk H =>
  match hQ n k hk0 hk ⟨fun i => (H.x i).σ, fun i j hij hj hi hj1 => (H.compat i j hij hj hi hj1).1⟩ with
  | ⟨σ, hσ⟩ =>
    have hp := secN_proj Kw Kc (piW H σ) (liftV hσ hk0 hk hQ) (liftE1 hk0 hk hQ)
      (fun n' τ b hb => liftE2 hk0 hk hQ n' τ b hb)
    let s := secN Kw Kc (piW H σ) (liftV hσ hk0 hk hQ) (liftE1 hk0 hk hQ)
      (fun n' τ b hb => liftE2 hk0 hk hQ n' τ b hb)
    ⟨⟨σ, fun m τ => (s.app m τ).w, fun m {_ _} h => (s.app_eqv m h).2, fun g τ => (s.nat g τ).2,
       fun m τ => (X.obj _).trans (s.app m τ).back (p.app_eqv _ (hp m τ)), fun m τ => (s.app m τ).base⟩,
     fun i hi hik => ⟨hσ i hi hik, fun m τ =>
       (X.obj _).trans ((s.app m τ).front i hi hik) ((H.x i).ψ_eqv m (hp m τ))⟩⟩

end IC

end Found

#print axioms Found.IC.liftGen
#print axioms Found.IC.liftE1
#print axioms Found.IC.liftE2
#print axioms Found.IC.slice_quasi
#print axioms Found.IC.ne_back
