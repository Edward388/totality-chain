/-
  T153 ((infinity,1)-categories), part 15. found/IC15 — sections of maps
  with the boundary lifting property, III: if π : E -> K lifts vertices and
  fills every boundary ∂Delta^(m+1) of E lying over a simplex of K, then π
  has a section (a simplicial map s : K -> E with π s = id).  By induction
  on dimension: non-degenerate simplices get lifts with the right faces,
  degenerate ones are pulled back, and naturality is checked by splitting
  maps of Delta into degeneracies and faces.  This is the engine behind
  "X quasi-category => slices and function complexes are quasi-categories".

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC14

namespace Found

namespace IC

open Simp

universe w

variable (Kw : ClW.{w}) (Kc : CP.Classical') {K E : SSet.{w}} (π : PNat E K)
  (L0 : ∀ τ : (K.obj (0 : Nat)).car, ∃ e : (E.obj (0 : Nat)).car, (K.obj (0 : Nat)).eqv (π.app (0 : Nat) e) τ)
  (L1 : ∀ (τ : (K.obj (1 : Nat)).car) (b0 b1 : (E.obj (0 : Nat)).car),
    (K.obj (0 : Nat)).eqv (π.app (0 : Nat) b0) (dd K 0 τ) → (K.obj (0 : Nat)).eqv (π.app (0 : Nat) b1) (dd K 1 τ) →
    ∃ e : (E.obj (1 : Nat)).car, (K.obj (1 : Nat)).eqv (π.app (1 : Nat) e) τ ∧
      (E.obj (0 : Nat)).eqv (dd E 0 e) b0 ∧ (E.obj (0 : Nat)).eqv (dd E 1 e) b1)
  (L2 : ∀ (n : Nat) (τ : (K.obj (n + 2 : Nat)).car) (b : Bdry E n),
    (∀ j, j ≤ n + 2 → (K.obj (n + 1 : Nat)).eqv (π.app (n + 1 : Nat) (b.x j)) (dd K j τ)) →
    ∃ e : (E.obj (n + 2 : Nat)).car, (K.obj (n + 2 : Nat)).eqv (π.app (n + 2 : Nat) e) τ ∧ BFills b e)

def ProjK (k : Nat) : Prop := ∀ τ : (K.obj (k : Nat)).car,
  (K.obj (k : Nat)).eqv (π.app (k : Nat) (secS Kw Kc π L0 k τ)) τ

def NatK (k : Nat) : Prop := ∀ (τ : (K.obj (k : Nat)).car) (m' : Nat) (g : DHom m' k),
  (E.obj (m' : Nat)).eqv (secS Kw Kc π L0 m' (mp K g τ)) (mp E g (secS Kw Kc π L0 k τ))

theorem eqv_of_eq {S : Setd.{w}} {a b : S.car} (h : a = b) : S.eqv a b := h ▸ S.refl a

theorem pull (X : SSet.{w}) {a b c : Nat} {g : DHom a c} {u : DHom a b} {v : DHom b c}
    (h : ∀ i, i ≤ a → g.f i = (dComp u v).f i) (x : (X.obj (c : Nat)).car) :
    (X.obj (a : Nat)).eqv (mp X g x) (mp X u (mp X v x)) :=
  (X.obj _).trans (mp_resp X h x) ((X.obj _).symm (mp_comp X u v x))

/-- naturality over vertices -/
theorem nat0 : NatK Kw Kc π L0 0 := fun τ => by
  intro m' g
  induction m' with
  | zero =>
    have hg : ∀ i, i ≤ 0 → g.f i = i := fun i hi =>
      (Nat.eq_zero_of_le_zero (g.bound i hi)).trans (Nat.eq_zero_of_le_zero hi).symm
    rw [secS_inv Kw Kc π L0 0 (mp_idl K g hg τ)]
    exact (E.obj _).symm (mp_idl E g hg _)
  | succ m1 ih =>
    have hg : ∀ i, i ≤ m1 + 1 → g.f i = (dComp (degen m1 0 (Nat.zero_le m1)) (cstAll m1)).f i := fun i hi =>
      Nat.eq_zero_of_le_zero (g.bound i hi)
    rw [secS_inv Kw Kc π L0 _ (pull K hg τ)]
    exact (E.obj _).trans (secS_degen Kw Kc π L0 m1 _ 0 (Nat.zero_le m1))
      ((E.obj _).trans (mp_eqv E _ (ih (cstAll m1))) ((E.obj _).symm (pull E hg _)))

/-- naturality at a non-degenerate simplex whose faces are right -/
theorem natND (k1 : Nat) (τ : (K.obj (k1 + 1 : Nat)).car)
    (hf : ∀ j, j ≤ k1 + 1 → (E.obj (k1 : Nat)).eqv (dd E j (secS Kw Kc π L0 (k1 + 1) τ)) (secS Kw Kc π L0 k1 (dd K j τ)))
    (hN : NatK Kw Kc π L0 k1) : ∀ (N m' : Nat), m' ≤ N → ∀ g : DHom m' (k1 + 1),
    (E.obj (m' : Nat)).eqv (secS Kw Kc π L0 m' (mp K g τ)) (mp E g (secS Kw Kc π L0 (k1 + 1) τ))
  | N, m', hm, g =>
    match Kc.lem (∃ i, i < m' ∧ g.f i = g.f (i + 1)) with
    | .inl ⟨i, hi, e⟩ =>
      match m', N, hm, g, hi, e with
      | m1 + 1, N' + 1, hm, g, hi, e =>
        have hfac : ∀ j, j ≤ m1 + 1 → g.f j = (dComp (degen m1 i (Nat.le_of_lt_succ hi)) (dComp (face m1 (i + 1)) g)).f j :=
          factor_step g (Nat.le_of_lt_succ hi) e
        by
          rw [secS_inv Kw Kc π L0 _ (pull K hfac τ)]
          exact (E.obj _).trans (secS_degen Kw Kc π L0 m1 _ i _)
            ((E.obj _).trans (mp_eqv E _ (natND k1 τ hf hN N' m1 (Nat.le_of_succ_le_succ hm) _))
              ((E.obj _).symm (pull E hfac _)))
      | _ + 1, 0, hm, _, _, _ => absurd hm (Nat.not_succ_le_zero _)
    | .inr hrep =>
      have hst : StrictM g := fun i hi => match Kc.lem (g.f i < g.f (i + 1)) with
        | .inl h => h
        | .inr h => absurd ⟨i, hi, Nat.le_antisymm (dmono g (Nat.le_succ i) hi) (Nat.ge_of_not_lt h)⟩ hrep
      match Kc.lem (∃ j, j ≤ k1 + 1 ∧ ∀ a, a ≤ m' → g.f a ≠ j) with
      | .inl ⟨j, hj, hmiss⟩ =>
        have hfac : ∀ i, i ≤ m' → g.f i = (dComp (dComp g (degen k1 (Nat.pred j) (Nat.pred_le_pred hj))) (face k1 j)).f i :=
          fun i hi => (sk_dg (hmiss i hi)).symm
        by
          rw [secS_inv Kw Kc π L0 _ (pull K hfac τ)]
          exact (E.obj _).trans (hN (dd K j τ) m' _)
            ((E.obj _).trans (mp_eqv E _ ((E.obj _).symm (hf j hj))) ((E.obj _).symm (pull E hfac _)))
      | .inr hfull =>
        have hs : Surj g := fun j hj => match Kc.lem (∃ a, a ≤ m' ∧ g.f a = j) with
          | .inl h => h
          | .inr h => absurd ⟨j, hj, fun a ha e => h ⟨a, ha, e⟩⟩ hfull
        have hid := surj_strict_id hst hs
        by
          cases surj_strict_dim hst hs
          rw [secS_inv Kw Kc π L0 _ (mp_idl K g hid τ)]
          exact (E.obj _).symm (mp_idl E g hid _)

include L1 L2 in
/-- a non-degenerate simplex above the vertices gets a lift with the right faces -/
theorem liftOK (k1 : Nat) (hP : ProjK Kw Kc π L0 k1) (hN : NatK Kw Kc π L0 k1)
    (τ : (K.obj (k1 + 1 : Nat)).car) (hnd : NonDeg τ) :
    (K.obj (k1 + 1 : Nat)).eqv (π.app (k1 + 1 : Nat) (secS Kw Kc π L0 (k1 + 1) τ)) τ ∧
    ∀ j, j ≤ k1 + 1 → (E.obj (k1 : Nat)).eqv (dd E j (secS Kw Kc π L0 (k1 + 1) τ)) (secS Kw Kc π L0 k1 (dd K j τ)) := by
  have hk : ¬ (ezC Kw Kc τ).1 < k1 + 1 := fun hk => hnd (match ezC_spec Kw Kc τ with
    | ⟨h1, _, h3⟩ => ⟨_, _, _, h1, hk, h3⟩)
  rw [sec_nd Kw Kc π L0 τ hk]
  refine chT_spec Kw π L0 τ (liftP π τ (secS Kw Kc π L0 k1)) ?_
  match k1, τ, hP, hN with
  | 0, τ, hP, _ =>
    match L1 τ (secS Kw Kc π L0 0 (dd K 0 τ)) (secS Kw Kc π L0 0 (dd K 1 τ)) (hP _) (hP _) with
    | ⟨e, h, h0, h1⟩ => exact ⟨e, h, le1_cases (P := fun j => (E.obj (0 : Nat)).eqv (dd E j e)
        (secS Kw Kc π L0 0 (dd K j τ))) h0 h1⟩
  | n + 1, τ, hP, hN =>
    let b : Bdry E n := {
      x := fun j => secS Kw Kc π L0 (n + 1) (dd K j τ)
      compat := fun i j hij _ =>
        (E.obj _).trans ((E.obj _).symm (hN (dd K (j + 1) τ) n (face n i)))
          ((E.obj _).trans (eqv_of_eq (secS_inv Kw Kc π L0 n (dd_dd K hij τ))) (hN (dd K i τ) n (face n j))) }
    match L2 n τ b (fun j _ => hP _) with
    | ⟨e, h, hfill⟩ => exact ⟨e, h, hfill⟩

include L1 L2 in
theorem stepK (k : Nat) (IH : ∀ k0, k0 < k → ProjK Kw Kc π L0 k0 ∧ NatK Kw Kc π L0 k0) :
    ProjK Kw Kc π L0 k ∧ NatK Kw Kc π L0 k :=
  match k, IH with
  | 0, _ => ⟨fun τ => chT_spec Kw π L0 τ _ (L0 τ), nat0 Kw Kc π L0⟩
  | k1 + 1, IH =>
    have IH1 := IH k1 (Nat.lt_succ_self k1)
    have ND := liftOK Kw Kc π L0 L1 L2 k1 IH1.1 IH1.2
    ⟨fun τ => match Nat.lt_or_ge (ezC Kw Kc τ).1 (k1 + 1) with
      | .inl hk => by
        rw [sec_deg Kw Kc π L0 τ hk]
        exact (K.obj _).trans (π.nat _ _)
          ((K.obj _).trans (mp_eqv K _ ((IH _ hk).1 _)) ((K.obj _).symm (ezC_spec Kw Kc τ).2.2))
      | .inr hk => (ND τ (nondeg_of_full Kw Kc τ (Nat.not_lt_of_ge hk))).1,
     fun τ m' g => by
      have sp := ezC_spec Kw Kc τ
      have cz := secS_ez Kw Kc π L0 _ τ
      have hle := surj_le Kc _ sp.1
      have key : ∀ (m'' : Nat) (g' : DHom m'' (ezC Kw Kc τ).1),
          (E.obj (m'' : Nat)).eqv (secS Kw Kc π L0 m'' (mp K g' (ezC Kw Kc τ).2.2))
            (mp E g' (secS Kw Kc π L0 _ (ezC Kw Kc τ).2.2)) := by
        match Nat.lt_or_ge (ezC Kw Kc τ).1 (k1 + 1) with
        | .inl hk => exact (IH _ hk).2 _
        | .inr hk =>
          have hnd := sp.2.1
          revert hnd
          revert hk
          revert hle
          generalize ezC Kw Kc τ = D
          intro hle hk hnd
          obtain ⟨k0, η, τ0⟩ := D
          have h0 : k0 = k1 + 1 := Nat.le_antisymm hle hk
          cases h0
          have hfa := (ND τ0 hnd).2
          exact fun m'' g' => natND Kw Kc π L0 k1 τ0 hfa IH1.2 m'' m'' (Nat.le_refl _) g'
      rw [secS_inv Kw Kc π L0 _ ((K.obj _).trans (mp_eqv K g sp.2.2) (mp_comp K g _ _))]
      exact (E.obj _).trans (key m' _) ((E.obj _).trans ((E.obj _).symm (mp_comp E _ _ _))
        (mp_eqv E g ((E.obj _).symm cz)))⟩

include L1 L2 in
theorem mainK : ∀ (N k : Nat), k ≤ N → ProjK Kw Kc π L0 k ∧ NatK Kw Kc π L0 k
  | 0, k, hk => stepK Kw Kc π L0 L1 L2 k (fun _ h => absurd (Nat.lt_of_lt_of_le h hk) (Nat.not_lt_zero _))
  | N + 1, k, hk => stepK Kw Kc π L0 L1 L2 k (fun k0 h =>
      mainK N k0 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h hk)))

/-- the section -/
def secN : PNat K E where
  app m τ := secS Kw Kc π L0 m τ
  app_eqv m {_ _} h := by rw [secS_inv Kw Kc π L0 m h]; exact (E.obj _).refl _
  nat {_ b} g τ := (mainK Kw Kc π L0 L1 L2 b b (Nat.le_refl _)).2 τ _ g

include L1 L2 in
/-- maps with the boundary lifting property have sections -/
theorem secN_proj (m : Nat) (τ : (K.obj (m : Nat)).car) :
    (K.obj (m : Nat)).eqv (π.app (m : Nat) ((secN Kw Kc π L0 L1 L2).app (m : Nat) τ)) τ :=
  (mainK Kw Kc π L0 L1 L2 m m (Nat.le_refl _)).1 τ

end IC

end Found

#print axioms Found.IC.nat0
#print axioms Found.IC.natND
#print axioms Found.IC.liftOK
#print axioms Found.IC.mainK
#print axioms Found.IC.secN
#print axioms Found.IC.secN_proj
#print axioms Found.IC.eqv_of_eq
#print axioms Found.IC.pull
#print axioms Found.IC.stepK
