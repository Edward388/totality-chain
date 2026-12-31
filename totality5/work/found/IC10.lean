/-
  T153 ((infinity,1)-categories), part 10. found/IC10 — the Eilenberg–Zilber
  lemma for (setoid) simplicial sets, inside the classical point (excluded
  middle and choice as hypothesis variables).  A simplex is degenerate when
  it is a pullback along a proper surjection; every simplex is a pullback of
  a non-degenerate one along a surjection, and the surjection and the
  non-degenerate simplex are unique.  Ingredients: monotone sections of
  surjections, and the one-step factorization φ = φ ∘ δ_(i+1) ∘ σ_i when
  φ(i) = φ(i+1).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC9
import found.ClassicalPoint

namespace Found

namespace IC

open Simp

universe w

/-! ## surjections and their sections -/

def Surj {m k : Nat} (η : DHom m k) : Prop := ∀ j, j ≤ k → ∃ a, a ≤ m ∧ η.f a = j

theorem dmono {m k : Nat} (η : DHom m k) {a b : Nat} (h : a ≤ b) (hb : b ≤ m) : η.f a ≤ η.f b :=
  Simp.Delta.mono_of_succ η h hb

/-- preimages of a monotone map are ordered like the values -/
theorem pre_lt {m k : Nat} (η : DHom m k) {a a' : Nat} (ha : a ≤ m) (h : η.f a < η.f a') : a < a' :=
  match Nat.lt_or_ge a a' with
  | .inl h' => h'
  | .inr h' => absurd (dmono η h' ha) (Nat.not_le_of_gt h)

theorem surj_id (m : Nat) : Surj (dId m) := fun j hj => ⟨j, hj, rfl⟩

theorem surj_comp {m k l : Nat} {η : DHom m k} {θ : DHom k l} (h1 : Surj η) (h2 : Surj θ) : Surj (dComp η θ) :=
  fun j hj => match h2 j hj with
  | ⟨b, hb, eb⟩ => match h1 b hb with
    | ⟨a, ha, ea⟩ => ⟨a, ha, by show θ.f (η.f a) = j; rw [ea, eb]⟩

variable (Kc : CP.Classical')

/-- a chosen preimage -/
def pre {m k : Nat} (η : DHom m k) (hs : Surj η) (j : Nat) : Nat :=
  Kc.ch (fun a => j ≤ k → a ≤ m ∧ η.f a = j) (match Kc.lem (j ≤ k) with
    | .inl h => match hs j h with | ⟨a, ha, e⟩ => ⟨a, fun _ => ⟨ha, e⟩⟩
    | .inr h => ⟨0, fun h' => absurd h' h⟩)

theorem pre_spec {m k : Nat} (η : DHom m k) (hs : Surj η) {j : Nat} (hj : j ≤ k) :
    pre Kc η hs j ≤ m ∧ η.f (pre Kc η hs j) = j :=
  Kc.ch_spec (fun a => j ≤ k → a ≤ m ∧ η.f a = j) _ hj

/-- the section through i: η(i) ↦ i, other values ↦ chosen preimages -/
def secf {m k : Nat} (η : DHom m k) (hs : Surj η) (i j : Nat) : Nat :=
  cond (gtb (η.f i) j) (pre Kc η hs j) (cond (gtb j (η.f i)) (pre Kc η hs j) i)

theorem secf_spec {m k : Nat} (η : DHom m k) (hs : Surj η) {i : Nat} (hi : i ≤ m) {j : Nat} (hj : j ≤ k) :
    secf Kc η hs i j ≤ m ∧ η.f (secf Kc η hs i j) = j :=
  match Nat.lt_or_ge j (η.f i) with
  | .inl h => by
    show cond (gtb (η.f i) j) _ _ ≤ m ∧ η.f (cond (gtb (η.f i) j) _ _) = j
    rw [lt_gtb _ _ h]; exact pre_spec Kc η hs hj
  | .inr h => match Nat.lt_or_ge (η.f i) j with
    | .inl h' => by
      show cond (gtb (η.f i) j) _ (cond (gtb j (η.f i)) _ _) ≤ m ∧
        η.f (cond (gtb (η.f i) j) _ (cond (gtb j (η.f i)) _ _)) = j
      rw [le_gtb _ _ h, lt_gtb _ _ h']; exact pre_spec Kc η hs hj
    | .inr h' => by
      show cond (gtb (η.f i) j) _ (cond (gtb j (η.f i)) _ _) ≤ m ∧
        η.f (cond (gtb (η.f i) j) _ (cond (gtb j (η.f i)) _ _)) = j
      rw [le_gtb _ _ h, le_gtb _ _ h']
      exact ⟨hi, Nat.le_antisymm h h'⟩

theorem secf_at {m k : Nat} (η : DHom m k) (hs : Surj η) (i : Nat) : secf Kc η hs i (η.f i) = i := by
  show cond (gtb (η.f i) (η.f i)) _ (cond (gtb (η.f i) (η.f i)) _ _) = i
  rw [le_gtb _ _ (Nat.le_refl _)]
  rfl

/-- the section of a surjection through i, a map [k] -> [m] -/
def sec {m k : Nat} (η : DHom m k) (hs : Surj η) (i : Nat) (hi : i ≤ m) : DHom k m :=
  ⟨secf Kc η hs i, fun j hj => Nat.le_of_lt (pre_lt η (secf_spec Kc η hs hi (Nat.le_of_lt hj)).1
      (by rw [(secf_spec Kc η hs hi (Nat.le_of_lt hj)).2, (secf_spec Kc η hs hi hj).2]; exact Nat.lt_succ_self j)),
    fun j hj => (secf_spec Kc η hs hi hj).1⟩

/-! ## the one-step factorization -/

theorem succ_pred_of {i j : Nat} (h : i + 1 ≤ j) : Nat.pred j + 1 = j :=
  match j, h with
  | _ + 1, _ => rfl

/-- if φ(i) = φ(i+1) then φ = φ ∘ δ_(i+1) ∘ σ_i on [k+1] -/
theorem factor_step {k k' : Nat} (φ : DHom (k + 1) k') {i : Nat} (hi : i ≤ k) (e : φ.f i = φ.f (i + 1)) :
    ∀ j, j ≤ k + 1 → φ.f j = (dComp (degen k i hi) (dComp (face k (i + 1)) φ)).f j := fun j _ =>
  match Nat.lt_or_ge j (i + 1) with
  | .inl h => by
    show φ.f j = φ.f (sk (i + 1) (dg i j))
    rw [dg_lt h, sk_lt h]
  | .inr h => match Nat.lt_or_ge j (i + 2) with
    | .inl h2 => by
      have ej : j = i + 1 := Nat.le_antisymm (Nat.le_of_lt_succ h2) h
      show φ.f j = φ.f (sk (i + 1) (dg i j))
      rw [dg_ge h, ej]
      show φ.f (i + 1) = φ.f (sk (i + 1) i)
      rw [sk_lt (Nat.lt_succ_self i)]; exact e.symm
    | .inr h2 => by
      show φ.f j = φ.f (sk (i + 1) (dg i j))
      rw [dg_ge h, sk_ge (Nat.le_of_succ_le_succ (Nat.le_trans h2 (Nat.le_of_eq (succ_pred_of h).symm))),
        succ_pred_of h]

theorem surj_degen (k i : Nat) (hi : i ≤ k) : Surj (degen k i hi) := fun j hj =>
  match Nat.lt_or_ge j (i + 1) with
  | .inl h => ⟨j, Nat.le_succ_of_le hj, dg_lt h⟩
  | .inr h => ⟨j + 1, Nat.succ_le_succ hj, (dg_ge (Nat.le_succ_of_le h)).trans rfl⟩

/-! ## strictly monotone maps -/

def StrictM {k k' : Nat} (φ : DHom k k') : Prop := ∀ i, i < k → φ.f i < φ.f (i + 1)

theorem strict_ge {k k' : Nat} {φ : DHom k k'} (h : StrictM φ) : ∀ i, i ≤ k → i ≤ φ.f i
  | 0, _ => Nat.zero_le _
  | i + 1, hi => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (strict_ge h i (Nat.le_of_succ_le hi)) (h i hi))

theorem strict_dim {k k' : Nat} {φ : DHom k k'} (h : StrictM φ) : k ≤ k' :=
  Nat.le_trans (strict_ge h k (Nat.le_refl k)) (φ.bound k (Nat.le_refl k))

theorem strict_le_aux {k : Nat} {φ : DHom k k} (h : StrictM φ) : ∀ d i, i + d = k → φ.f i ≤ i
  | 0, i, e => e ▸ φ.bound i (Nat.le_of_eq e)
  | d + 1, i, e =>
    have e' : (i + 1) + d = k := (Nat.succ_add i d).trans e
    Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (h i (by rw [← e]; exact Nat.succ_le_succ (Nat.le_add_right i d)))
      (strict_le_aux h d (i + 1) e'))

theorem strict_id {k : Nat} {φ : DHom k k} (h : StrictM φ) : ∀ i, i ≤ k → φ.f i = i := fun i hi =>
  match le_split hi with
  | ⟨d, e⟩ => Nat.le_antisymm (strict_le_aux h d i e) (strict_ge h i hi)
where
  le_split {i k : Nat} (h : i ≤ k) : ∃ d, i + d = k := by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | step _ ih => match ih with | ⟨d, e⟩ => exact ⟨d + 1, congrArg Nat.succ e⟩

/-! ## degenerate and non-degenerate simplices -/

variable {X : SSet.{w}}

def Deg {m : Nat} (τ : (X.obj (m : Nat)).car) : Prop :=
  ∃ (k : Nat) (η : DHom m k) (τ' : (X.obj (k : Nat)).car), Surj η ∧ k < m ∧ (X.obj (m : Nat)).eqv τ (mp X η τ')

def NonDeg {m : Nat} (τ : (X.obj (m : Nat)).car) : Prop := ¬ Deg τ

theorem nondeg_eqv {m : Nat} {τ τ' : (X.obj (m : Nat)).car} (e : (X.obj (m : Nat)).eqv τ τ') (h : NonDeg τ) :
    NonDeg τ' := fun ⟨k, η, σ, hs, hk, e'⟩ => h ⟨k, η, σ, hs, hk, (X.obj _).trans e e'⟩

include Kc in
/-- Eilenberg–Zilber, existence -/
theorem ez_exists : ∀ (N m : Nat), m ≤ N → ∀ τ : (X.obj (m : Nat)).car,
    ∃ (k : Nat) (η : DHom m k) (τ0 : (X.obj (k : Nat)).car), Surj η ∧ NonDeg τ0 ∧ (X.obj (m : Nat)).eqv τ (mp X η τ0)
  | 0, m, hm, τ => match Kc.lem (Deg τ) with
    | .inl ⟨_, _, _, _, hk, _⟩ => absurd (Nat.lt_of_lt_of_le hk hm) (Nat.not_lt_zero _)
    | .inr h => ⟨m, dId m, τ, surj_id m, h, (X.obj _).symm (mp_idl X (dId m) (fun _ _ => rfl) τ)⟩
  | N + 1, m, hm, τ => match Kc.lem (Deg τ) with
    | .inl ⟨k, η, τ', hs, hk, e⟩ =>
      match ez_exists N k (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hk hm)) τ' with
      | ⟨k0, η', τ0, hs', hn, e'⟩ => ⟨k0, dComp η η', τ0, surj_comp hs hs', hn,
          (X.obj _).trans e ((X.obj _).trans (mp_eqv X η e') (mp_comp X η η' τ0))⟩
    | .inr h => ⟨m, dId m, τ, surj_id m, h, (X.obj _).symm (mp_idl X (dId m) (fun _ _ => rfl) τ)⟩

include Kc in
/-- a non-degenerate simplex pulled back from another one along φ: φ is strictly monotone -/
theorem nondeg_strict {k k' : Nat} {τ0 : (X.obj (k : Nat)).car} (hn : NonDeg τ0) (φ : DHom k k')
    (τ1 : (X.obj (k' : Nat)).car) (e : (X.obj (k : Nat)).eqv τ0 (mp X φ τ1)) : StrictM φ := fun i hi =>
  match Kc.lem (φ.f i < φ.f (i + 1)) with
  | .inl h => h
  | .inr h => absurd e (fun e => match k, φ, τ0, hn, hi, e with
    | k1 + 1, φ, _, hn, hi, e =>
      have eq : φ.f i = φ.f (i + 1) := Nat.le_antisymm (dmono φ (Nat.le_succ i) hi) (Nat.ge_of_not_lt h)
      hn ⟨k1, degen k1 i (Nat.le_of_lt_succ hi), mp X (dComp (face k1 (i + 1)) φ) τ1,
        surj_degen k1 i (Nat.le_of_lt_succ hi), Nat.lt_succ_self k1,
        (X.obj _).trans e ((X.obj _).trans (mp_resp X (factor_step φ (Nat.le_of_lt_succ hi) eq) τ1)
          ((X.obj _).symm (mp_comp X _ _ τ1)))⟩)

/-- pulling back along a surjection and then a section is the identity -/
theorem sec_pull {m k : Nat} (η : DHom m k) (hs : Surj η) {i : Nat} (hi : i ≤ m) (x : (X.obj (k : Nat)).car) :
    (X.obj (k : Nat)).eqv (mp X (sec Kc η hs i hi) (mp X η x)) x :=
  (X.obj _).trans (mp_comp X _ _ x) (mp_idl X _ (fun _ hj => (secf_spec Kc η hs hi hj).2) x)

include Kc in
/-- Eilenberg–Zilber, uniqueness of the dimension -/
theorem ez_dim {m k k' : Nat} {η : DHom m k} {η' : DHom m k'} (hs : Surj η) (hs' : Surj η')
    {τ0 : (X.obj (k : Nat)).car} {τ0' : (X.obj (k' : Nat)).car} (hn : NonDeg τ0) (hn' : NonDeg τ0')
    (e : (X.obj (m : Nat)).eqv (mp X η τ0) (mp X η' τ0')) : k = k' :=
  Nat.le_antisymm
    (strict_dim (nondeg_strict Kc hn (dComp (sec Kc η hs 0 (Nat.zero_le m)) η') τ0'
      ((X.obj _).trans ((X.obj _).symm (sec_pull Kc η hs (Nat.zero_le m) τ0))
        ((X.obj _).trans (mp_eqv X _ e) (mp_comp X _ _ τ0')))))
    (strict_dim (nondeg_strict Kc hn' (dComp (sec Kc η' hs' 0 (Nat.zero_le m)) η) τ0
      ((X.obj _).trans ((X.obj _).symm (sec_pull Kc η' hs' (Nat.zero_le m) τ0'))
        ((X.obj _).trans (mp_eqv X _ ((X.obj _).symm e)) (mp_comp X _ _ τ0)))))

include Kc in
/-- Eilenberg–Zilber, uniqueness of the surjection and of the non-degenerate simplex -/
theorem ez_uniq {m k : Nat} {η η' : DHom m k} (hs : Surj η)
    {τ0 τ0' : (X.obj (k : Nat)).car} (hn : NonDeg τ0)
    (e : (X.obj (m : Nat)).eqv (mp X η τ0) (mp X η' τ0')) :
    (∀ i, i ≤ m → η.f i = η'.f i) ∧ (X.obj (k : Nat)).eqv τ0 τ0' :=
  have key : ∀ i (hi : i ≤ m), (X.obj (k : Nat)).eqv τ0 (mp X (dComp (sec Kc η hs i hi) η') τ0') ∧
      ∀ j, j ≤ k → (dComp (sec Kc η hs i hi) η').f j = j := fun i hi =>
    have e1 : (X.obj (k : Nat)).eqv τ0 (mp X (dComp (sec Kc η hs i hi) η') τ0') :=
      (X.obj _).trans ((X.obj _).symm (sec_pull Kc η hs hi τ0))
        ((X.obj _).trans (mp_eqv X _ e) (mp_comp X _ _ τ0'))
    ⟨e1, strict_id (nondeg_strict Kc hn _ τ0' e1)⟩
  ⟨fun i hi => by
    have h := (key i hi).2 (η.f i) (η.bound i hi)
    show η.f i = η'.f i
    have h' : η'.f (secf Kc η hs i (η.f i)) = η.f i := h
    rw [secf_at] at h'
    exact h'.symm,
   (X.obj _).trans (key 0 (Nat.zero_le m)).1 (mp_idl X _ (key 0 (Nat.zero_le m)).2 τ0')⟩

end IC

end Found

#print axioms Found.IC.sec
#print axioms Found.IC.factor_step
#print axioms Found.IC.strict_id
#print axioms Found.IC.ez_exists
#print axioms Found.IC.nondeg_strict
#print axioms Found.IC.ez_dim
#print axioms Found.IC.ez_uniq
#print axioms Found.IC.dmono
#print axioms Found.IC.pre_lt
#print axioms Found.IC.surj_id
#print axioms Found.IC.surj_comp
#print axioms Found.IC.pre_spec
#print axioms Found.IC.secf_spec
#print axioms Found.IC.secf_at
#print axioms Found.IC.succ_pred_of
#print axioms Found.IC.surj_degen
#print axioms Found.IC.strict_ge
#print axioms Found.IC.strict_dim
#print axioms Found.IC.strict_le_aux
#print axioms Found.IC.nondeg_eqv
#print axioms Found.IC.sec_pull
