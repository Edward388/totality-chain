/-
  T180/T187 line HA → T, part 4. found/HAmr4 — natural deduction for
  Heyting arithmetic (named variables with eigenvariable and free-for side
  conditions, equality with Leibniz substitution, the equations of 0, S,
  +, · and the induction rule) and the soundness of modified
  realizability: every HA-derivable sequent Γ ⊢ A has a realizer that is a
  closed term of Gödel's T (taking the environment and realizers of Γ) —
  Kreisel's interpretation of HA in T.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.HAmr3

namespace Found

namespace MR

structure Hy where
  ty : Ty
  f : HF ty

def H : List Hy → Ty
  | [] => .nat
  | h :: Γ => .prod h.ty (H Γ)

def mrH : (Γ : List Hy) → (Nat → Nat) → den (H Γ) → Prop
  | [], _, _ => True
  | h :: Γ, ρ, r => mr h.f ρ r.1 ∧ mrH Γ ρ r.2

def NFC (x : Nat) (Γ : List Hy) : Prop := ∀ h, h ∈ Γ → ¬ free x h.f

theorem mr_notfree (x n : Nat) : {a : Ty} → (A : HF a) → ¬ free x A → (ρ : Nat → Nat) → (r : den a) →
    (mr A (upd ρ x n) r ↔ mr A ρ r)
  | _, .eq s t, h, ρ, _ => by
    show aev _ s = aev _ t ↔ aev ρ s = aev ρ t
    rw [aev_upd_notocc ρ x n s (fun o => h (Or.inl o)), aev_upd_notocc ρ x n t (fun o => h (Or.inr o))]
  | _, .bot, _, _, _ => Iff.rfl
  | _, .conj A B, h, ρ, _ => ⟨fun ⟨p, q⟩ => ⟨(mr_notfree x n A (fun o => h (Or.inl o)) ρ _).1 p, (mr_notfree x n B (fun o => h (Or.inr o)) ρ _).1 q⟩,
      fun ⟨p, q⟩ => ⟨(mr_notfree x n A (fun o => h (Or.inl o)) ρ _).2 p, (mr_notfree x n B (fun o => h (Or.inr o)) ρ _).2 q⟩⟩
  | _, .disj A B, h, ρ, _ => ⟨fun ⟨p, q⟩ => ⟨fun e => (mr_notfree x n A (fun o => h (Or.inl o)) ρ _).1 (p e), fun e => (mr_notfree x n B (fun o => h (Or.inr o)) ρ _).1 (q e)⟩,
      fun ⟨p, q⟩ => ⟨fun e => (mr_notfree x n A (fun o => h (Or.inl o)) ρ _).2 (p e), fun e => (mr_notfree x n B (fun o => h (Or.inr o)) ρ _).2 (q e)⟩⟩
  | _, .imp A B, h, ρ, r => by
    show (∀ y, mr A _ y → mr B _ (r y)) ↔ (∀ y, mr A ρ y → mr B ρ (r y))
    exact ⟨fun f y hy => (mr_notfree x n B (fun o => h (Or.inr o)) ρ _).1 (f y ((mr_notfree x n A (fun o => h (Or.inl o)) ρ _).2 hy)),
      fun f y hy => (mr_notfree x n B (fun o => h (Or.inr o)) ρ _).2 (f y ((mr_notfree x n A (fun o => h (Or.inl o)) ρ _).1 hy))⟩
  | _, .all y A, h, ρ, r => by
    show (∀ m, mr A (upd (upd ρ x n) y m) (r m)) ↔ (∀ m, mr A (upd ρ y m) (r m))
    cases hb : beq' y x with
    | true =>
      have e := beq'_true y x hb
      subst e
      exact ⟨fun f m => (mr_ext A (upd_same ρ y n m) _).1 (f m), fun f m => (mr_ext A (upd_same ρ y n m) _).2 (f m)⟩
    | false =>
      have ne := beq'_false y x hb
      have nf : ¬ free x A := fun fa => h ⟨ne, fa⟩
      exact ⟨fun f m => (mr_notfree x n A nf (upd ρ y m) _).1 ((mr_ext A (upd_comm ρ x y n m ne) _).1 (f m)),
        fun f m => (mr_ext A (upd_comm ρ x y n m ne) _).2 ((mr_notfree x n A nf (upd ρ y m) _).2 (f m))⟩
  | _, .ex y A, h, ρ, r => by
    show mr A (upd (upd ρ x n) y r.1) r.2 ↔ mr A (upd ρ y r.1) r.2
    cases hb : beq' y x with
    | true =>
      have e := beq'_true y x hb
      subst e
      exact mr_ext A (upd_same ρ y n r.1) _
    | false =>
      have ne := beq'_false y x hb
      have nf : ¬ free x A := fun fa => h ⟨ne, fa⟩
      exact ⟨fun f => (mr_notfree x n A nf (upd ρ y r.1) _).1 ((mr_ext A (upd_comm ρ x y n r.1 ne) _).1 f),
        fun f => (mr_ext A (upd_comm ρ x y n r.1 ne) _).2 ((mr_notfree x n A nf (upd ρ y r.1) _).2 f)⟩

theorem mrH_notfree (x n : Nat) : (Γ : List Hy) → NFC x Γ → (ρ : Nat → Nat) → (r : den (H Γ)) →
    mrH Γ ρ r → mrH Γ (upd ρ x n) r
  | [], _, _, _, _ => trivial
  | h :: Γ, nf, ρ, _, ⟨p, q⟩ => ⟨(mr_notfree x n h.f (nf h (.head _)) ρ _).2 p,
      mrH_notfree x n Γ (fun k m => nf k (.tail _ m)) ρ _ q⟩

theorem mrH_ext : (Γ : List Hy) → {ρ ρ' : Nat → Nat} → (∀ v, ρ v = ρ' v) → (r : den (H Γ)) → mrH Γ ρ r → mrH Γ ρ' r
  | [], _, _, _, _, _ => trivial
  | h :: Γ, _, _, e, _, ⟨p, q⟩ => ⟨(mr_ext h.f e _).1 p, mrH_ext Γ e _ q⟩

/-! ## natural deduction for HA -/

inductive Pf : List Hy → {a : Ty} → HF a → Prop where
  | hyp {Γ a} {A : HF a} : (⟨a, A⟩ : Hy) ∈ Γ → Pf Γ A
  | botE {Γ a} {A : HF a} : Pf Γ .bot → Pf Γ A
  | conjI {Γ a b} {A : HF a} {B : HF b} : Pf Γ A → Pf Γ B → Pf Γ (.conj A B)
  | conjL {Γ a b} {A : HF a} {B : HF b} : Pf Γ (.conj A B) → Pf Γ A
  | conjR {Γ a b} {A : HF a} {B : HF b} : Pf Γ (.conj A B) → Pf Γ B
  | disjL {Γ a b} {A : HF a} {B : HF b} : Pf Γ A → Pf Γ (.disj A B)
  | disjR {Γ a b} {A : HF a} {B : HF b} : Pf Γ B → Pf Γ (.disj A B)
  | disjE {Γ a b d} {A : HF a} {B : HF b} {C : HF d} :
      Pf Γ (.disj A B) → Pf (⟨a, A⟩ :: Γ) C → Pf (⟨b, B⟩ :: Γ) C → Pf Γ C
  | impI {Γ a b} {A : HF a} {B : HF b} : Pf (⟨a, A⟩ :: Γ) B → Pf Γ (.imp A B)
  | impE {Γ a b} {A : HF a} {B : HF b} : Pf Γ (.imp A B) → Pf Γ A → Pf Γ B
  | allI {Γ a} {A : HF a} (x : Nat) : NFC x Γ → Pf Γ A → Pf Γ (.all x A)
  | allE {Γ a} {A : HF a} (x : Nat) (t : AT) : FreeFor x t A → Pf Γ (.all x A) → Pf Γ (subst x t A)
  | exI {Γ a} {A : HF a} (x : Nat) (t : AT) : FreeFor x t A → Pf Γ (subst x t A) → Pf Γ (.ex x A)
  | exE {Γ a d} {A : HF a} {C : HF d} (x : Nat) : NFC x Γ → ¬ free x C →
      Pf Γ (.ex x A) → Pf (⟨a, A⟩ :: Γ) C → Pf Γ C
  | refl {Γ} (t : AT) : Pf Γ (.eq t t)
  | leib {Γ a} {A : HF a} (x : Nat) (s t : AT) : FreeFor x s A → FreeFor x t A →
      Pf Γ (.eq s t) → Pf Γ (subst x s A) → Pf Γ (subst x t A)
  | sne {Γ} (s : AT) : Pf Γ (.imp (.eq (.succ s) .zero) .bot)
  | sinj {Γ} (s t : AT) : Pf Γ (.imp (.eq (.succ s) (.succ t)) (.eq s t))
  | add0 {Γ} (s : AT) : Pf Γ (.eq (.add s .zero) s)
  | addS {Γ} (s t : AT) : Pf Γ (.eq (.add s (.succ t)) (.succ (.add s t)))
  | mul0 {Γ} (s : AT) : Pf Γ (.eq (.mul s .zero) .zero)
  | mulS {Γ} (s t : AT) : Pf Γ (.eq (.mul s (.succ t)) (.add (.mul s t) s))
  | ind {Γ a} {A : HF a} (x : Nat) : FreeFor x .zero A → FreeFor x (.succ (.var x)) A →
      Pf Γ (subst x .zero A) → Pf Γ (.all x (.imp A (subst x (.succ (.var x)) A))) → Pf Γ (.all x A)

/-! ## soundness of modified realizability -/

theorem proj {a : Ty} {A : HF a} : {Γ : List Hy} → (⟨a, A⟩ : Hy) ∈ Γ →
    ∃ t : CT (.arr (H Γ) a), ∀ ρ h, mrH Γ ρ h → mr A ρ (ev t h) := by
  intro Γ m
  induction m with
  | head => exact ⟨.fst, fun _ _ hh => hh.1⟩
  | tail _ _ ih =>
    match ih with
    | ⟨t, ht⟩ => exact ⟨lam1 (ap (c t) (ap (c .snd) v0)), fun ρ h hh => by
        rw [lam1_spec]
        exact ht ρ h.2 hh.2⟩

/-- the realizer type of a sequent: environment → realizers of Γ → realizer of A -/
abbrev RT (Γ : List Hy) (a : Ty) : Ty := .arr (.arr .nat .nat) (.arr (H Γ) a)

def Realized (Γ : List Hy) {a : Ty} (A : HF a) : Prop :=
  ∃ R : CT (RT Γ a), ∀ ρ h, mrH Γ ρ h → mr A ρ (ev R ρ h)

/-- soundness: every derivable sequent has a closed T-term as modified realizer -/
theorem sound {Γ : List Hy} {a : Ty} {A : HF a} (d : Pf Γ A) : Realized Γ A := by
  induction d with
  | hyp m =>
    match proj m with
    | ⟨t, ht⟩ => exact ⟨mk2 (ap (c t) v0), fun ρ h hh => by rw [mk2_spec]; exact ht ρ h hh⟩
  | @botE Γ a A _ ih =>
    match ih with
    | ⟨R, hR⟩ => exact ⟨mk2 (c (dflt a)), fun ρ h hh => (hR ρ h hh).elim⟩
  | conjI _ _ ih1 ih2 =>
    match ih1, ih2 with
    | ⟨R1, h1⟩, ⟨R2, h2⟩ => exact ⟨mk2 (ap (ap (c .pair) (ap (ap (c R1) v1) v0)) (ap (ap (c R2) v1) v0)),
        fun ρ h hh => by rw [mk2_spec]; exact ⟨h1 ρ h hh, h2 ρ h hh⟩⟩
  | conjL _ ih =>
    match ih with
    | ⟨R, hR⟩ => exact ⟨mk2 (ap (c .fst) (ap (ap (c R) v1) v0)), fun ρ h hh => by rw [mk2_spec]; exact (hR ρ h hh).1⟩
  | conjR _ ih =>
    match ih with
    | ⟨R, hR⟩ => exact ⟨mk2 (ap (c .snd) (ap (ap (c R) v1) v0)), fun ρ h hh => by rw [mk2_spec]; exact (hR ρ h hh).2⟩
  | @disjL Γ a b A B _ ih =>
    match ih with
    | ⟨R, hR⟩ => exact ⟨mk2 (ap (ap (c .pair) (c .zero)) (ap (ap (c .pair) (ap (ap (c R) v1) v0)) (c (dflt b)))),
        fun ρ h hh => by rw [mk2_spec]; exact ⟨fun _ => hR ρ h hh, fun e => (e rfl).elim⟩⟩
  | @disjR Γ a b A B _ ih =>
    match ih with
    | ⟨R, hR⟩ => exact ⟨mk2 (ap (ap (c .pair) (c (num 1))) (ap (ap (c .pair) (c (dflt a))) (ap (ap (c R) v1) v0))),
        fun ρ h hh => by
          rw [mk2_spec]
          refine ⟨fun e => ?_, fun _ => hR ρ h hh⟩
          have e' : (1 : Nat) = 0 := (num_spec 1).symm.trans e
          exact Nat.noConfusion e'⟩
  | @disjE Γ a b d A B C _ _ _ ih0 ih1 ih2 =>
    match ih0, ih1, ih2 with
    | ⟨R0, h0⟩, ⟨R1, h1⟩, ⟨R2, h2⟩ =>
      let D : OT [H Γ, .arr .nat .nat] (.prod .nat (.prod a b)) := ap (ap (c R0) v1) v0
      refine ⟨mk2 (ap (ap (ap (c (condT d)) (ap (c .fst) D))
        (ap (ap (c R1) v1) (ap (ap (c .pair) (ap (c .fst) (ap (c .snd) D))) v0)))
        (ap (ap (c R2) v1) (ap (ap (c .pair) (ap (c .snd) (ap (c .snd) D))) v0))), fun ρ h hh => ?_⟩
      rw [mk2_spec]
      have hd := h0 ρ h hh
      show mr C ρ (ev (condT d) (ev R0 ρ h).1 (ev R1 ρ ((ev R0 ρ h).2.1, h)) (ev R2 ρ ((ev R0 ρ h).2.2, h)))
      match hk : (ev R0 ρ h).1 with
      | 0 =>
        rw [cond_zero]
        exact h1 ρ _ ⟨hd.1 hk, hh⟩
      | k + 1 =>
        rw [cond_succ]
        exact h2 ρ _ ⟨hd.2 (fun e => Nat.noConfusion (hk.symm.trans e)), hh⟩
  | @impI Γ a b A B _ ih =>
    match ih with
    | ⟨R, hR⟩ => exact ⟨mk2 (abs (ap (ap (c R) v2) (ap (ap (c .pair) v0) v1))), fun ρ h hh => by
        rw [mk2_spec]
        intro y hy
        rw [abs_spec]
        exact hR ρ (y, h) ⟨hy, hh⟩⟩
  | impE _ _ ih1 ih2 =>
    match ih1, ih2 with
    | ⟨R1, h1⟩, ⟨R2, h2⟩ => exact ⟨mk2 (ap (ap (ap (c R1) v1) v0) (ap (ap (c R2) v1) v0)),
        fun ρ h hh => by rw [mk2_spec]; exact h1 ρ h hh _ (h2 ρ h hh)⟩
  | @allI Γ a A x nf _ ih =>
    match ih with
    | ⟨R, hR⟩ => exact ⟨mk2 (abs (ap (ap (c R) (ap (ap (c (updT x)) v2) v0)) v1)), fun ρ h hh => by
        rw [mk2_spec]
        intro n
        rw [abs_spec]
        have e : ∀ v, ev (updT x) ρ n v = upd ρ x n v := updT_spec x ρ n
        have hh' : mrH Γ (ev (updT x) ρ n) h :=
          mrH_ext Γ (fun v => (e v).symm) h (mrH_notfree x n Γ nf ρ h hh)
        exact (mr_ext A e _).1 (hR _ h hh')⟩
  | @allE Γ a A x t ff _ ih =>
    match ih with
    | ⟨R, hR⟩ => exact ⟨mk2 (ap (ap (ap (c R) v1) v0) (ap (c (tT t)) v1)), fun ρ h hh => by
        rw [mk2_spec]
        show mr (subst x t A) ρ (ev R ρ h (ev (tT t) ρ))
        rw [tT_spec]
        exact (mr_subst x t A ff ρ _).2 (hR ρ h hh (aev ρ t))⟩
  | @exI Γ a A x t ff _ ih =>
    match ih with
    | ⟨R, hR⟩ => exact ⟨mk2 (ap (ap (c .pair) (ap (c (tT t)) v1)) (ap (ap (c R) v1) v0)), fun ρ h hh => by
        rw [mk2_spec]
        show mr A (upd ρ x (ev (tT t) ρ)) (ev R ρ h)
        rw [tT_spec]
        exact (mr_subst x t A ff ρ _).1 (hR ρ h hh)⟩
  | @exE Γ a d A C x nf nfc _ _ ih0 ih1 =>
    match ih0, ih1 with
    | ⟨R0, h0⟩, ⟨R1, h1⟩ =>
      let D : OT [H Γ, .arr .nat .nat] (.prod .nat a) := ap (ap (c R0) v1) v0
      refine ⟨mk2 (ap (ap (c R1) (ap (ap (c (updT x)) v1) (ap (c .fst) D))) (ap (ap (c .pair) (ap (c .snd) D)) v0)),
        fun ρ h hh => ?_⟩
      rw [mk2_spec]
      show mr C ρ (ev R1 (ev (updT x) ρ (ev R0 ρ h).1) ((ev R0 ρ h).2, h))
      have e : ∀ v, ev (updT x) ρ (ev R0 ρ h).1 v = upd ρ x (ev R0 ρ h).1 v := updT_spec x ρ _
      have hA : mr A (ev (updT x) ρ (ev R0 ρ h).1) (ev R0 ρ h).2 := (mr_ext A e _).2 (h0 ρ h hh)
      have hΓ : mrH Γ (ev (updT x) ρ (ev R0 ρ h).1) h :=
        mrH_ext Γ (fun v => (e v).symm) h (mrH_notfree x _ Γ nf ρ h hh)
      exact (mr_notfree x _ C nfc ρ _).1 ((mr_ext C e _).1 (h1 _ _ ⟨hA, hΓ⟩))
  | refl t => exact ⟨mk2 (c .zero), fun _ _ _ => rfl⟩
  | @leib Γ a A x s t fs ft _ _ ih1 ih2 =>
    match ih1, ih2 with
    | ⟨R1, h1⟩, ⟨R2, h2⟩ => exact ⟨R2, fun ρ h hh => by
        have e : aev ρ s = aev ρ t := h1 ρ h hh
        have p := (mr_subst x s A fs ρ _).1 (h2 ρ h hh)
        rw [e] at p
        exact (mr_subst x t A ft ρ _).2 p⟩
  | sne s => exact ⟨mk2 (c (dflt _)), fun ρ h _ => fun _ e => Nat.noConfusion e⟩
  | sinj s t => exact ⟨mk2 (c (dflt _)), fun ρ h _ => fun _ e => Nat.succ.inj e⟩
  | add0 s => exact ⟨mk2 (c .zero), fun _ _ _ => rfl⟩
  | addS s t => exact ⟨mk2 (c .zero), fun _ _ _ => rfl⟩
  | mul0 s => exact ⟨mk2 (c .zero), fun _ _ _ => rfl⟩
  | mulS s t => exact ⟨mk2 (c .zero), fun _ _ _ => rfl⟩
  | @ind Γ a A x f0 fs _ _ ih0 ihs =>
    match ih0, ihs with
    | ⟨R0, h0⟩, ⟨Rs, hs⟩ =>
      refine ⟨mk2 (abs (ap (ap (ap (c .R) (ap (ap (c R0) v2) v1)) (ap (ap (c Rs) v2) v1)) v0)), fun ρ h hh => ?_⟩
      rw [mk2_spec]
      intro n
      rw [abs_spec]
      show mr A (upd ρ x n) (recN (ev R0 ρ h) (ev Rs ρ h) n)
      induction n with
      | zero => exact (mr_subst x .zero A f0 ρ _).1 (h0 ρ h hh)
      | succ k ihk =>
        have step := hs ρ h hh k _ ihk
        have p := (mr_subst x (.succ (.var x)) A fs (upd ρ x k) _).1 step
        have ek : aev (upd ρ x k) (.succ (.var x)) = k + 1 := by
          show cond (beq' x x) k (ρ x) + 1 = k + 1
          rw [beq'_self]
          rfl
        rw [ek] at p
        exact (mr_ext A (upd_same ρ x k (k + 1)) _).1 p

/-- closed formulas proved in HA are realized by closed T-terms (environment irrelevant) -/
theorem interpret {a : Ty} {A : HF a} (d : Pf [] A) :
    ∃ R : CT (RT [] a), ∀ ρ, mr A ρ (ev R ρ (show den (H []) from (0 : Nat))) :=
  match sound d with
  | ⟨R, hR⟩ => ⟨R, fun ρ => hR ρ (show den (H []) from (0 : Nat)) trivial⟩

end MR

end Found

#print axioms Found.MR.mr_notfree
#print axioms Found.MR.mrH_notfree
#print axioms Found.MR.proj
#print axioms Found.MR.sound
#print axioms Found.MR.interpret
#print axioms Found.MR.mrH_ext
