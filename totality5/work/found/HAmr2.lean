/-
  T180/T187 line HA → T, part 2. found/HAmr2 — Heyting arithmetic with
  formulas indexed by the type of their realizers (so substitution keeps
  the realizer type by definition), named variables, Kreisel's modified
  realizability in the standard model, the substitution lemma (for terms
  free for the variable), and natural deduction for HA (with the
  equations of 0, S, +, · and the induction rule).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.HAmr1

namespace Found

namespace MR

inductive AT where
  | var : Nat → AT
  | zero : AT
  | succ : AT → AT
  | add : AT → AT → AT
  | mul : AT → AT → AT

def aev (ρ : Nat → Nat) : AT → Nat
  | .var x => ρ x
  | .zero => 0
  | .succ t => aev ρ t + 1
  | .add s t => aev ρ s + aev ρ t
  | .mul s t => aev ρ s * aev ρ t

/-- formulas, indexed by the type of their realizers -/
inductive HF : Ty → Type where
  | eq : AT → AT → HF .nat
  | bot : HF .nat
  | conj {a b} : HF a → HF b → HF (.prod a b)
  | disj {a b} : HF a → HF b → HF (.prod .nat (.prod a b))
  | imp {a b} : HF a → HF b → HF (.arr a b)
  | all {a} : Nat → HF a → HF (.arr .nat a)
  | ex {a} : Nat → HF a → HF (.prod .nat a)

def beq' : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => beq' a b

theorem beq'_true : (a b : Nat) → beq' a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (beq'_true a b h)

theorem beq'_false : (a b : Nat) → beq' a b = false → a ≠ b
  | 0, 0, h, _ => Bool.noConfusion h
  | 0, _ + 1, _, e => Nat.noConfusion e
  | _ + 1, 0, _, e => Nat.noConfusion e
  | a + 1, b + 1, h, e => beq'_false a b h (Nat.succ.inj e)

theorem beq'_self : (a : Nat) → beq' a a = true
  | 0 => rfl
  | a + 1 => beq'_self a

theorem beq'_of_ne (a b : Nat) (h : a ≠ b) : beq' a b = false := by
  cases e : beq' a b with
  | true => exact (h (beq'_true a b e)).elim
  | false => rfl

def upd (ρ : Nat → Nat) (x n : Nat) : Nat → Nat := fun y => cond (beq' y x) n (ρ y)

/-- modified realizability -/
def mr : {a : Ty} → HF a → (Nat → Nat) → den a → Prop
  | _, .eq s t, ρ, _ => aev ρ s = aev ρ t
  | _, .bot, _, _ => False
  | _, .conj A B, ρ, r => mr A ρ r.1 ∧ mr B ρ r.2
  | _, .disj A B, ρ, r => ((show Nat from r.1) = 0 → mr A ρ r.2.1) ∧ ((show Nat from r.1) ≠ 0 → mr B ρ r.2.2)
  | _, .imp A B, ρ, r => ∀ y, mr A ρ y → mr B ρ (r y)
  | _, .all x A, ρ, r => ∀ n, mr A (upd ρ x n) (r n)
  | _, .ex x A, ρ, r => mr A (upd ρ x (show Nat from r.1)) r.2

theorem aev_ext {ρ ρ' : Nat → Nat} (h : ∀ v, ρ v = ρ' v) : (t : AT) → aev ρ t = aev ρ' t
  | .var x => h x
  | .zero => rfl
  | .succ t => congrArg (· + 1) (aev_ext h t)
  | .add s t => by show aev ρ s + aev ρ t = aev ρ' s + aev ρ' t; rw [aev_ext h s, aev_ext h t]
  | .mul s t => by show aev ρ s * aev ρ t = aev ρ' s * aev ρ' t; rw [aev_ext h s, aev_ext h t]

theorem upd_ext {ρ ρ' : Nat → Nat} (h : ∀ v, ρ v = ρ' v) (x n : Nat) : ∀ v, upd ρ x n v = upd ρ' x n v := fun v => by
  show cond (beq' v x) n (ρ v) = cond (beq' v x) n (ρ' v)
  rw [h v]

/-- realizability depends on the environment pointwise -/
theorem mr_ext : {a : Ty} → (A : HF a) → {ρ ρ' : Nat → Nat} → (∀ v, ρ v = ρ' v) → (r : den a) → (mr A ρ r ↔ mr A ρ' r)
  | _, .eq s t, _, _, h, _ => by show aev _ s = aev _ t ↔ aev _ s = aev _ t; rw [aev_ext h s, aev_ext h t]
  | _, .bot, _, _, _, _ => Iff.rfl
  | _, .conj A B, _, _, h, r => ⟨fun ⟨x, y⟩ => ⟨(mr_ext A h _).1 x, (mr_ext B h _).1 y⟩,
      fun ⟨x, y⟩ => ⟨(mr_ext A h _).2 x, (mr_ext B h _).2 y⟩⟩
  | _, .disj A B, _, _, h, r => ⟨fun ⟨x, y⟩ => ⟨fun e => (mr_ext A h _).1 (x e), fun e => (mr_ext B h _).1 (y e)⟩,
      fun ⟨x, y⟩ => ⟨fun e => (mr_ext A h _).2 (x e), fun e => (mr_ext B h _).2 (y e)⟩⟩
  | _, .imp A B, ρ, ρ', h, r => by
    show (∀ y, mr A ρ y → mr B ρ (r y)) ↔ (∀ y, mr A ρ' y → mr B ρ' (r y))
    exact ⟨fun f y hy => (mr_ext B h _).1 (f y ((mr_ext A h _).2 hy)),
      fun f y hy => (mr_ext B h _).2 (f y ((mr_ext A h _).1 hy))⟩
  | _, .all x A, ρ, ρ', h, r => by
    show (∀ n, mr A (upd ρ x n) (r n)) ↔ (∀ n, mr A (upd ρ' x n) (r n))
    exact ⟨fun f n => (mr_ext A (upd_ext h x n) _).1 (f n),
      fun f n => (mr_ext A (upd_ext h x n) _).2 (f n)⟩
  | _, .ex x A, _, _, h, r => ⟨fun f => (mr_ext A (upd_ext h x _) _).1 f, fun f => (mr_ext A (upd_ext h x _) _).2 f⟩

/-! ## free variables and substitution -/

def occT (x : Nat) : AT → Prop
  | .var y => y = x
  | .zero => False
  | .succ t => occT x t
  | .add s t => occT x s ∨ occT x t
  | .mul s t => occT x s ∨ occT x t

/-- x occurs free in A -/
def free (x : Nat) : {a : Ty} → HF a → Prop
  | _, .eq s t => occT x s ∨ occT x t
  | _, .bot => False
  | _, .conj A B => free x A ∨ free x B
  | _, .disj A B => free x A ∨ free x B
  | _, .imp A B => free x A ∨ free x B
  | _, .all y A => y ≠ x ∧ free x A
  | _, .ex y A => y ≠ x ∧ free x A

def substT (x : Nat) (t : AT) : AT → AT
  | .var y => cond (beq' y x) t (.var y)
  | .zero => .zero
  | .succ s => .succ (substT x t s)
  | .add s u => .add (substT x t s) (substT x t u)
  | .mul s u => .mul (substT x t s) (substT x t u)

def subst (x : Nat) (t : AT) : {a : Ty} → HF a → HF a
  | _, .eq s u => .eq (substT x t s) (substT x t u)
  | _, .bot => .bot
  | _, .conj A B => .conj (subst x t A) (subst x t B)
  | _, .disj A B => .disj (subst x t A) (subst x t B)
  | _, .imp A B => .imp (subst x t A) (subst x t B)
  | _, .all y A => cond (beq' y x) (.all y A) (.all y (subst x t A))
  | _, .ex y A => cond (beq' y x) (.ex y A) (.ex y (subst x t A))

/-- t is free for x in A: no free occurrence of x lies under a binder of a variable of t -/
def FreeFor (x : Nat) (t : AT) : {a : Ty} → HF a → Prop
  | _, .eq _ _ => True
  | _, .bot => True
  | _, .conj A B => FreeFor x t A ∧ FreeFor x t B
  | _, .disj A B => FreeFor x t A ∧ FreeFor x t B
  | _, .imp A B => FreeFor x t A ∧ FreeFor x t B
  | _, .all y A => y = x ∨ (¬ occT y t ∧ FreeFor x t A)
  | _, .ex y A => y = x ∨ (¬ occT y t ∧ FreeFor x t A)

theorem aev_subst (ρ : Nat → Nat) (x : Nat) (t : AT) : (s : AT) → aev ρ (substT x t s) = aev (upd ρ x (aev ρ t)) s
  | .var y => by
    show aev ρ (cond (beq' y x) t (.var y)) = cond (beq' y x) (aev ρ t) (ρ y)
    cases beq' y x <;> rfl
  | .zero => rfl
  | .succ s => congrArg (· + 1) (aev_subst ρ x t s)
  | .add s u => by show aev ρ (substT x t s) + aev ρ (substT x t u) = _; rw [aev_subst ρ x t s, aev_subst ρ x t u]; rfl
  | .mul s u => by show aev ρ (substT x t s) * aev ρ (substT x t u) = _; rw [aev_subst ρ x t s, aev_subst ρ x t u]; rfl

theorem aev_upd_notocc (ρ : Nat → Nat) (y n : Nat) : (t : AT) → ¬ occT y t → aev (upd ρ y n) t = aev ρ t
  | .var z, h => by
    show cond (beq' z y) n (ρ z) = ρ z
    rw [beq'_of_ne z y h]
    rfl
  | .zero, _ => rfl
  | .succ t, h => congrArg (· + 1) (aev_upd_notocc ρ y n t h)
  | .add s u, h => by
    show aev _ s + aev _ u = aev ρ s + aev ρ u
    rw [aev_upd_notocc ρ y n s (fun o => h (Or.inl o)), aev_upd_notocc ρ y n u (fun o => h (Or.inr o))]
  | .mul s u, h => by
    show aev _ s * aev _ u = aev ρ s * aev ρ u
    rw [aev_upd_notocc ρ y n s (fun o => h (Or.inl o)), aev_upd_notocc ρ y n u (fun o => h (Or.inr o))]

theorem upd_same (ρ : Nat → Nat) (x a b : Nat) : ∀ v, upd (upd ρ x a) x b v = upd ρ x b v := fun v => by
  show cond (beq' v x) b (cond (beq' v x) a (ρ v)) = cond (beq' v x) b (ρ v)
  cases beq' v x <;> rfl

theorem upd_comm (ρ : Nat → Nat) (x y a b : Nat) (ne : y ≠ x) : ∀ v, upd (upd ρ x a) y b v = upd (upd ρ y b) x a v :=
  fun v => by
    show cond (beq' v y) b (cond (beq' v x) a (ρ v)) = cond (beq' v x) a (cond (beq' v y) b (ρ v))
    cases hy : beq' v y with
    | true =>
      have hx : beq' v x = false := beq'_of_ne v x (fun e => ne ((beq'_true v y hy).symm.trans e))
      rw [hx]
      rfl
    | false => cases beq' v x <;> rfl

/-- the substitution lemma -/
theorem mr_subst (x : Nat) (t : AT) : {a : Ty} → (A : HF a) → FreeFor x t A → (ρ : Nat → Nat) → (r : den a) →
    (mr (subst x t A) ρ r ↔ mr A (upd ρ x (aev ρ t)) r)
  | _, .eq s u, _, ρ, _ => by
    show aev ρ (substT x t s) = aev ρ (substT x t u) ↔ _
    rw [aev_subst, aev_subst]; exact Iff.rfl
  | _, .bot, _, _, _ => Iff.rfl
  | _, .conj A B, ff, ρ, r =>
    have fa : FreeFor x t A := (show FreeFor x t A ∧ FreeFor x t B from ff).1
    have fb : FreeFor x t B := (show FreeFor x t A ∧ FreeFor x t B from ff).2
    ⟨fun ⟨p, q⟩ => ⟨(mr_subst x t A fa ρ _).1 p, (mr_subst x t B fb ρ _).1 q⟩,
      fun ⟨p, q⟩ => ⟨(mr_subst x t A fa ρ _).2 p, (mr_subst x t B fb ρ _).2 q⟩⟩
  | _, .disj A B, ff, ρ, r =>
    have fa : FreeFor x t A := (show FreeFor x t A ∧ FreeFor x t B from ff).1
    have fb : FreeFor x t B := (show FreeFor x t A ∧ FreeFor x t B from ff).2
    ⟨fun ⟨p, q⟩ => ⟨fun e => (mr_subst x t A fa ρ _).1 (p e), fun e => (mr_subst x t B fb ρ _).1 (q e)⟩,
      fun ⟨p, q⟩ => ⟨fun e => (mr_subst x t A fa ρ _).2 (p e), fun e => (mr_subst x t B fb ρ _).2 (q e)⟩⟩
  | _, .imp A B, ff, ρ, r =>
    have fa : FreeFor x t A := (show FreeFor x t A ∧ FreeFor x t B from ff).1
    have fb : FreeFor x t B := (show FreeFor x t A ∧ FreeFor x t B from ff).2
    by
    show (∀ y, mr (subst x t A) ρ y → mr (subst x t B) ρ (r y)) ↔
      (∀ y, mr A (upd ρ x (aev ρ t)) y → mr B (upd ρ x (aev ρ t)) (r y))
    exact ⟨fun f y hy => (mr_subst x t B fb ρ _).1 (f y ((mr_subst x t A fa ρ _).2 hy)),
      fun f y hy => (mr_subst x t B fb ρ _).2 (f y ((mr_subst x t A fa ρ _).1 hy))⟩
  | _, .all y A, ff, ρ, r => by
    cases hb : beq' y x with
    | true =>
      have h := beq'_true y x hb
      subst h
      show mr (cond (beq' y y) (HF.all y A) (HF.all y (subst y t A))) ρ r ↔ _
      rw [beq'_self]
      show (∀ n, mr A (upd ρ y n) (r n)) ↔ (∀ n, mr A (upd (upd ρ y (aev ρ t)) y n) (r n))
      exact ⟨fun f n => (mr_ext A (fun v => (upd_same ρ y _ n v).symm) _).1 (f n),
             fun f n => (mr_ext A (upd_same ρ y _ n) _).1 (f n)⟩
    | false =>
      have h := beq'_false y x hb
      show mr (cond (beq' y x) (HF.all y A) (HF.all y (subst x t A))) ρ r ↔ _
      rw [hb]
      have ff' : ¬ occT y t ∧ FreeFor x t A := ff.elim (fun e => (h e).elim) id
      show (∀ n, mr (subst x t A) (upd ρ y n) (r n)) ↔ (∀ n, mr A (upd (upd ρ x (aev ρ t)) y n) (r n))
      exact ⟨fun f n => by
          have := (mr_subst x t A ff'.2 (upd ρ y n) _).1 (f n)
          rw [aev_upd_notocc ρ y n t ff'.1] at this
          exact (mr_ext A (upd_comm ρ x y _ n h) _).2 this,
        fun f n => by
          have := (mr_ext A (upd_comm ρ x y _ n h) _).1 (f n)
          rw [← aev_upd_notocc ρ y n t ff'.1] at this
          exact (mr_subst x t A ff'.2 (upd ρ y n) _).2 this⟩
  | _, .ex y A, ff, ρ, r => by
    cases hb : beq' y x with
    | true =>
      have h := beq'_true y x hb
      subst h
      show mr (cond (beq' y y) (HF.ex y A) (HF.ex y (subst y t A))) ρ r ↔ _
      rw [beq'_self]
      exact (mr_ext A (fun v => (upd_same ρ y _ r.1 v).symm) _)
    | false =>
      have h := beq'_false y x hb
      show mr (cond (beq' y x) (HF.ex y A) (HF.ex y (subst x t A))) ρ r ↔ _
      rw [hb]
      have ff' : ¬ occT y t ∧ FreeFor x t A := ff.elim (fun e => (h e).elim) id
      exact ⟨fun f => by
          have := (mr_subst x t A ff'.2 (upd ρ y r.1) _).1 f
          rw [aev_upd_notocc ρ y r.1 t ff'.1] at this
          exact (mr_ext A (upd_comm ρ x y _ r.1 h) _).2 this,
        fun f => by
          have := (mr_ext A (upd_comm ρ x y _ r.1 h) _).1 f
          rw [← aev_upd_notocc ρ y r.1 t ff'.1] at this
          exact (mr_subst x t A ff'.2 (upd ρ y r.1) _).2 this⟩

end MR

end Found

#print axioms Found.MR.mr_ext
#print axioms Found.MR.mr_subst
#print axioms Found.MR.beq'_true
#print axioms Found.MR.beq'_false
#print axioms Found.MR.beq'_self
#print axioms Found.MR.beq'_of_ne
#print axioms Found.MR.aev_ext
#print axioms Found.MR.upd_ext
#print axioms Found.MR.aev_subst
#print axioms Found.MR.aev_upd_notocc
#print axioms Found.MR.upd_same
#print axioms Found.MR.upd_comm
