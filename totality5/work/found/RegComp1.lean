/-
  T207/T145 line μ-recursive → register machines, part 1. found/RegComp1 —
  register (counter) machines in structured form: increment, decrement,
  sequencing, and loops `while r ≠ 0 do p`, with big-step semantics on
  stores ℕ → ℕ.  Gadgets with their specifications and frame conditions:
  clearing a register, and copying one register to another through a
  scratch register (the source restored).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace RC

def bq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => bq a b

theorem bq_self : (a : Nat) → bq a a = true
  | 0 => rfl
  | a + 1 => bq_self a

theorem bq_true : (a b : Nat) → bq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (bq_true a b h)

theorem bq_ne (a b : Nat) (h : a ≠ b) : bq a b = false := by
  cases e : bq a b with
  | true => exact (h (bq_true a b e)).elim
  | false => rfl

abbrev Store := Nat → Nat

def upd (s : Store) (r v : Nat) : Store := fun q => cond (bq q r) v (s q)

theorem upd_eq (s : Store) (r v : Nat) : upd s r v r = v := by
  show cond (bq r r) v (s r) = v
  rw [bq_self]
  rfl

theorem upd_ne (s : Store) (r v q : Nat) (h : q ≠ r) : upd s r v q = s q := by
  show cond (bq q r) v (s q) = s q
  rw [bq_ne q r h]
  rfl

inductive Prog where
  | inc : Nat → Prog
  | dec : Nat → Prog
  | seq : Prog → Prog → Prog
  | loop : Nat → Prog → Prog

inductive Run : Prog → Store → Store → Prop where
  | inc {r s} : Run (.inc r) s (upd s r (s r + 1))
  | dec {r s} : Run (.dec r) s (upd s r (s r - 1))
  | seq {p q s t u} : Run p s t → Run q t u → Run (.seq p q) s u
  | loopZ {r p s} : s r = 0 → Run (.loop r p) s s
  | loopS {r p s t u} : s r ≠ 0 → Run p s t → Run (.loop r p) t u → Run (.loop r p) s u

/-! ## clearing -/

def clear (r : Nat) : Prog := .loop r (.dec r)

theorem clear_spec (r : Nat) : (n : Nat) → (s : Store) → s r = n →
    ∃ s', Run (clear r) s s' ∧ s' r = 0 ∧ ∀ q, q ≠ r → s' q = s q
  | 0, s, h => ⟨s, .loopZ h, h, fun _ _ => rfl⟩
  | n + 1, s, h =>
    match clear_spec r n (upd s r (s r - 1)) (by rw [upd_eq, h]; rfl) with
    | ⟨s', hr, h0, hf⟩ => ⟨s', .loopS (fun e => Nat.noConfusion (h.symm.trans e)) .dec hr, h0,
        fun q hq => (hf q hq).trans (upd_ne s r _ q hq)⟩

theorem clear_ex (r : Nat) (s : Store) : ∃ s', Run (clear r) s s' ∧ s' r = 0 ∧ ∀ q, q ≠ r → s' q = s q :=
  clear_spec r (s r) s rfl

/-! ## copying x to y through t -/

def mv3 (x y t : Nat) : Prog := .loop x (.seq (.dec x) (.seq (.inc y) (.inc t)))
def mvBack (x t : Nat) : Prog := .loop t (.seq (.dec t) (.inc x))

/-- the store after one round of mv3 -/
def S3 (s : Store) (x y t : Nat) : Store :=
  upd (upd (upd s x (s x - 1)) y (upd s x (s x - 1) y + 1)) t (upd (upd s x (s x - 1)) y (upd s x (s x - 1) y + 1) t + 1)

theorem S3_x (s : Store) (x y t : Nat) (hxy : x ≠ y) (hxt : x ≠ t) : S3 s x y t x = s x - 1 := by
  unfold S3; rw [upd_ne _ _ _ _ hxt, upd_ne _ _ _ _ hxy, upd_eq]
theorem S3_y (s : Store) (x y t : Nat) (hxy : x ≠ y) (hyt : y ≠ t) : S3 s x y t y = s y + 1 := by
  unfold S3; rw [upd_ne _ _ _ _ hyt, upd_eq, upd_ne _ _ _ _ (fun e => hxy e.symm)]
theorem S3_t (s : Store) (x y t : Nat) (hxt : x ≠ t) (hyt : y ≠ t) : S3 s x y t t = s t + 1 := by
  unfold S3; rw [upd_eq, upd_ne _ _ _ _ (fun e => hyt e.symm), upd_ne _ _ _ _ (fun e => hxt e.symm)]
theorem S3_o (s : Store) (x y t q : Nat) (qx : q ≠ x) (qy : q ≠ y) (qt : q ≠ t) : S3 s x y t q = s q := by
  unfold S3; rw [upd_ne _ _ _ _ qt, upd_ne _ _ _ _ qy, upd_ne _ _ _ _ qx]

theorem mv3_spec (x y t : Nat) (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) : (n : Nat) → (s : Store) → s x = n →
    ∃ s', Run (mv3 x y t) s s' ∧ s' x = 0 ∧ s' y = s y + n ∧ s' t = s t + n ∧
      ∀ q, q ≠ x → q ≠ y → q ≠ t → s' q = s q
  | 0, s, h => ⟨s, .loopZ h, h, rfl, rfl, fun _ _ _ _ => rfl⟩
  | n + 1, s, h => by
    have r1 : Run (.seq (.dec x) (.seq (.inc y) (.inc t))) s (S3 s x y t) := .seq .dec (.seq .inc .inc)
    have e3x : S3 s x y t x = n := by rw [S3_x s x y t hxy hxt, h]; rfl
    match mv3_spec x y t hxy hxt hyt n (S3 s x y t) e3x with
    | ⟨s', hr, h0, hy, ht, hf⟩ =>
      refine ⟨s', .loopS (fun e => Nat.noConfusion (h.symm.trans e)) r1 hr, h0, ?_, ?_, ?_⟩
      · rw [hy, S3_y s x y t hxy hyt, Nat.add_assoc, Nat.add_comm 1 n]
      · rw [ht, S3_t s x y t hxt hyt, Nat.add_assoc, Nat.add_comm 1 n]
      · intro q qx qy qt
        rw [hf q qx qy qt, S3_o s x y t q qx qy qt]

def S2 (s : Store) (x t : Nat) : Store := upd (upd s t (s t - 1)) x (upd s t (s t - 1) x + 1)

theorem S2_t (s : Store) (x t : Nat) (hxt : x ≠ t) : S2 s x t t = s t - 1 := by
  unfold S2; rw [upd_ne _ _ _ _ (fun e => hxt e.symm), upd_eq]
theorem S2_x (s : Store) (x t : Nat) (hxt : x ≠ t) : S2 s x t x = s x + 1 := by
  unfold S2; rw [upd_eq, upd_ne _ _ _ _ hxt]
theorem S2_o (s : Store) (x t q : Nat) (qx : q ≠ x) (qt : q ≠ t) : S2 s x t q = s q := by
  unfold S2; rw [upd_ne _ _ _ _ qx, upd_ne _ _ _ _ qt]

theorem mvBack_spec (x t : Nat) (hxt : x ≠ t) : (n : Nat) → (s : Store) → s t = n →
    ∃ s', Run (mvBack x t) s s' ∧ s' t = 0 ∧ s' x = s x + n ∧ ∀ q, q ≠ x → q ≠ t → s' q = s q
  | 0, s, h => ⟨s, .loopZ h, h, rfl, fun _ _ _ => rfl⟩
  | n + 1, s, h => by
    have r1 : Run (.seq (.dec t) (.inc x)) s (S2 s x t) := .seq .dec .inc
    have e2t : S2 s x t t = n := by rw [S2_t s x t hxt, h]; rfl
    match mvBack_spec x t hxt n (S2 s x t) e2t with
    | ⟨s', hr, h0, hx, hf⟩ =>
      refine ⟨s', .loopS (fun e => Nat.noConfusion (h.symm.trans e)) r1 hr, h0, ?_, ?_⟩
      · rw [hx, S2_x s x t hxt, Nat.add_assoc, Nat.add_comm 1 n]
      · intro q qx qt
        rw [hf q qx qt, S2_o s x t q qx qt]

/-- copy x into y using the scratch register t -/
def copy (x y t : Nat) : Prog := .seq (clear y) (.seq (clear t) (.seq (mv3 x y t) (mvBack x t)))

theorem copy_spec (x y t : Nat) (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) (s : Store) :
    ∃ s', Run (copy x y t) s s' ∧ s' y = s x ∧ s' x = s x ∧ s' t = 0 ∧
      ∀ q, q ≠ y → q ≠ t → s' q = s q := by
  match clear_ex y s with
  | ⟨s1, r1, h1y, f1⟩ => match clear_ex t s1 with
    | ⟨s2, r2, h2t, f2⟩ =>
      have e2x : s2 x = s x := (f2 x hxt).trans (f1 x hxy)
      have e2y : s2 y = 0 := (f2 y hyt).trans h1y
      match mv3_spec x y t hxy hxt hyt (s2 x) s2 rfl with
      | ⟨s3, r3, h3x, h3y, h3t, f3⟩ => match mvBack_spec x t hxt (s3 t) s3 rfl with
        | ⟨s4, r4, h4t, h4x, f4⟩ =>
          refine ⟨s4, .seq r1 (.seq r2 (.seq r3 r4)), ?_, ?_, h4t, ?_⟩
          · rw [f4 y (fun e => hxy e.symm) hyt, h3y, e2y, Nat.zero_add, e2x]
          · rw [h4x, h3x, h3t, h2t, Nat.zero_add, Nat.zero_add, e2x]
          · intro q qy qt
            cases Nat.decEq q x with
            | isTrue e =>
              subst e
              rw [h4x, h3x, h3t, h2t, Nat.zero_add, Nat.zero_add, e2x]
            | isFalse qx =>
              rw [f4 q qx qt, f3 q qx qy qt, f2 q qt, f1 q qy]

end RC

end Found

#print axioms Found.RC.clear_spec
#print axioms Found.RC.mv3_spec
#print axioms Found.RC.mvBack_spec
#print axioms Found.RC.copy_spec
#print axioms Found.RC.bq_self
#print axioms Found.RC.bq_true
#print axioms Found.RC.bq_ne
#print axioms Found.RC.upd_eq
#print axioms Found.RC.upd_ne
#print axioms Found.RC.clear_ex
#print axioms Found.RC.S3_x
#print axioms Found.RC.S3_y
#print axioms Found.RC.S3_t
#print axioms Found.RC.S3_o
#print axioms Found.RC.S2_t
#print axioms Found.RC.S2_x
#print axioms Found.RC.S2_o
