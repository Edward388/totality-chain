/-
  lib/LinNorm.lean — T41 cycle 309: a reflective normaliser for LINEAR Nat identities with numeric coefficients
  (Σ cᵢ·xᵢ + c₀, products only by numerals), axiom-free. Unlike NatNorm (numeral n = n monomials) the coefficients
  are kept as Nat numbers, so identities like 8·(34k + 2r + 33 + 1) = 272k + 16r + 272 check in one rfl.
    LE        expressions: var i, lit c, add, smul c e
    nf        coefficient vector (constant first), as a function Nat → Nat on indices < len
    sound     nf a = nf b (checked on indices < n, as a Bool) ⇒ eval a = eval b
-/
import lib.NatNorm

namespace LinNorm

inductive LE where
  | var : Nat → LE
  | lit : Nat → LE
  | add : LE → LE → LE
  | smul : Nat → LE → LE

def eval (l : List Nat) : LE → Nat
  | .var i => NatNorm.get l i
  | .lit c => c
  | .add a b => eval l a + eval l b
  | .smul c e => c * eval l e

/-- coefficient of index j (0 = constant, i + 1 = variable i) -/
def co : LE → Nat → Nat
  | .var i, j => if Nat.beq j (i + 1) then 1 else 0
  | .lit c, j => if Nat.beq j 0 then c else 0
  | .add a b, j => co a j + co b j
  | .smul c e, j => c * co e j

/-- Σ_{j < n} co e (j+1) · x_j + co e 0 -/
def lin (l : List Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => lin l f n + f (n + 1) * NatNorm.get l n

theorem lin_add (l : List Nat) (f g : Nat → Nat) : ∀ n, lin l (fun j => f j + g j) n = lin l f n + lin l g n
  | 0 => rfl
  | n + 1 => by
    show lin l (fun j => f j + g j) n + (f (n + 1) + g (n + 1)) * NatNorm.get l n = _
    rw [lin_add l f g n]
    show lin l f n + lin l g n + (f (n + 1) + g (n + 1)) * NatNorm.get l n
      = lin l f n + f (n + 1) * NatNorm.get l n + (lin l g n + g (n + 1) * NatNorm.get l n)
    exact NatNorm.sound [lin l f n, lin l g n, f (n + 1), g (n + 1), NatNorm.get l n]
      (.add (.add (.var 0) (.var 1)) (.mul (.add (.var 2) (.var 3)) (.var 4)))
      (.add (.add (.var 0) (.mul (.var 2) (.var 4))) (.add (.var 1) (.mul (.var 3) (.var 4)))) rfl

theorem lin_smul (l : List Nat) (c : Nat) (f : Nat → Nat) : ∀ n, lin l (fun j => c * f j) n = c * lin l f n
  | 0 => rfl
  | n + 1 => by
    show lin l (fun j => c * f j) n + c * f (n + 1) * NatNorm.get l n = c * (lin l f n + f (n + 1) * NatNorm.get l n)
    rw [lin_smul l c f n, Nat.left_distrib, NatNorm.mul_assoc']

theorem lin_zero (l : List Nat) : ∀ n, lin l (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by show lin l (fun _ => 0) n + 0 * NatNorm.get l n = 0; rw [lin_zero l n, Nat.zero_mul]

theorem beq_self' : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self' n

theorem lin_unit (l : List Nat) (i : Nat) : ∀ n, i < n → lin l (fun j => if Nat.beq j (i + 1) then 1 else 0) n = NatNorm.get l i
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    show lin l (fun j => if Nat.beq j (i + 1) then 1 else 0) n + (if Nat.beq (n + 1) (i + 1) then 1 else 0) * NatNorm.get l n
      = NatNorm.get l i
    cases Nat.lt_or_ge i n with
    | inl hi =>
      have hne : Nat.beq (n + 1) (i + 1) = false := by
        cases e : Nat.beq (n + 1) (i + 1) with
        | false => rfl
        | true =>
          have := Nat.succ.inj (Nat.eq_of_beq_eq_true e)
          rw [this] at hi; exact absurd hi (Nat.lt_irrefl _)
      rw [lin_unit l i n hi, hne]; show NatNorm.get l i + 0 * _ = _; rw [Nat.zero_mul, Nat.add_zero]
    | inr ge =>
      have ei : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) ge
      have hz : lin l (fun j => if Nat.beq j (i + 1) then 1 else 0) n = 0 := by
        have : ∀ m, m ≤ n → lin l (fun j => if Nat.beq j (i + 1) then 1 else 0) m = 0 := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ih =>
            intro hm
            show lin l _ m + (if Nat.beq (m + 1) (i + 1) then 1 else 0) * NatNorm.get l m = 0
            have hne : Nat.beq (m + 1) (i + 1) = false := by
              cases e : Nat.beq (m + 1) (i + 1) with
              | false => rfl
              | true =>
                have := Nat.succ.inj (Nat.eq_of_beq_eq_true e)
                rw [ei] at this
                rw [this] at hm; exact absurd hm (Nat.not_succ_le_self n)
            rw [ih (Nat.le_of_succ_le hm), hne]; show 0 + 0 * _ = 0; rw [Nat.zero_mul]
        exact this n (Nat.le_refl n)
      rw [hz, ← ei]
      have : Nat.beq (i + 1) (i + 1) = true := beq_self' (i + 1)
      rw [this]; show 0 + 1 * NatNorm.get l i = NatNorm.get l i; rw [Nat.one_mul, Nat.zero_add]

/-- all variable indices of e are < n -/
def vb : LE → Nat → Bool
  | .var i, n => Nat.blt i n
  | .lit _, _ => true
  | .add a b, n => vb a n && vb b n
  | .smul _ e, n => vb e n

theorem eval_lin (l : List Nat) (n : Nat) : ∀ e, vb e n = true → eval l e = lin l (co e) n
  | .var i, h => (lin_unit l i n (Nat.le_of_ble_eq_true h)).symm
  | .lit c, _ => by
    show c = lin l (fun j => if Nat.beq j 0 then c else 0) n
    have : ∀ m, lin l (fun j => if Nat.beq j 0 then c else 0) m = c := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => show lin l _ m + 0 * _ = c; rw [ih, Nat.zero_mul, Nat.add_zero]
    rw [this]
  | .add a b, h => by
    have h' : (vb a n && vb b n) = true := h
    cases ha : vb a n <;> cases hb : vb b n <;> rw [ha, hb] at h'
    · exact Bool.noConfusion h'
    · exact Bool.noConfusion h'
    · exact Bool.noConfusion h'
    · show eval l a + eval l b = lin l (fun j => co a j + co b j) n
      rw [lin_add, eval_lin l n a ha, eval_lin l n b hb]
  | .smul c e, h => by
    show c * eval l e = lin l (fun j => c * co e j) n
    rw [lin_smul, eval_lin l n e h]

def eqUpTo (f g : Nat → Nat) : Nat → Bool
  | 0 => Nat.beq (f 0) (g 0)
  | n + 1 => eqUpTo f g n && Nat.beq (f (n + 1)) (g (n + 1))

theorem lin_congr (l : List Nat) (f g : Nat → Nat) : ∀ n, eqUpTo f g n = true → lin l f n = lin l g n
  | 0, h => Nat.eq_of_beq_eq_true h
  | n + 1, h => by
    have h' : (eqUpTo f g n && Nat.beq (f (n + 1)) (g (n + 1))) = true := h
    cases a : eqUpTo f g n <;> cases b : Nat.beq (f (n + 1)) (g (n + 1)) <;> rw [a, b] at h'
    · exact Bool.noConfusion h'
    · exact Bool.noConfusion h'
    · exact Bool.noConfusion h'
    · show lin l f n + f (n + 1) * _ = lin l g n + g (n + 1) * _
      rw [lin_congr l f g n a, Nat.eq_of_beq_eq_true b]

/-- **Soundness.** -/
theorem sound (l : List Nat) (n : Nat) (a b : LE) (h : (vb a n && vb b n && eqUpTo (co a) (co b) n) = true) :
    eval l a = eval l b := by
  cases ha : vb a n <;> cases hb : vb b n <;> cases hc : eqUpTo (co a) (co b) n <;> rw [ha, hb, hc] at h <;>
    first | exact Bool.noConfusion h | rw [eval_lin l n a ha, eval_lin l n b hb, lin_congr l _ _ n hc]

example (k r : Nat) : 8 * (34 * k + 2 * r + 33 + 1) = 272 * k + 16 * r + 272 :=
  sound [k, r] 2 (.smul 8 (.add (.add (.add (.smul 34 (.var 0)) (.smul 2 (.var 1))) (.lit 33)) (.lit 1)))
    (.add (.add (.smul 272 (.var 0)) (.smul 16 (.var 1))) (.lit 272)) rfl

end LinNorm

#print axioms LinNorm.sound
