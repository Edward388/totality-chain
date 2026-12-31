/-
  T124 (a). found/Ordinal — ordinal notations below ε₀ in Cantor normal form:
  oadd a n b = ω^a · (n+1) + b.
  * a decidable comparison cmp (three-valued, structural), lt x y := cmp x y = lt;
  * normal forms NF (exponents strictly decreasing);
  * well-foundedness: every normal form is accessible for the order restricted
    to normal forms (outer induction on the leading exponent, then on the
    coefficient, then on the tail).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Ord

inductive ON where
  | zero : ON
  | oadd : ON → Nat → ON → ON

inductive C3 where
  | lt : C3
  | eq : C3
  | gt : C3

def cmpN : Nat → Nat → C3
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | a + 1, b + 1 => cmpN a b

def cmp : ON → ON → C3
  | .zero, .zero => .eq
  | .zero, .oadd _ _ _ => .lt
  | .oadd _ _ _, .zero => .gt
  | .oadd a n b, .oadd a' n' b' => match cmp a a' with
    | .lt => .lt
    | .gt => .gt
    | .eq => match cmpN n n' with
      | .lt => .lt
      | .gt => .gt
      | .eq => cmp b b'

def Lt (x y : ON) : Prop := cmp x y = .lt

theorem cmpN_eq : (a b : Nat) → cmpN a b = .eq → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => C3.noConfusion h
  | _ + 1, 0, h => C3.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (cmpN_eq a b h)

theorem cmpN_lt : (a b : Nat) → cmpN a b = .lt → a < b
  | 0, 0, h => C3.noConfusion h
  | 0, _ + 1, _ => Nat.succ_pos _
  | _ + 1, 0, h => C3.noConfusion h
  | a + 1, b + 1, h => Nat.succ_lt_succ (cmpN_lt a b h)

theorem cmpN_refl : (a : Nat) → cmpN a a = .eq
  | 0 => rfl
  | a + 1 => cmpN_refl a

theorem cmp_refl : (x : ON) → cmp x x = .eq
  | .zero => rfl
  | .oadd a n b => by
    show (match cmp a a with
      | .lt => .lt | .gt => .gt
      | .eq => match cmpN n n with | .lt => .lt | .gt => .gt | .eq => cmp b b) = C3.eq
    rw [cmp_refl a, cmpN_refl n, cmp_refl b]

theorem cmp_eq : (x y : ON) → cmp x y = .eq → x = y
  | .zero, .zero, _ => rfl
  | .zero, .oadd _ _ _, h => C3.noConfusion h
  | .oadd _ _ _, .zero, h => C3.noConfusion h
  | .oadd a n b, .oadd a' n' b', h => by
    revert h
    show (match cmp a a' with
      | .lt => .lt | .gt => .gt
      | .eq => match cmpN n n' with | .lt => .lt | .gt => .gt | .eq => cmp b b') = C3.eq → _
    cases ha : cmp a a' with
    | lt => exact fun h => C3.noConfusion h
    | gt => exact fun h => C3.noConfusion h
    | eq =>
      cases hn : cmpN n n' with
      | lt => exact fun h => C3.noConfusion h
      | gt => exact fun h => C3.noConfusion h
      | eq =>
        intro hb
        rw [cmp_eq a a' ha, cmpN_eq n n' hn, cmp_eq b b' hb]

theorem lt_irrefl (x : ON) : ¬ Lt x x := fun h => by
  unfold Lt at h
  rw [cmp_refl] at h
  exact C3.noConfusion h

/-! ## normal forms -/

/-- b is below ω^a -/
def Below (b a : ON) : Prop := match b with
  | .zero => True
  | .oadd a1 _ _ => Lt a1 a

def NF : ON → Prop
  | .zero => True
  | .oadd a _ b => NF a ∧ NF b ∧ Below b a

/-- the order restricted to normal forms -/
def R (x y : ON) : Prop := NF x ∧ Lt x y

theorem acc_zero : Acc R .zero := .intro _ (fun y h => by
  cases y with
  | zero => exact absurd h.2 (lt_irrefl _)
  | oadd _ _ _ => exact C3.noConfusion h.2)

theorem lt_oadd_inv {a n b a' n' b'} (h : Lt (.oadd a' n' b') (.oadd a n b)) :
    Lt a' a ∨ (a' = a ∧ n' < n) ∨ (a' = a ∧ n' = n ∧ Lt b' b) := by
  revert h
  show (match cmp a' a with
    | .lt => .lt | .gt => .gt
    | .eq => match cmpN n' n with | .lt => .lt | .gt => .gt | .eq => cmp b' b) = C3.lt → _
  cases ha : cmp a' a with
  | lt => exact fun _ => Or.inl ha
  | gt => exact fun h => C3.noConfusion h
  | eq =>
    cases hn : cmpN n' n with
    | lt => exact fun _ => Or.inr (Or.inl ⟨cmp_eq _ _ ha, cmpN_lt _ _ hn⟩)
    | gt => exact fun h => C3.noConfusion h
    | eq => exact fun h => Or.inr (Or.inr ⟨cmp_eq _ _ ha, cmpN_eq _ _ hn, h⟩)

theorem lt_succ_cases {m n : Nat} (h : m < n + 1) : m < n ∨ m = n :=
  (Nat.lt_or_ge m n).elim Or.inl (fun hg => Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ h) hg))

/-- the main lemma: an accessible exponent gives accessible terms -/
theorem acc_oadd (a : ON) (ha : Acc R a) : ∀ n b, NF (.oadd a n b) → Acc R (.oadd a n b) := by
  induction ha with
  | intro a _ ihA =>
    -- accessibility of tails below ω^a
    have accB : ∀ b, NF b → Below b a → Acc R b := fun b hb hbl => by
      cases b with
      | zero => exact acc_zero
      | oadd a1 n1 b1 => exact ihA a1 ⟨hb.1, hbl⟩ n1 b1 hb
    -- strong induction on the coefficient
    have S : ∀ n, ∀ m, m < n → ∀ b, NF (.oadd a m b) → Acc R (.oadd a m b) := by
      intro n
      induction n with
      | zero => exact fun m h => absurd h (Nat.not_lt_zero m)
      | succ n ihN =>
        intro m hm
        cases lt_succ_cases hm with
        | inl hl => exact ihN m hl
        | inr he =>
          subst he
          intro b hnf
          have hab := accB b hnf.2.1 hnf.2.2
          induction hab with
          | intro b _ ihB =>
            refine .intro _ (fun y hy => ?_)
            cases y with
            | zero => exact acc_zero
            | oadd a' n' b' =>
              cases lt_oadd_inv hy.2 with
              | inl hl => exact ihA a' ⟨hy.1.1, hl⟩ n' b' hy.1
              | inr h2 =>
                cases h2 with
                | inl h3 =>
                  have e : a' = a := h3.1
                  subst e
                  exact ihN n' h3.2 b' hy.1
                | inr h3 =>
                  have e1 : a' = a := h3.1
                  have e2 : n' = m := h3.2.1
                  subst e1 e2
                  exact ihB b' ⟨hy.1.2.1, h3.2.2⟩ hy.1
    exact fun n b hnf => S (n + 1) n (Nat.lt_succ_self n) b hnf

/-- well-foundedness below ε₀: every normal form is accessible -/
theorem nf_acc : (x : ON) → NF x → Acc R x
  | .zero, _ => acc_zero
  | .oadd a n b, h => acc_oadd a (nf_acc a h.1) n b h

def flip : C3 → C3
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt

theorem cmpN_swap : (a b : Nat) → cmpN b a = flip (cmpN a b)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => cmpN_swap a b

theorem cmp_swap : (x y : ON) → cmp y x = flip (cmp x y)
  | .zero, .zero => rfl
  | .zero, .oadd _ _ _ => rfl
  | .oadd _ _ _, .zero => rfl
  | .oadd a n b, .oadd a' n' b' => by
    show (match cmp a' a with
      | .lt => .lt | .gt => .gt
      | .eq => match cmpN n' n with | .lt => .lt | .gt => .gt | .eq => cmp b' b) =
      flip (match cmp a a' with
      | .lt => .lt | .gt => .gt
      | .eq => match cmpN n n' with | .lt => .lt | .gt => .gt | .eq => cmp b b')
    rw [cmp_swap a a', cmpN_swap n n', cmp_swap b b']
    cases cmp a a' with
    | lt => rfl
    | gt => rfl
    | eq => cases cmpN n n' with
      | lt => rfl
      | gt => rfl
      | eq => rfl

/-- the order is decidable (computed by cmp) and total on notations -/
theorem trichotomy (x y : ON) : Lt x y ∨ x = y ∨ Lt y x := by
  cases h : cmp x y with
  | lt => exact Or.inl h
  | eq => exact Or.inr (Or.inl (cmp_eq _ _ h))
  | gt => exact Or.inr (Or.inr (by unfold Lt; rw [cmp_swap x y, h]; rfl))

/-! examples: ω = oadd 1 0 0, ω^ω, and the tower ω_k approaching ε₀ -/

def one : ON := .oadd .zero 0 .zero
def omega : ON := .oadd one 0 .zero
def tower : Nat → ON
  | 0 => one
  | k + 1 => .oadd (tower k) 0 .zero

theorem tower_nf : (k : Nat) → NF (tower k)
  | 0 => ⟨trivial, trivial, trivial⟩
  | k + 1 => ⟨tower_nf k, trivial, trivial⟩

theorem omega_lt_omega_omega : Lt omega (tower 2) := rfl

end Ord

end Found

#print axioms Found.Ord.cmp_eq
#print axioms Found.Ord.lt_oadd_inv
#print axioms Found.Ord.acc_oadd
#print axioms Found.Ord.nf_acc
#print axioms Found.Ord.trichotomy
#print axioms Found.Ord.tower_nf
#print axioms Found.Ord.cmp_swap
#print axioms Found.Ord.cmpN_eq
#print axioms Found.Ord.cmpN_lt
#print axioms Found.Ord.cmpN_refl
#print axioms Found.Ord.cmp_refl
#print axioms Found.Ord.lt_irrefl
#print axioms Found.Ord.acc_zero
#print axioms Found.Ord.lt_succ_cases
#print axioms Found.Ord.cmpN_swap
#print axioms Found.Ord.omega_lt_omega_omega
