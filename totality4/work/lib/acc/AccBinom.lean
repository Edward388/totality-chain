/-
  lib/acc/AccBinom.lean — T46 shared library, P vs NP cell 5' (round 237, route (ii)): binomial counting for the
  Smolensky bound, with Pascal's rule as the definition (ch). nm k d (lib/acc/AccYCoef, the number of monomials of
  degree < d) is Σ_{j<d} ch k j (nm_succ); nm k a + nm k b = 2^k whenever a + b = k + 1 (nm_sym); the absorption
  identities ch k (j+1)·(j+1) + ch k j·j = ch k j·k (absorb) and ch (k+1) (j+1)·(j+1) = ch k j·(k+1) (absorb2); the
  row 2m falls after the middle (ch_desc, ch_le_mid); so nm (2m) (m+1+D) ≤ nm (2m) (m+1) + D·C(2m,m) (nm_tail), and
  the central coefficient satisfies C(2m,m)²·(3m+1) ≤ 2^(4m) (central).
    ch, nm_one, nm_succ, nm_full, nm_sym, add_cancel, le_of_add_r, absorb, absorb2, ch_desc, ch_le_mid, nm_tail,
    ch_sym_odd, central_step, central
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYCoef

namespace LibAccBinom
open LibAccYCoef

/-- binomial coefficients by Pascal's rule. -/
def ch : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | k + 1, j + 1 => ch k j + ch k (j + 1)

theorem nm_one : ∀ k, nm k 1 = 1
  | 0 => rfl
  | k + 1 => by show nm k 1 + nm k 0 = 1; rw [nm_one k]; exact congrArg (1 + ·) (nm_zero k)
where nm_zero : ∀ k, nm k 0 = 0
  | 0 => rfl
  | k + 1 => by show nm k 0 + nm k 0 = 0; rw [nm_zero k]

theorem nm_succ : ∀ (k d : Nat), nm k (d + 1) = nm k d + ch k d
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | k + 1, 0 => by
    show nm k 1 + nm k 0 = nm k 0 + nm k 0 + 1
    rw [nm_one k, nm_one.nm_zero k]
  | k + 1, e + 1 => by
    show nm k (e + 2) + nm k (e + 1) = (nm k (e + 1) + nm k e) + (ch k e + ch k (e + 1))
    rw [nm_succ k (e + 1), nm_succ k e]
    generalize nm k e = A; generalize ch k e = B; generalize ch k (e + 1) = C; lib_nat

theorem nm_full : ∀ (k j : Nat), nm k (k + 1 + j) = 2 ^ k
  | 0, j => by show nm 0 (0 + 1 + j) = 1; rw [show 0 + 1 + j = j + 1 by lib_nat]; rfl
  | k + 1, j => by
    show nm k (k + 1 + 1 + j) + nm k (k + 1 + 1 + j - 1) = 2 ^ k * 2
    have e1 : k + 1 + 1 + j = k + 1 + (j + 1) := by lib_nat
    have e2 : k + 1 + 1 + j - 1 = k + 1 + j := by rw [e1]; rfl
    rw [e2, e1, nm_full k (j + 1), nm_full k j]
    generalize 2 ^ k = P; lib_nat

/-- **Symmetry: nm k a + nm k b = 2^k when a + b = k + 1.** -/
theorem nm_sym : ∀ (k a b : Nat), a + b = k + 1 → nm k a + nm k b = 2 ^ k
  | 0, 0, 1, _ => rfl
  | 0, 1, 0, _ => rfl
  | 0, 0, 0, h => Nat.noConfusion h
  | 0, a + 1, b + 1, h => absurd (Nat.succ.inj (h.symm.trans (Nat.succ_add a (b + 1)))) (fun e => Nat.noConfusion e)
  | 0, 0, b + 2, h => absurd (Nat.succ.inj (h.symm.trans (Nat.zero_add _))) (fun e => Nat.noConfusion e)
  | 0, a + 2, 0, h => Nat.noConfusion (Nat.succ.inj h)
  | k + 1, 0, b, h => by
    have hb : b = k + 1 + 1 + 0 := (Nat.zero_add b).symm.trans h
    rw [hb, nm_full (k + 1) 0]
    show nm k 0 + nm k 0 + 2 ^ (k + 1) = 2 ^ (k + 1)
    rw [nm_one.nm_zero k]; exact Nat.zero_add _
  | k + 1, a + 1, 0, h => by
    have ha : a + 1 = k + 1 + 1 + 0 := h
    rw [ha, nm_full (k + 1) 0]
    show 2 ^ (k + 1) + (nm k 0 + nm k 0) = 2 ^ (k + 1)
    rw [nm_one.nm_zero k]; rfl
  | k + 1, a + 1, b + 1, h => by
    have h1 : a + 1 + b = k + 1 := Nat.succ.inj h
    have h2 : a + (b + 1) = k + 1 := by rw [← h1]; lib_nat
    show (nm k (a + 1) + nm k a) + (nm k (b + 1) + nm k b) = 2 ^ k * 2
    have s1 := nm_sym k (a + 1) b h1
    have s2 := nm_sym k a (b + 1) h2
    have e : (nm k (a + 1) + nm k a) + (nm k (b + 1) + nm k b) = (nm k (a + 1) + nm k b) + (nm k a + nm k (b + 1)) := by
      generalize nm k (a + 1) = A; generalize nm k a = B; generalize nm k (b + 1) = C; generalize nm k b = D; lib_nat
    rw [e, s1, s2]; generalize 2 ^ k = P; lib_nat

theorem add_cancel {x y : Nat} : ∀ c : Nat, x + c = y + c → x = y
  | 0, h => h
  | c + 1, h => add_cancel c (Nat.succ.inj h)

theorem le_of_add_r {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  obtain ⟨n, hn⟩ := Nat.le.dest h
  have e : a + n + c = b + c := by rw [← hn]; lib_nat
  exact Nat.le.intro (add_cancel c e)

/-- **Absorption.** -/
theorem absorb : ∀ (k j : Nat), ch k (j + 1) * (j + 1) + ch k j * j = ch k j * k
  | 0, 0 => rfl
  | 0, n + 1 => by
    show 0 * (n + 1 + 1) + 0 * (n + 1) = 0 * 0
    rw [Nat.zero_mul, Nat.zero_mul]
  | k + 1, 0 => by
    have ih := absorb k 0
    show (ch k 0 + ch k 1) * 1 + 1 * 0 = 1 * (k + 1)
    have h0 : ch k 0 = 1 := match k with | 0 => rfl | _ + 1 => rfl
    rw [h0] at ih ⊢
    have h1 : ch k 1 = k := by
      have : ch k 1 * 1 = k := by rw [← Nat.add_zero (ch k 1 * 1)]; exact ih.trans (Nat.one_mul k)
      rw [Nat.mul_one] at this; exact this
    rw [h1]; lib_nat
  | k + 1, i + 1 => by
    have A1 := absorb k i
    have A2 := absorb k (i + 1)
    show (ch k (i + 1) + ch k (i + 2)) * (i + 2) + (ch k i + ch k (i + 1)) * (i + 1) = (ch k i + ch k (i + 1)) * (k + 1)
    generalize ch k i = X at A1 A2 ⊢
    generalize ch k (i + 1) = Y at A1 A2 ⊢
    generalize ch k (i + 2) = Z at A1 A2 ⊢
    have e : (Y + Z) * (i + 2) + (X + Y) * (i + 1) = (Z * (i + 1 + 1) + Y * (i + 1)) + (Y * (i + 1) + X * i) + (Y + X) := by
      lib_nat
    rw [e, A2, A1]; lib_nat

theorem absorb2 (k j : Nat) : ch (k + 1) (j + 1) * (j + 1) = ch k j * (k + 1) := by
  have A := absorb k j
  apply add_cancel (ch k j * j)
  show (ch k j + ch k (j + 1)) * (j + 1) + ch k j * j = ch k j * (k + 1) + ch k j * j
  have e : (ch k j + ch k (j + 1)) * (j + 1) + ch k j * j = ch k j * (j + 1) + (ch k (j + 1) * (j + 1) + ch k j * j) := by
    generalize ch k j = X; generalize ch k (j + 1) = Y; lib_nat
  rw [e, A]; generalize ch k j = X; lib_nat

/-- **Row 2m falls after the middle.** -/
theorem ch_desc (m j : Nat) (hj : m ≤ j) : ch (m + m) (j + 1) ≤ ch (m + m) j := by
  have A := absorb (m + m) j
  have h1 : ch (m + m) (j + 1) * (j + 1) + ch (m + m) j * j ≤ ch (m + m) j * j + ch (m + m) j * (j + 1) := by
    rw [A]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add hj (Nat.le_succ_of_le hj))) (Nat.le_of_eq ?_)
    generalize ch (m + m) j = X; lib_nat
  have h2 : ch (m + m) (j + 1) * (j + 1) ≤ ch (m + m) j * (j + 1) :=
    le_of_add_r (Nat.le_trans h1 (Nat.le_of_eq (Nat.add_comm _ _)))
  exact Nat.le_of_mul_le_mul_right h2 (Nat.zero_lt_succ j)

theorem ch_le_mid (m : Nat) : ∀ n, ch (m + m) (m + n) ≤ ch (m + m) m
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (ch_desc m (m + n) (Nat.le_add_right m n)) (ch_le_mid m n)

/-- **Tail of the monomial count.** -/
theorem nm_tail (m : Nat) : ∀ D, nm (m + m) (m + 1 + D) ≤ nm (m + m) (m + 1) + D * ch (m + m) m
  | 0 => Nat.le_of_eq (by show nm (m + m) (m + 1) = nm (m + m) (m + 1) + 0 * ch (m + m) m; rw [Nat.zero_mul]; rfl)
  | D + 1 => by
    show nm (m + m) (m + 1 + D + 1) ≤ nm (m + m) (m + 1) + (D + 1) * ch (m + m) m
    rw [nm_succ]
    have h1 := nm_tail m D
    have h2 : ch (m + m) (m + 1 + D) ≤ ch (m + m) m := by
      have e : m + 1 + D = m + (D + 1) := by lib_nat
      rw [e]; exact ch_le_mid m (D + 1)
    refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
    generalize nm (m + m) (m + 1) = A; generalize ch (m + m) m = X; lib_nat

theorem ch_sym_odd (m : Nat) : ch (m + m + 1) (m + 1) = ch (m + m + 1) m := by
  have A := absorb (m + m + 1) m
  have e : ch (m + m + 1) (m + 1) * (m + 1) + ch (m + m + 1) m * m = ch (m + m + 1) m * (m + 1) + ch (m + m + 1) m * m := by
    rw [A]; generalize ch (m + m + 1) m = X; lib_nat
  exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ m) (add_cancel _ e)

theorem central_step (m : Nat) : ch (m + 1 + (m + 1)) (m + 1) * (m + 1) = 2 * (m + m + 1) * ch (m + m) m := by
  have B1 := absorb2 (m + m) m
  have B2 := absorb2 (m + m + 1) m
  have e : m + 1 + (m + 1) = m + m + 1 + 1 := by lib_nat
  rw [e]
  have hZ : ch (m + m + 1 + 1) (m + 1) = 2 * ch (m + m + 1) m := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ m)
    rw [B2]; generalize ch (m + m + 1) m = Y; lib_nat
  rw [hZ]
  have e2 : 2 * ch (m + m + 1) m * (m + 1) = 2 * (ch (m + m + 1) m * (m + 1)) := by
    generalize ch (m + m + 1) m = Y; lib_nat
  rw [e2]
  have B1' : ch (m + m + 1) m * (m + 1) = ch (m + m) m * (m + m + 1) := by
    rw [← ch_sym_odd m]; exact B1
  rw [B1']; generalize ch (m + m) m = X; lib_nat

/-- **The central coefficient: C(2m,m)²·(3m+1) ≤ 2^(4m).** -/
theorem central : ∀ m, ch (m + m) m * ch (m + m) m * (3 * m + 1) ≤ 2 ^ (m + m) * 2 ^ (m + m)
  | 0 => Nat.le_refl 1
  | m + 1 => by
    have ih := central m
    have hs := central_step m
    generalize hX : ch (m + m) m = X at ih hs
    generalize hZ : ch (m + 1 + (m + 1)) (m + 1) = Z at hs ⊢
    have eP : 2 ^ (m + 1 + (m + 1)) = 2 ^ (m + m) * 4 := by
      have e : m + 1 + (m + 1) = m + m + 2 := by lib_nat
      rw [e]; show 2 ^ (m + m) * 2 * 2 = 2 ^ (m + m) * 4; generalize 2 ^ (m + m) = P; lib_nat
    rw [eP]
    generalize 2 ^ (m + m) = N at ih ⊢
    have key : Z * Z * (3 * (m + 1) + 1) * ((m + 1) * (m + 1)) ≤ N * 4 * (N * 4) * ((m + 1) * (m + 1)) := by
      have e1 : Z * Z * (3 * (m + 1) + 1) * ((m + 1) * (m + 1)) = (Z * (m + 1)) * (Z * (m + 1)) * (3 * m + 4) := by lib_nat
      rw [e1, hs]
      have e2 : 2 * (m + m + 1) * X * (2 * (m + m + 1) * X) * (3 * m + 4) =
          X * X * (4 * ((2 * m + 1) * (2 * m + 1) * (3 * m + 4))) := by lib_nat
      rw [e2]
      have hp : (2 * m + 1) * (2 * m + 1) * (3 * m + 4) ≤ 4 * (3 * m + 1) * ((m + 1) * (m + 1)) := by
        have e3 : 4 * (3 * m + 1) * ((m + 1) * (m + 1)) = (2 * m + 1) * (2 * m + 1) * (3 * m + 4) + m := by lib_nat
        rw [e3]; exact Nat.le_add_right _ _
      refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hp)) ?_
      have e4 : X * X * (4 * (4 * (3 * m + 1) * ((m + 1) * (m + 1)))) = X * X * (3 * m + 1) * (16 * ((m + 1) * (m + 1))) := by
        lib_nat
      rw [e4]
      refine Nat.le_trans (Nat.mul_le_mul_right _ ih) (Nat.le_of_eq ?_)
      lib_nat
    exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos (Nat.zero_lt_succ m) (Nat.zero_lt_succ m))

end LibAccBinom

#print axioms LibAccBinom.nm_one
#print axioms LibAccBinom.nm_succ
#print axioms LibAccBinom.nm_full
#print axioms LibAccBinom.nm_sym
#print axioms LibAccBinom.add_cancel
#print axioms LibAccBinom.le_of_add_r
#print axioms LibAccBinom.absorb
#print axioms LibAccBinom.absorb2
#print axioms LibAccBinom.ch_desc
#print axioms LibAccBinom.ch_le_mid
#print axioms LibAccBinom.nm_tail
#print axioms LibAccBinom.ch_sym_odd
#print axioms LibAccBinom.central_step
#print axioms LibAccBinom.central
