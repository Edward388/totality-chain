/-
  lib/CGClosed.lean — T46 shared library (G1447, agent3 G78k): closed form of the SU(2) Clebsch–Gordan count.

  dk s t = Kronecker delta (same equations as agent3 ym/SU2Haar.dl). cgF j s t = 1 exactly when
      |j − s| ≤ t ≤ j + s  and  j + s + t even,   computed as
      cgF j s t = cond (Nat.ble ((j − s) + (s − j)) t && Nat.ble t (j + s) && Nat.beq ((j + s + t) % 2) 0) 1 0
  (kernel-accelerated Nat operations only: no recursion in j, s, t).
    cg_fast   any f with f 0 s t = dk s t, f (j+1) 0 t = dk (j+1) t, f (j+1) (s+1) t = f j s t + dk (s+j+2) t
              (the recursion of agent3 ym/Fusion.cg) equals cgF everywhere.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NatModBridge

namespace LibCGClosed
open LibMod

/-- Kronecker delta on ℕ (same equations as agent3 SU2Haar.dl). -/
def dk : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | s + 1, t + 1 => dk s t

/-- Closed Clebsch–Gordan test. -/
def cgF (j s t : Nat) : Nat :=
  cond (Nat.ble ((j - s) + (s - j)) t && Nat.ble t (j + s) && Nat.beq ((j + s + t) % 2) 0) 1 0

theorem ble_refl : ∀ n, Nat.ble n n = true
  | 0 => rfl
  | n + 1 => ble_refl n

theorem ble_true_of_le : ∀ {a b : Nat}, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => ble_true_of_le (a := a) (b := b) (Nat.le_of_succ_le_succ h)

theorem le_of_ble_true : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (le_of_ble_true (a := a) (b := b) h)

/-- ble a b = false ⇒ a = b + 1 + k. -/
theorem gt_of_ble_false : ∀ {a b : Nat}, Nat.ble a b = false → ∃ k, a = b + 1 + k
  | 0, _, h => Bool.noConfusion h
  | a + 1, 0, _ => ⟨a, by lib_nat⟩
  | a + 1, b + 1, h => by
    obtain ⟨k, hk⟩ := gt_of_ble_false (a := a) (b := b) h
    exact ⟨k, by rw [hk]; lib_nat⟩

theorem ble_false_of_gt {a b : Nat} (k : Nat) (h : a = b + 1 + k) : Nat.ble a b = false := by
  cases e : Nat.ble a b with
  | false => rfl
  | true =>
    have h2 := le_of_ble_true e
    rw [h] at h2
    have h3 : b + 1 ≤ b := Nat.le_trans (Nat.le_add_right (b + 1) k) h2
    exact absurd h3 (Nat.not_succ_le_self b)

theorem antisymm_beq : ∀ {s t : Nat}, Nat.ble s t = true → Nat.ble t s = true → s = t
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, h => Bool.noConfusion h
  | _ + 1, 0, h, _ => Bool.noConfusion h
  | s + 1, t + 1, h1, h2 => congrArg (· + 1) (antisymm_beq (s := s) (t := t) h1 h2)

theorem ne_succ : ∀ n : Nat, n + 1 ≠ n
  | 0 => fun e => Nat.noConfusion e
  | n + 1 => fun e => ne_succ n (Nat.succ.inj e)

theorem ne_add_succ : ∀ a k : Nat, a ≠ a + (k + 1)
  | 0, k => fun e => Nat.noConfusion (e.trans (Nat.zero_add (k + 1)))
  | a + 1, k => fun e => ne_add_succ a k (Nat.succ.inj (e.trans (show a + 1 + (k + 1) = a + (k + 1) + 1 by lib_nat)))

theorem dk_self : ∀ s, dk s s = 1
  | 0 => rfl
  | s + 1 => dk_self s

theorem dk_ne : ∀ {s t : Nat}, s ≠ t → dk s t = 0
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | s + 1, t + 1, h => dk_ne (s := s) (t := t) (fun e => h (congrArg (· + 1) e))

theorem mod2_add2 (n : Nat) : (n + 2) % 2 = n % 2 := by
  have h2 : 0 < 2 := Nat.zero_lt_succ 1
  rw [LibNatMod.mod_eq_md h2, LibNatMod.mod_eq_md h2, show n + 2 = n + 2 * 1 by lib_nat, md_add_mul h2]

theorem mod2_dbl (n : Nat) : (n + n) % 2 = 0 := by
  have h2 : 0 < 2 := Nat.zero_lt_succ 1
  rw [LibNatMod.mod_eq_md h2, show n + n = 0 + 2 * n by lib_nat, md_add_mul h2]
  rfl

theorem mod2_dbl1 (n : Nat) : (n + n + 1) % 2 = 1 := by
  have h2 : 0 < 2 := Nat.zero_lt_succ 1
  rw [LibNatMod.mod_eq_md h2, show n + n + 1 = 1 + 2 * n by lib_nat, md_add_mul h2]
  rfl

/-- The diagonal test equals the Kronecker delta. -/
theorem diag (s t : Nat) : cond (Nat.ble s t && Nat.ble t s && Nat.beq ((s + t) % 2) 0) 1 0 = dk s t := by
  cases h1 : Nat.ble s t with
  | false =>
    show cond (false && Nat.ble t s && Nat.beq ((s + t) % 2) 0) 1 0 = dk s t
    rw [dk_ne (fun e => by rw [e, ble_refl] at h1; exact Bool.noConfusion h1)]; rfl
  | true =>
    cases h2 : Nat.ble t s with
    | false =>
      show cond (true && false && Nat.beq ((s + t) % 2) 0) 1 0 = dk s t
      rw [dk_ne (fun e => by rw [e, ble_refl] at h2; exact Bool.noConfusion h2)]; rfl
    | true =>
      have e := antisymm_beq h1 h2
      subst e
      rw [mod2_dbl, dk_self]; rfl

theorem dist_le : ∀ j s : Nat, (j - s) + (s - j) ≤ j + s
  | 0, s => by rw [LibInt.nzero_sub s, Nat.sub_zero, Nat.zero_add]; exact Nat.le_refl s
  | j + 1, 0 => by rw [Nat.sub_zero, LibInt.nzero_sub (j + 1)]; exact Nat.le_refl _
  | j + 1, s + 1 => by
    rw [LibInt.nsub_succ_succ j s, LibInt.nsub_succ_succ s j]
    exact Nat.le_trans (dist_le j s) (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_succ _)
      (show j + s + 1 + 1 ≤ j + 1 + (s + 1) from Nat.le_of_eq (by lib_nat))))

theorem step (j s t : Nat) : cgF (j + 1) (s + 1) t = cgF j s t + dk (s + j + 2) t := by
  unfold cgF
  rw [LibInt.nsub_succ_succ j s, LibInt.nsub_succ_succ s j,
    show j + 1 + (s + 1) + t = (j + s + t) + 2 by lib_nat, mod2_add2, show j + 1 + (s + 1) = j + s + 2 by lib_nat,
    show s + j + 2 = j + s + 2 by lib_nat]
  have hD := dist_le j s
  generalize (j - s) + (s - j) = D at hD ⊢
  generalize j + s = M at hD ⊢
  cases hb : Nat.ble t M with
  | true =>
    have htM := le_of_ble_true hb
    have hb2 : Nat.ble t (M + 2) = true := ble_true_of_le (Nat.le_trans htM (Nat.le_add_right M 2))
    have hne : M + 2 ≠ t := fun e => by
      rw [← e] at htM; exact absurd (Nat.le_trans (Nat.le_add_right (M + 1) 1) htM) (Nat.not_succ_le_self M)
    rw [hb2, dk_ne hne]
    cases Nat.ble D t && true && Nat.beq ((M + t) % 2) 0 <;> rfl
  | false =>
    obtain ⟨k, hk⟩ := gt_of_ble_false hb
    subst hk
    cases k with
    | zero =>
      rw [show M + 1 + 0 = M + 1 from rfl, show M + (M + 1) = M + M + 1 by lib_nat, mod2_dbl1,
        dk_ne (ne_succ (M + 1))]
      cases Nat.ble D (M + 1) <;> cases Nat.ble (M + 1) (M + 2) <;> rfl
    | succ k =>
      cases k with
      | zero =>
        rw [show M + 1 + (0 + 1) = M + 2 from rfl, show M + (M + 2) = (M + M) + 2 by lib_nat, mod2_add2, mod2_dbl,
          dk_self, ble_true_of_le (Nat.le_trans hD (Nat.le_add_right M 2)), ble_refl]
        rfl
      | succ k =>
        have hgt : Nat.ble (M + 1 + (k + 1 + 1)) (M + 2) = false := ble_false_of_gt k (by lib_nat)
        have hne : M + 2 ≠ M + 1 + (k + 1 + 1) := by
          rw [show M + 1 + (k + 1 + 1) = M + 2 + (k + 1) by lib_nat]; exact ne_add_succ (M + 2) k
        rw [hgt, dk_ne hne]
        cases Nat.ble D (M + 1 + (k + 1 + 1)) <;> rfl

theorem cg_fast (f : Nat → Nat → Nat → Nat) (h0 : ∀ s t, f 0 s t = dk s t)
    (h1 : ∀ j t, f (j + 1) 0 t = dk (j + 1) t) (h2 : ∀ j s t, f (j + 1) (s + 1) t = f j s t + dk (s + j + 2) t) :
    ∀ j s t, f j s t = cgF j s t
  | 0, s, t => by
    rw [h0]
    show dk s t = cond (Nat.ble ((0 - s) + (s - 0)) t && Nat.ble t (0 + s) && Nat.beq ((0 + s + t) % 2) 0) 1 0
    rw [LibInt.nzero_sub s, Nat.sub_zero, Nat.zero_add]
    exact (diag s t).symm
  | j + 1, 0, t => by
    rw [h1]
    show dk (j + 1) t = cond (Nat.ble ((j + 1 - 0) + (0 - (j + 1))) t && Nat.ble t (j + 1 + 0) && Nat.beq ((j + 1 + 0 + t) % 2) 0) 1 0
    rw [Nat.sub_zero, LibInt.nzero_sub (j + 1), Nat.add_zero]
    exact (diag (j + 1) t).symm
  | j + 1, s + 1, t => by
    rw [h2, cg_fast f h0 h1 h2 j s t, step]

end LibCGClosed

#print axioms LibCGClosed.diag
#print axioms LibCGClosed.step
#print axioms LibCGClosed.cg_fast

#print axioms LibCGClosed.ble_refl
#print axioms LibCGClosed.ble_true_of_le
#print axioms LibCGClosed.le_of_ble_true
#print axioms LibCGClosed.gt_of_ble_false
#print axioms LibCGClosed.ble_false_of_gt
#print axioms LibCGClosed.antisymm_beq
#print axioms LibCGClosed.ne_succ
#print axioms LibCGClosed.ne_add_succ
#print axioms LibCGClosed.dk_self
#print axioms LibCGClosed.dk_ne
#print axioms LibCGClosed.mod2_add2
#print axioms LibCGClosed.mod2_dbl
#print axioms LibCGClosed.mod2_dbl1
#print axioms LibCGClosed.dist_le
