import lib.acc.AccOrAmp
import lib.acc.AccDegMul
/-
  lib/acc/AccYExp.lean — T46 shared library, P vs NP cell 5' (round 437, Smolensky lemma part 1: the ±1 expansion).
  With y(b) = 2 if b else 1 (≡ (-1)^b mod 3) and ymon s x n = prod_{i<n, s_i} y(x_i), every function F of the first
  n input bits (Low n F) has coefficients c on subsets, themselves depending only on the first n positions, with
  F x ≡ sum_S c(S) ymon S x n mod 3 (y_exp). Proof by splitting on bit n: F = a + b y(x_n) with b = F1 + 2 F0 and
  a = 2 F0 + 2 F1 mod 3 (y_split).
    ymon_upd, ymon_succ, low_upd, y_split, lin_md, y_exp
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccYExp
open LibMod
open LibAccDeg3 (upd)
open LibAccOrApprox (allsum allsum_congr allsum_add upd_at)
open LibAccOrAmp (allsum_mulc)

def yv (b : Bool) : Nat := cond b 2 1

def ymon (s x : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => ymon s x n * cond (s n) (yv (x n)) 1

/-- F only reads the first n bits. -/
def Low (n : Nat) (F : (Nat → Bool) → Nat) : Prop := ∀ x y, (∀ i, i < n → x i = y i) → F x = F y

theorem ymon_upd (s x : Nat → Bool) (j : Nat) (b : Bool) : ∀ n, n ≤ j → ymon (upd s j b) x n = ymon s x n
  | 0, _ => rfl
  | n + 1, h => by
    show ymon (upd s j b) x n * cond (cond (Nat.beq n j) b (s n)) (yv (x n)) 1 = ymon s x n * cond (s n) (yv (x n)) 1
    rw [ymon_upd s x j b n (Nat.le_of_succ_le h), LibAccMod2Affine.beq_ne (Nat.ne_of_lt h)]
    rfl

theorem ymon_succ (s x : Nat → Bool) (n : Nat) (b : Bool) :
    ymon (upd s n b) x (n + 1) = ymon s x n * cond b (yv (x n)) 1 := by
  show ymon (upd s n b) x n * cond (upd s n b n) (yv (x n)) 1 = _
  rw [ymon_upd s x n b n (Nat.le_refl n), upd_at]

theorem low_upd (n : Nat) (F : (Nat → Bool) → Nat) (hF : Low (n + 1) F) (b : Bool) : Low n (fun x => F (upd x n b)) :=
  fun x y h => hF _ _ (fun i hi => by
    show cond (Nat.beq i n) b (x i) = cond (Nat.beq i n) b (y i)
    cases e : Nat.beq i n with
    | true => rfl
    | false =>
      match Nat.lt_or_ge i n with
      | .inl l => exact h i l
      | .inr g =>
        have : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) g
        rw [this, LibMod.beq_self] at e
        exact Bool.noConfusion e)

theorem y_split (F0 F1 : Nat) (b : Bool) :
    md 3 (2 * F0 + 2 * F1 + (F1 + 2 * F0) * yv b) = md 3 (cond b F1 F0) := by
  cases b with
  | false =>
    show md 3 (2 * F0 + 2 * F1 + (F1 + 2 * F0) * 1) = md 3 F0
    have : 2 * F0 + 2 * F1 + (F1 + 2 * F0) * 1 = F0 + 3 * (F0 + F1) := by lib_nat
    rw [this, md_add_mul (by decide : 0 < 3)]
  | true =>
    show md 3 (2 * F0 + 2 * F1 + (F1 + 2 * F0) * 2) = md 3 F1
    have : 2 * F0 + 2 * F1 + (F1 + 2 * F0) * 2 = F1 + 3 * (2 * F0 + F1) := by lib_nat
    rw [this, md_add_mul (by decide : 0 < 3)]

theorem lin_md (a b A B y : Nat) (ha : md 3 a = md 3 A) (hb : md 3 b = md 3 B) :
    md 3 (a + b * y) = md 3 (A + B * y) := by
  rw [md_add (by decide : 0 < 3) a, md_mul (by decide : 0 < 3) b, hb, ha, ← md_mul (by decide : 0 < 3) B,
    ← md_add (by decide : 0 < 3) A]

/-- **Every function of n bits is a multilinear polynomial in the ±1 basis mod 3.** -/
theorem y_exp : ∀ (n : Nat) (F : (Nat → Bool) → Nat), Low n F →
    ∃ c : (Nat → Bool) → Nat, Low n c ∧ ∀ x, md 3 (F x) = md 3 (allsum n (fun s => c s * ymon s x n))
  | 0, F, hF => ⟨fun _ => F (fun _ => false), fun _ _ _ => rfl, fun x => by
      show md 3 (F x) = md 3 (F (fun _ => false) * 1)
      rw [Nat.mul_one, hF x (fun _ => false) (fun _ h => absurd h (Nat.not_lt_zero _))]⟩
  | n + 1, F, hF => by
    have l0 := low_upd n F hF false
    have l1 := low_upd n F hF true
    have la : Low n (fun x => 2 * F (upd x n false) + 2 * F (upd x n true)) := fun x y h => by
      have a0 : F (upd x n false) = F (upd y n false) := l0 x y h
      have a1 : F (upd x n true) = F (upd y n true) := l1 x y h
      show 2 * F (upd x n false) + 2 * F (upd x n true) = 2 * F (upd y n false) + 2 * F (upd y n true)
      rw [a0, a1]
    have lb : Low n (fun x => F (upd x n true) + 2 * F (upd x n false)) := fun x y h => by
      have a0 : F (upd x n false) = F (upd y n false) := l0 x y h
      have a1 : F (upd x n true) = F (upd y n true) := l1 x y h
      show F (upd x n true) + 2 * F (upd x n false) = F (upd y n true) + 2 * F (upd y n false)
      rw [a0, a1]
    match y_exp n _ la, y_exp n _ lb with
    | ⟨ca, hca, ea⟩, ⟨cb, hcb, eb⟩ =>
      refine ⟨fun s => cond (s n) (cb s) (ca s), ?_, ?_⟩
      · intro s t h
        show cond (s n) (cb s) (ca s) = cond (t n) (cb t) (ca t)
        rw [h n (Nat.lt_succ_self n), hca s t (fun i hi => h i (Nat.lt_succ_of_lt hi)),
          hcb s t (fun i hi => h i (Nat.lt_succ_of_lt hi))]
      · intro x
        have low_s : ∀ (c : (Nat → Bool) → Nat), Low n c → ∀ s b, c (upd s n b) = c s := fun c hc s b =>
          hc _ _ (fun i hi => by
            show cond (Nat.beq i n) b (s i) = s i
            rw [LibAccMod2Affine.beq_ne (Nat.ne_of_lt hi)]
            rfl)
        have split : allsum (n + 1) (fun s => cond (s n) (cb s) (ca s) * ymon s x (n + 1))
            = allsum n (fun s => ca s * ymon s x n) + allsum n (fun s => cb s * ymon s x n) * yv (x n) := by
          show allsum n (fun s => cond (upd s n false n) (cb (upd s n false)) (ca (upd s n false)) * ymon (upd s n false) x (n + 1))
            + allsum n (fun s => cond (upd s n true n) (cb (upd s n true)) (ca (upd s n true)) * ymon (upd s n true) x (n + 1)) = _
          have e0 : allsum n (fun s => cond (upd s n false n) (cb (upd s n false)) (ca (upd s n false)) * ymon (upd s n false) x (n + 1))
              = allsum n (fun s => ca s * ymon s x n) := allsum_congr n _ _ (fun s => by
            rw [upd_at, ymon_succ, low_s ca hca s false]
            show ca s * (ymon s x n * 1) = _
            rw [Nat.mul_one])
          have e1 : allsum n (fun s => cond (upd s n true n) (cb (upd s n true)) (ca (upd s n true)) * ymon (upd s n true) x (n + 1))
              = allsum n (fun s => cb s * ymon s x n * yv (x n)) := allsum_congr n _ _ (fun s => by
            rw [upd_at, ymon_succ, low_s cb hcb s true]
            show cb s * (ymon s x n * yv (x n)) = _
            generalize cb s = p
            generalize ymon s x n = q
            generalize yv (x n) = r
            lib_nat)
          rw [e0, e1, allsum_mulc]
        rw [split, ← lin_md _ _ _ _ _ (ea x) (eb x), y_split]
        have hx : F x = cond (x n) (F (upd x n true)) (F (upd x n false)) := by
          cases e : x n with
          | false => exact hF _ _ (fun i hi => by
              show x i = cond (Nat.beq i n) false (x i)
              cases e2 : Nat.beq i n with
              | false => rfl
              | true =>
                rw [Nat.eq_of_beq_eq_true e2, e]
                rfl)
          | true => exact hF _ _ (fun i hi => by
              show x i = cond (Nat.beq i n) true (x i)
              cases e2 : Nat.beq i n with
              | false => rfl
              | true =>
                rw [Nat.eq_of_beq_eq_true e2, e]
                rfl)
        rw [hx]

end LibAccYExp

#print axioms LibAccYExp.ymon_upd
#print axioms LibAccYExp.ymon_succ
#print axioms LibAccYExp.low_upd
#print axioms LibAccYExp.y_split
#print axioms LibAccYExp.lin_md
#print axioms LibAccYExp.y_exp
