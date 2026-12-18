/-
  lib/SU2PathCK.lean — T46 shared library: walks on {0, 1, 2, ...} with arbitrary start and the Chapman–Kolmogorov
  (path-splitting) identity; the SU(2) multiplicities are the walks from 0 (tensoring with chi_1 is one step).
    Pw b i c     number of walks of length b from i to c on the half-line (Pw (b+1) i = gs (Pw b i))
    beq_lt, Pw_far     Pw b i c = 0 when c > i + b
    gs_congr, gs_mul, gs_sN    gs respects pointwise equality, scalars and finite sums
    sum_delta    Σ_(n≤R) f(n) [n = c] = f(c) for c ≤ R
    ck           i + a ≤ R  ->  Pw(a + b, i, c) = Σ_(n≤R) Pw(a, i, n) Pw(b, n, c)
    Pw_Bf        Pw(m, 0, n) = Bf(m, n)
    Bf_split     a ≤ R  ->  Bf(a + b, c) = Σ_(n≤R) Bf(a, n) Pw(b, n, c)
    ck_check     spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2BfConv

namespace LibSU2PathCK
open LibSatoTateExp (Bf)
open LibSU2WalkImages LibSU2BfConv

def dl (i c : Nat) : Nat := bif Nat.beq i c then 1 else 0

/-- Walks of length b from i to c on {0, 1, 2, ...}. -/
def Pw : Nat → Nat → Nat → Nat
  | 0 => fun i c => dl i c
  | b + 1 => fun i => gs (Pw b i)

theorem beq_lt : ∀ i c, i < c → Nat.beq i c = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, c + 1, h => beq_lt i c (Nat.lt_of_succ_lt_succ h)

theorem beq_gt : ∀ i c, c < i → Nat.beq i c = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, c + 1, h => beq_gt i c (Nat.lt_of_succ_lt_succ h)

theorem beq_self : ∀ i, Nat.beq i i = true
  | 0 => rfl
  | i + 1 => beq_self i

/-- **Pw b i c = 0 when c > i + b.** -/
theorem Pw_far : ∀ b i c, i + b < c → Pw b i c = 0
  | 0, i, c, h => by show (bif Nat.beq i c then 1 else 0) = 0; rw [beq_lt i c h]; rfl
  | b + 1, i, 0, h => absurd h (Nat.not_succ_le_zero _)
  | b + 1, i, c + 1, h => by
    show Pw b i c + Pw b i (c + 2) = 0
    have h' : i + b < c := Nat.lt_of_succ_lt_succ h
    rw [Pw_far b i c h', Pw_far b i (c + 2) (Nat.lt_trans h' (Nat.lt_succ_of_lt (Nat.lt_succ_self c)))]

theorem gs_congr (f g : Nat → Nat) (h : ∀ x, f x = g x) : ∀ c, gs f c = gs g c
  | 0 => by show f 1 = g 1; exact h 1
  | c + 1 => by show f c + f (c + 2) = g c + g (c + 2); rw [h c, h (c + 2)]

theorem gs_mul (k : Nat) (f : Nat → Nat) : ∀ c, gs (fun x => k * f x) c = k * gs f c
  | 0 => rfl
  | c + 1 => by show k * f c + k * f (c + 2) = k * (f c + f (c + 2)); rw [Nat.mul_add]

theorem gs_sN (F : Nat → Nat → Nat) (c : Nat) : ∀ R, gs (fun x => sN (fun n => F n x) R) c = sN (fun n => gs (F n) c) R
  | 0 => by cases c <;> rfl
  | R + 1 => by
    cases c with
    | zero =>
      show sN (fun n => F n 1) R + F R 1 = sN (fun n => gs (F n) 0) R + F R 1
      rw [← gs_sN F 0 R]; rfl
    | succ c =>
      show sN (fun n => F n c) R + F R c + (sN (fun n => F n (c + 2)) R + F R (c + 2))
        = sN (fun n => gs (F n) (c + 1)) R + (F R c + F R (c + 2))
      rw [← gs_sN F (c + 1) R]
      show _ = sN (fun n => F n c) R + sN (fun n => F n (c + 2)) R + (F R c + F R (c + 2))
      generalize sN (fun n => F n c) R = a; generalize sN (fun n => F n (c + 2)) R = b
      generalize F R c = x; generalize F R (c + 2) = y
      lib_nat

/-- **Σ_(n<R+1) f(n) [n = c] is f(c) for c ≤ R and 0 for c > R.** -/
theorem sum_delta (f : Nat → Nat) (c : Nat) : ∀ R,
    (c ≤ R → sN (fun n => f n * dl n c) (R + 1) = f c) ∧ (R < c → sN (fun n => f n * dl n c) (R + 1) = 0)
  | 0 => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e : c = 0 := Nat.le_antisymm h (Nat.zero_le c)
      subst e
      show 0 + f 0 * (bif Nat.beq 0 0 then 1 else 0) = f 0
      show 0 + f 0 * 1 = f 0
      rw [Nat.mul_one, Nat.zero_add]
    · show 0 + f 0 * (bif Nat.beq 0 c then 1 else 0) = 0
      rw [beq_lt 0 c h]; rfl
  | R + 1 => by
    have ih := sum_delta f c R
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show sN (fun n => f n * dl n c) (R + 1) + f (R + 1) * (bif Nat.beq (R + 1) c then 1 else 0) = f c
      match Nat.lt_or_ge R c with
      | Or.inl hl =>
        have e : c = R + 1 := Nat.le_antisymm h hl
        subst e
        rw [ih.2 hl, beq_self]
        show 0 + f (R + 1) * 1 = f (R + 1)
        rw [Nat.mul_one, Nat.zero_add]
      | Or.inr hg =>
        rw [ih.1 hg, beq_gt (R + 1) c (Nat.lt_succ_of_le hg)]
        show f c + f (R + 1) * 0 = f c
        rw [Nat.mul_zero]; rfl
    · show sN (fun n => f n * dl n c) (R + 1) + f (R + 1) * (bif Nat.beq (R + 1) c then 1 else 0) = 0
      rw [ih.2 (Nat.lt_of_succ_lt h), beq_lt (R + 1) c h]
      rfl

/-- **Chapman–Kolmogorov: Pw(a + b, i, c) = Σ_(n≤R) Pw(a, i, n) Pw(b, n, c) for i + a ≤ R.** -/
theorem ck (a i R : Nat) (hR : i + a ≤ R) : ∀ b c, Pw (a + b) i c = sN (fun n => Pw a i n * Pw b n c) (R + 1)
  | 0, c => by
    show Pw a i c = sN (fun n => Pw a i n * dl n c) (R + 1)
    match Nat.lt_or_ge R c with
    | Or.inl hl => rw [(sum_delta (Pw a i) c R).2 hl, Pw_far a i c (Nat.lt_of_le_of_lt hR hl)]
    | Or.inr hg => rw [(sum_delta (Pw a i) c R).1 hg]
  | b + 1, c => by
    show gs (Pw (a + b) i) c = sN (fun n => Pw a i n * gs (Pw b n) c) (R + 1)
    rw [gs_congr _ (fun x => sN (fun n => Pw a i n * Pw b n x) (R + 1)) (fun x => ck a i R hR b x) c,
      gs_sN (fun n x => Pw a i n * Pw b n x) c (R + 1)]
    exact sN_congr _ _ (fun n => gs_mul (Pw a i n) (Pw b n) c) (R + 1)

/-- **Walks from 0 are the multiplicities: Pw(m, 0, n) = Bf(m, n).** -/
theorem Pw_Bf : ∀ m n, Pw m 0 n = Bf m n
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, n => by
    show gs (Pw m 0) n = Bf (m + 1) n
    rw [gs_Bf, gs_congr _ _ (fun x => Pw_Bf m x) n]

/-- **Bf(a + b, c) = Σ_(n≤R) Bf(a, n) Pw(b, n, c) for a ≤ R.** -/
theorem Bf_split (a b c R : Nat) (hR : a ≤ R) : Bf (a + b) c = sN (fun n => Bf a n * Pw b n c) (R + 1) := by
  rw [← Pw_Bf, ck a 0 R (by rw [Nat.zero_add]; exact hR) b c]
  exact sN_congr _ _ (fun n => by rw [Pw_Bf]) (R + 1)

/-- **Spot checks.** -/
theorem ck_check : Pw 4 2 2 = 6 ∧ Pw 3 1 0 = 2 ∧ Bf 7 1 = sN (fun n => Bf 3 n * Pw 4 n 1) 4 := by decide

end LibSU2PathCK

#print axioms LibSU2PathCK.beq_lt
#print axioms LibSU2PathCK.beq_gt
#print axioms LibSU2PathCK.beq_self
#print axioms LibSU2PathCK.Pw_far
#print axioms LibSU2PathCK.gs_congr
#print axioms LibSU2PathCK.gs_mul
#print axioms LibSU2PathCK.gs_sN
#print axioms LibSU2PathCK.sum_delta
#print axioms LibSU2PathCK.ck
#print axioms LibSU2PathCK.Pw_Bf
#print axioms LibSU2PathCK.Bf_split
#print axioms LibSU2PathCK.ck_check
