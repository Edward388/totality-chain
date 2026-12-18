/-
  lib/SU2WalkImages.lean — T46 shared library: the full method of images for walks on the path graph {0, ..., k}
  (level-k SU(2) fusion with the spin-1/2 object), with no bound on the walk length.
  With L = 2k + 4 and S_m(p) = Σ_(r<R) Bf(m, p + r L) (Bf from lib/SatoTateExp):
    sN, sN_add, sN_congr, sN_zero, sN_front    finite sums over Nat
    S_far        p > m  ->  S_m(p) = 0
    images       m + 1 ≤ R L, n + l = k + 1  ->  W_k(m, n) + S_m(k + 1 + l) = S_m(n)
    images0      m + 1 ≤ R L  ->  W_k(m, 0) + Σ_(r<R) Bf(m, 2k + 2 + r L) = Σ_(r<R) Bf(m, r L)
    images_two   m + 1 ≤ 2L, n + l = k  ->  W_k(m, n) + Bf(m, k+2+l) + Bf(m, k+2+l+L) = Bf(m, n) + Bf(m, n+L)
    images_check W_1(12, 0) = 1 with its two-image identity, W_2(10, 0) = 16 (spot checks)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2WalkReflect

namespace LibSU2WalkImages
open LibSU2Walks LibSU2WalkReflect LibSatoTateExp

def sN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | R + 1 => sN f R + f R

theorem sN_add (f g : Nat → Nat) : ∀ R, sN (fun r => f r + g r) R = sN f R + sN g R
  | 0 => rfl
  | R + 1 => by
    show sN (fun r => f r + g r) R + (f R + g R) = sN f R + f R + (sN g R + g R)
    rw [sN_add f g R]
    generalize sN f R = a; generalize sN g R = b; generalize f R = c; generalize g R = d
    lib_nat

theorem sN_congr (f g : Nat → Nat) (h : ∀ r, f r = g r) : ∀ R, sN f R = sN g R
  | 0 => rfl
  | R + 1 => by
    show sN f R + f R = sN g R + g R
    rw [sN_congr f g h R, h R]

theorem sN_zero (f : Nat → Nat) : ∀ R, (∀ r, r < R → f r = 0) → sN f R = 0
  | 0, _ => rfl
  | R + 1, h => by
    show sN f R + f R = 0
    rw [sN_zero f R (fun r hr => h r (Nat.lt_succ_of_lt hr)), h R (Nat.lt_succ_self R)]

theorem sN_front (f : Nat → Nat) : ∀ R, sN f (R + 1) = f 0 + sN (fun r => f (r + 1)) R
  | 0 => by show 0 + f 0 = f 0; exact Nat.zero_add _
  | R + 1 => by
    show sN f (R + 1) + f (R + 1) = f 0 + (sN (fun r => f (r + 1)) R + f (R + 1))
    rw [sN_front f R]
    generalize sN (fun r => f (r + 1)) R = a; generalize f 0 = b; generalize f (R + 1) = c
    lib_nat

/-- Image sums S_m(p) = Σ_(r<R) Bf(m, p + r L), L = 2k + 4. -/
def S (k R m p : Nat) : Nat := sN (fun r => Bf m (p + r * (k + k + 4))) R

theorem S_far (k R m p : Nat) (h : m < p) : S k R m p = 0 :=
  sN_zero _ R (fun _ _ => Bf_far m _ (Nat.lt_of_lt_of_le h (Nat.le_add_right p _)))

/-- S_(m+1)(p + 1) = S_m(p) + S_m(p + 2). -/
theorem S_succ (k R m p : Nat) : S k R (m + 1) (p + 1) = S k R m p + S k R m (p + 2) := by
  show sN _ R = sN _ R + sN _ R
  rw [← sN_add]
  exact sN_congr _ _ (fun r => by
    rw [show p + 1 + r * (k + k + 4) = (p + r * (k + k + 4)) + 1 by lib_nat, Bf_succ_succ,
      show p + r * (k + k + 4) + 2 = p + 2 + r * (k + k + 4) by lib_nat, Nat.add_comm]) R

theorem images_base (k R : Nat) (hR : 1 ≤ R * (k + k + 4)) : ∀ n l, n + l = k + 1 → W k 0 n + S k R 0 (k + 1 + l) = S k R 0 n
  | 0, l, _ => by
    rw [S_far k R 0 (k + 1 + l) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) (Nat.le_add_right _ _))]
    match R, hR with
    | 0, hR => rw [Nat.zero_mul] at hR; exact absurd hR (Nat.not_succ_le_zero 0)
    | R' + 1, _ =>
      show 1 + 0 = sN (fun r => Bf 0 (0 + r * (k + k + 4))) (R' + 1)
      rw [sN_front, show 0 + 0 * (k + k + 4) = 0 by lib_nat]
      show 1 + 0 = 1 + sN (fun r => Bf 0 (0 + (r + 1) * (k + k + 4))) R'
      rw [sN_zero _ R' (fun r _ => by
        rw [show 0 + (r + 1) * (k + k + 4) = (r * (k + k + 4) + k + k + 3) + 1 by lib_nat]; rfl)]
  | n + 1, l, _ => by
    rw [S_far k R 0 (k + 1 + l) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) (Nat.le_add_right _ _)),
      S_far k R 0 (n + 1) (Nat.zero_lt_succ n)]
    rfl

/-- **Method of images: m + 1 ≤ R L and n + l = k + 1 imply W_k(m, n) + S_m(k + 1 + l) = S_m(n).** -/
theorem images (k R : Nat) : ∀ m, m + 1 ≤ R * (k + k + 4) → ∀ n l, n + l = k + 1 → W k m n + S k R m (k + 1 + l) = S k R m n
  | 0, hR, n, l, h => images_base k R hR n l h
  | m + 1, hR, n, l, hl => by
    have hR' : m + 1 ≤ R * (k + k + 4) := Nat.le_of_succ_le hR
    match n, l, hl with
    | n, 0, hl =>
      have e : n = k + 1 := hl
      rw [e, W_top k (m + 1) (k + 1) (Nat.lt_succ_self k)]
      show 0 + S k R (m + 1) (k + 1 + 0) = S k R (m + 1) (k + 1)
      rw [Nat.zero_add]
    | 0, l + 1, hl =>
      have el : l = k := Nat.succ.inj ((Nat.zero_add (l + 1)).symm.trans hl)
      subst el
      have ih := images l R m hR' 1 l (by lib_nat)
      rw [W_succ0, show l + 1 + (l + 1) = (l + l + 1) + 1 by lib_nat, S_succ]
      match R, hR with
      | 0, hR => rw [Nat.zero_mul] at hR; exact absurd hR (Nat.not_succ_le_zero _)
      | R' + 1, hR =>
        have top : Bf m (l + l + 1 + 2 + R' * (l + l + 4)) = 0 :=
          Bf_far m _ (by
            have : m + 1 + 1 ≤ (l + l + 1 + 2 + R' * (l + l + 4)) + 1 := by
              rw [show l + l + 1 + 2 + R' * (l + l + 4) + 1 = (R' + 1) * (l + l + 4) by lib_nat]; exact hR
            exact Nat.le_of_succ_le_succ this)
        have s3 : S l (R' + 1) m (l + l + 1 + 2) = sN (fun r => Bf m (l + l + 1 + 2 + r * (l + l + 4))) R' := by
          show sN _ R' + Bf m (l + l + 1 + 2 + R' * (l + l + 4)) = _
          rw [top]; rfl
        have s0 : S l (R' + 1) (m + 1) 0
            = Bf m 1 + (sN (fun r => Bf m (1 + (r + 1) * (l + l + 4))) R' + sN (fun r => Bf m (l + l + 1 + 2 + r * (l + l + 4))) R') := by
          show sN _ (R' + 1) = _
          rw [sN_front, ← sN_add, show 0 + 0 * (l + l + 4) = 0 by lib_nat]
          show Bf m 1 + _ = _
          rw [sN_congr _ (fun r => Bf m (1 + (r + 1) * (l + l + 4)) + Bf m (l + l + 1 + 2 + r * (l + l + 4))) (fun r => by
            rw [show 0 + (r + 1) * (l + l + 4) = (r * (l + l + 4) + l + l + 3) + 1 by lib_nat, Bf_succ_succ,
              show r * (l + l + 4) + l + l + 3 + 2 = 1 + (r + 1) * (l + l + 4) by lib_nat,
              show r * (l + l + 4) + l + l + 3 = l + l + 1 + 2 + r * (l + l + 4) by lib_nat]) R']
        have s1 : S l (R' + 1) m 1 = Bf m 1 + sN (fun r => Bf m (1 + (r + 1) * (l + l + 4))) R' := by
          show sN _ (R' + 1) = _
          rw [sN_front, show 1 + 0 * (l + l + 4) = 1 by lib_nat]
        rw [s3, s0]
        rw [show l + 1 + l = l + l + 1 by lib_nat, s1] at ih
        rw [← Nat.add_assoc, ← Nat.add_assoc, ← ih]
    | n + 1, l + 1, hl =>
      have hk : n + 1 ≤ k := by
        have : n + 1 + 1 ≤ k + 1 := by rw [← hl, show n + 1 + (l + 1) = n + 1 + 1 + l by lib_nat]; exact Nat.le_add_right _ _
        exact Nat.le_of_succ_le_succ this
      have ih1 := images k R m hR' n (l + 2) (by rw [← hl]; lib_nat)
      have ih2 := images k R m hR' (n + 2) l (by rw [← hl]; lib_nat)
      rw [W_succ k m n hk, show k + 1 + (l + 1) = (k + 1 + l) + 1 by lib_nat, S_succ, S_succ,
        show k + 1 + l + 2 = k + 1 + (l + 2) by lib_nat, ← ih1, ← ih2]
      generalize W k m n = a; generalize W k m (n + 2) = b
      generalize S k R m (k + 1 + l) = c; generalize S k R m (k + 1 + (l + 2)) = d
      lib_nat

/-- **n = 0 form.** -/
theorem images0 (k R m : Nat) (hm : m + 1 ≤ R * (k + k + 4)) :
    W k m 0 + sN (fun r => Bf m (k + k + 2 + r * (k + k + 4))) R = sN (fun r => Bf m (0 + r * (k + k + 4))) R := by
  have h := images k R m hm 0 (k + 1) (by lib_nat)
  rw [show k + 1 + (k + 1) = k + k + 2 by lib_nat] at h
  exact h

/-- **Two images: m + 1 ≤ 2L and n + l = k.** -/
theorem images_two (k m : Nat) (hm : m + 1 ≤ 2 * (k + k + 4)) (n l : Nat) (h : n + l = k) :
    W k m n + (Bf m (k + 2 + l) + Bf m (k + 2 + l + (k + k + 4)))
      = Bf m n + Bf m (n + (k + k + 4)) := by
  have i := images k 2 m hm n (l + 1) (by rw [← h]; lib_nat)
  have a : S k 2 m (k + 1 + (l + 1)) = Bf m (k + 2 + l) + Bf m (k + 2 + l + (k + k + 4)) := by
    show 0 + Bf m (k + 1 + (l + 1) + 0 * (k + k + 4)) + Bf m (k + 1 + (l + 1) + 1 * (k + k + 4)) = _
    rw [show k + 1 + (l + 1) + 0 * (k + k + 4) = k + 2 + l by lib_nat,
      show k + 1 + (l + 1) + 1 * (k + k + 4) = k + 2 + l + (k + k + 4) by lib_nat, Nat.zero_add]
  have b : S k 2 m n = Bf m n + Bf m (n + (k + k + 4)) := by
    show 0 + Bf m (n + 0 * (k + k + 4)) + Bf m (n + 1 * (k + k + 4)) = _
    rw [show n + 0 * (k + k + 4) = n by lib_nat, show n + 1 * (k + k + 4) = n + (k + k + 4) by lib_nat, Nat.zero_add]
  rw [a, b] at i; exact i

/-- **Spot checks: W_1(12, 0) = 1 and W_2(10, 0) = 16 from walk counts and images agree.** -/
theorem images_check : W 1 12 0 = 1 ∧ Bf 12 0 + Bf 12 6 + Bf 12 12 = 1 + Bf 12 4 + Bf 12 10 ∧ W 2 10 0 = 16 := by
  decide

end LibSU2WalkImages

#print axioms LibSU2WalkImages.sN_add
#print axioms LibSU2WalkImages.sN_congr
#print axioms LibSU2WalkImages.sN_zero
#print axioms LibSU2WalkImages.sN_front
#print axioms LibSU2WalkImages.S_far
#print axioms LibSU2WalkImages.S_succ
#print axioms LibSU2WalkImages.images_base
#print axioms LibSU2WalkImages.images
#print axioms LibSU2WalkImages.images0
#print axioms LibSU2WalkImages.images_two
#print axioms LibSU2WalkImages.images_check
