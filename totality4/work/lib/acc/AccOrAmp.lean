import lib.acc.AccOrApprox
/-
  lib/acc/AccOrAmp.lean — T46 shared library, P vs NP cell 5' (round 435, approximating OR mod 3, part 2: t seeds).
  A seed is a list of t subsets; allsumT t n F sums over all of them (2^{tn} seeds, totT). For an input x with some
  x_j = 1, the seeds whose t subset sums are all ≡ 0 mod 3 number at most totT / 2^t (amp_bound, from or_half and
  the product form allsum_mulc). The approximator orA ss x = 1 + 2 * prod_r (1 + 2 (S_r x)^2) mod 3 is 0 when x = 0
  (orA_zero) and 1 when some S_r x ≢ 0 mod 3 (orA_good); so it equals OR(x) except on the bad seeds of x.
    allsum_mulc, allsumT_mul, allsumT_one, amp_bound, sq3_zero, sq3_one, pq_one, orA_zero, pq_zero, orA_good
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccOrAmp
open LibMod
open LibAccDep2Sep (gsum)
open LibAccOrApprox (allsum lsum bad allsum_congr allsum_le or_half)

def allsumT (n : Nat) : Nat → (List (Nat → Bool) → Nat) → Nat
  | 0, F => F []
  | t + 1, F => allsum n (fun s => allsumT n t (fun ss => F (s :: ss)))

/-- seeds whose subset sums (plus 0) are all ≡ 0 mod 3. -/
def allBad (x : Nat → Bool) (n : Nat) : List (Nat → Bool) → Nat
  | [] => 1
  | s :: ss => cond (Nat.beq (md 3 (lsum s x n + 0)) 0) 1 0 * allBad x n ss

theorem allsum_mulc : ∀ (n : Nat) (f : (Nat → Bool) → Nat) (C : Nat), allsum n (fun s => f s * C) = allsum n f * C
  | 0, _, _ => rfl
  | n + 1, f, C => by
    show allsum n (fun s => f (LibAccDeg3.upd s n false) * C) + allsum n (fun s => f (LibAccDeg3.upd s n true) * C)
      = (allsum n (fun s => f (LibAccDeg3.upd s n false)) + allsum n (fun s => f (LibAccDeg3.upd s n true))) * C
    rw [allsum_mulc n _ C, allsum_mulc n _ C]
    generalize allsum n (fun s => f (LibAccDeg3.upd s n false)) = a
    generalize allsum n (fun s => f (LibAccDeg3.upd s n true)) = b
    lib_nat

theorem allsumT_mul (n : Nat) (x : Nat → Bool) : ∀ t,
    allsumT n (t + 1) (allBad x n) = bad n x 0 * allsumT n t (allBad x n) := fun t => by
  show allsum n (fun s => allsumT n t (fun ss => allBad x n (s :: ss))) = _
  have : ∀ s, allsumT n t (fun ss => allBad x n (s :: ss))
      = cond (Nat.beq (md 3 (lsum s x n + 0)) 0) 1 0 * allsumT n t (allBad x n) := by
    intro s
    exact allsumT_smul n t _ (allBad x n)
  rw [allsum_congr n _ _ this, allsum_mulc]
  rfl
where
  allsumT_smul (n : Nat) : ∀ (t c : Nat) (G : List (Nat → Bool) → Nat),
      allsumT n t (fun ss => c * G ss) = c * allsumT n t G
    | 0, _, _ => rfl
    | t + 1, c, G => by
      show allsum n (fun s => allsumT n t (fun ss => c * G (s :: ss))) = c * allsum n (fun s => allsumT n t (fun ss => G (s :: ss)))
      rw [allsum_congr n _ (fun s => allsumT n t (fun ss => G (s :: ss)) * c)
        (fun s => (allsumT_smul n t c _).trans (Nat.mul_comm _ _)), allsum_mulc, Nat.mul_comm]

theorem allsumT_one (n : Nat) : ∀ t, allsumT n (t + 1) (fun _ => 1) = 2 ^ n * allsumT n t (fun _ => 1)
  | t => by
    show allsum n (fun _ => allsumT n t (fun _ => 1)) = _
    rw [allsum_congr n _ (fun _ => 1 * allsumT n t (fun _ => 1)) (fun _ => (Nat.one_mul _).symm), allsum_mulc,
      LibAccOrApprox.allsum_one]

/-- **t seeds: the bad seeds of a nonzero input are at most a 2^{-t} fraction.** -/
theorem amp_bound (n : Nat) (x : Nat → Bool) (j : Nat) (hj : j < n) (hx : x j = true) :
    ∀ t, 2 ^ t * allsumT n t (allBad x n) ≤ allsumT n t (fun _ => 1)
  | 0 => Nat.le_refl 1
  | t + 1 => by
    rw [allsumT_mul, allsumT_one]
    have h1 := or_half n x 0 j hj hx
    have h2 := amp_bound n x j hj hx t
    have : 2 ^ (t + 1) * (bad n x 0 * allsumT n t (allBad x n))
        = (2 * bad n x 0) * (2 ^ t * allsumT n t (allBad x n)) := by
      show 2 ^ t * 2 * (bad n x 0 * allsumT n t (allBad x n)) = _
      generalize 2 ^ t = p
      generalize bad n x 0 = b
      generalize allsumT n t (allBad x n) = a
      lib_nat
    rw [this]
    exact Nat.mul_le_mul h1 h2

theorem sq3_zero (a : Nat) (h : md 3 a = 0) : md 3 (a * a) = 0 := by
  rw [md_mul (by decide : 0 < 3), h]; rfl

theorem sq3_one (a : Nat) (h : Nat.beq (md 3 a) 0 = false) : md 3 (a * a) = 1 := by
  rw [md_mul (by decide : 0 < 3)]
  match e : md 3 a, md_lt (by decide : 0 < 3) a with
  | 0, _ => rw [e] at h; exact Bool.noConfusion h
  | 1, _ => rfl
  | 2, _ => rfl
  | k + 3, l => exact absurd l (Nat.not_lt_of_le (Nat.le_add_left 3 k))

/-- the product prod_r (1 + 2 (S_r x)^2). -/
def pq (x : Nat → Bool) (n : Nat) : List (Nat → Bool) → Nat
  | [] => 1
  | s :: ss => (1 + 2 * (lsum s x n * lsum s x n)) * pq x n ss

/-- the approximator of OR. -/
def orA (x : Nat → Bool) (n : Nat) (ss : List (Nat → Bool)) : Nat := md 3 (1 + 2 * pq x n ss)

theorem pq_one (x : Nat → Bool) (n : Nat) (h : ∀ s, md 3 (lsum s x n) = 0) : ∀ ss, md 3 (pq x n ss) = 1
  | [] => rfl
  | s :: ss => by
    show md 3 ((1 + 2 * (lsum s x n * lsum s x n)) * pq x n ss) = 1
    rw [md_mul (by decide : 0 < 3), pq_one x n h ss, md_add (by decide : 0 < 3), md_mul (by decide : 0 < 3) 2,
      sq3_zero _ (h s)]
    rfl

/-- **On x = 0 (all subset sums ≡ 0) the approximator is 0.** -/
theorem orA_zero (x : Nat → Bool) (n : Nat) (h : ∀ s, md 3 (lsum s x n) = 0) (ss : List (Nat → Bool)) :
    orA x n ss = 0 := by
  show md 3 (1 + 2 * pq x n ss) = 0
  rw [md_add (by decide : 0 < 3), md_mul (by decide : 0 < 3) 2, pq_one x n h ss]
  rfl

theorem pq_zero (x : Nat → Bool) (n : Nat) : ∀ ss, allBad x n ss = 0 → md 3 (pq x n ss) = 0
  | [], h => Nat.noConfusion h
  | s :: ss, h => by
    show md 3 ((1 + 2 * (lsum s x n * lsum s x n)) * pq x n ss) = 0
    rw [md_mul (by decide : 0 < 3)]
    cases hb : Nat.beq (md 3 (lsum s x n + 0)) 0 with
    | false =>
      rw [md_add (by decide : 0 < 3), md_mul (by decide : 0 < 3) 2, sq3_one (lsum s x n) hb]
      have e : md 3 (md 3 1 + md 3 (md 3 2 * 1)) = 0 := rfl
      rw [e, Nat.zero_mul]
      rfl
    | true =>
      have h' : allBad x n ss = 0 := by
        have q : cond (Nat.beq (md 3 (lsum s x n + 0)) 0) 1 0 * allBad x n ss = 0 := h
        rw [hb] at q
        exact (Nat.one_mul _).symm.trans q
      rw [pq_zero x n ss h', Nat.mul_zero]
      rfl

/-- **On a good seed (not all sums ≡ 0) the approximator is 1.** -/
theorem orA_good (x : Nat → Bool) (n : Nat) (ss : List (Nat → Bool)) (h : allBad x n ss = 0) : orA x n ss = 1 := by
  show md 3 (1 + 2 * pq x n ss) = 1
  rw [md_add (by decide : 0 < 3), md_mul (by decide : 0 < 3) 2, pq_zero x n ss h]
  rfl

end LibAccOrAmp

#print axioms LibAccOrAmp.allsum_mulc
#print axioms LibAccOrAmp.allsumT_mul
#print axioms LibAccOrAmp.allsumT_one
#print axioms LibAccOrAmp.amp_bound
#print axioms LibAccOrAmp.sq3_zero
#print axioms LibAccOrAmp.sq3_one
#print axioms LibAccOrAmp.pq_one
#print axioms LibAccOrAmp.orA_zero
#print axioms LibAccOrAmp.pq_zero
#print axioms LibAccOrAmp.orA_good
