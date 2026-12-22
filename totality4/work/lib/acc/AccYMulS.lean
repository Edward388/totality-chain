import lib.acc.AccYSupp
import lib.acc.AccYComm
/-
  lib/acc/AccYMulS.lean — T46 shared library, P vs NP cell 5' (round 445, Smolensky lemma part 9: products).
  YSL n k f: like YS, with coefficients reading only the first n positions. Products add support degrees:
  YSL n k f → YSL n l g → YSL n (k + l) (f g) (ysl_mul), with coefficients e(U) = sum_S c(S) d(U xor S); the proof
  multiplies the expansions, uses y_S y_T = y_(S xor T), shifts the inner sum (xor_shift) and exchanges the sums.
  Also ysl_ys, ysl_add, ysl_const.
    sz_congr, add_le_cancel, term_mul, ysl_ys, ysl_add, ysl_const, ysl_mul
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccYMulS
open LibMod
open LibAccOrApprox (allsum allsum_congr allsum_add)
open LibAccOrAmp (allsum_mulc)
open LibAccYExp (yv ymon Low)
open LibAccYMul (ymon_congr ymon_mul)
open LibAccYFold (sz allsum_mdc ble_false)
open LibAccYSupp (YS allsum_md0 ble_false_of)
open LibAccYComm (allsum_comm xor_shift sz_tri)

def YSL (n k : Nat) (f : (Nat → Bool) → Nat) : Prop :=
  ∃ c : (Nat → Bool) → Nat, Low n c ∧ (∀ s, Nat.ble (sz s n) k = false → md 3 (c s) = 0) ∧
    ∀ x, md 3 (f x) = md 3 (allsum n (fun s => c s * ymon s x n))

theorem sz_congr (s t : Nat → Bool) : ∀ n, (∀ i, i < n → s i = t i) → sz s n = sz t n
  | 0, _ => rfl
  | n + 1, h => by
    show sz s n + cond (s n) 1 0 = sz t n + cond (t n) 1 0
    rw [sz_congr s t n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem add_le_cancel : ∀ (k a b : Nat), k + a ≤ k + b → a ≤ b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact add_le_cancel k a b (Nat.le_of_succ_le_succ h)

theorem term_mul (a b p q r : Nat) (h : md 3 (p * q) = md 3 r) : md 3 (b * q * (a * p)) = md 3 (a * b * r) := by
  have e : b * q * (a * p) = a * b * (p * q) := by lib_nat
  rw [e, ← md_mul_r (by decide : 0 < 3), h, md_mul_r (by decide : 0 < 3)]

theorem ysl_ys (n k : Nat) (f : (Nat → Bool) → Nat) : YSL n k f → YS n k f
  | ⟨c, _, hc, he⟩ => ⟨c, hc, he⟩

theorem ysl_add (n k : Nat) (f g : (Nat → Bool) → Nat) : YSL n k f → YSL n k g → YSL n k (fun x => f x + g x)
  | ⟨c, lc, hc, he⟩, ⟨d, ld, hd, hg⟩ =>
    ⟨fun s => c s + d s, fun s t e => by
        show c s + d s = c t + d t
        rw [lc s t e, ld s t e], fun s hs => by
      show md 3 (c s + d s) = 0
      rw [md_add (by decide : 0 < 3), hc s hs, hd s hs]
      rfl, fun x => by
      show md 3 (f x + g x) = md 3 (allsum n (fun s => (c s + d s) * ymon s x n))
      rw [allsum_congr n _ (fun s => c s * ymon s x n + d s * ymon s x n) (fun s => by
            generalize c s = a
            generalize d s = b
            generalize ymon s x n = y
            lib_nat),
        allsum_add, md_add (by decide : 0 < 3), he x, hg x, ← md_add (by decide : 0 < 3)]⟩

theorem ysl_const (n a : Nat) : YSL n 0 (fun _ => a) :=
  ⟨fun s => cond (Nat.beq (sz s n) 0) a 0, fun s t e => by
      show cond (Nat.beq (sz s n) 0) a 0 = cond (Nat.beq (sz t n) 0) a 0
      rw [sz_congr s t n e], fun s hs => by
    have h1 := ble_false _ _ hs
    show md 3 (cond (Nat.beq (sz s n) 0) a 0) = 0
    rw [LibAccMod2Affine.beq_ne (Nat.ne_of_gt h1)]
    rfl, fun x => by
    show md 3 a = md 3 (allsum n (fun s => cond (Nat.beq (sz s n) 0) a 0 * ymon s x n))
    rw [LibAccYSupp.const_sum x a n]⟩

/-- **Products add ±1 support degrees.** -/
theorem ysl_mul (n k l : Nat) (f g : (Nat → Bool) → Nat) : YSL n k f → YSL n l g → YSL n (k + l) (fun x => f x * g x)
  | ⟨c, lc, hc, he⟩, ⟨d, ld, hd, hg⟩ => by
    refine ⟨fun U => allsum n (fun S => c S * d (fun i => xor (U i) (S i))), ?_, ?_, ?_⟩
    · intro U U' e
      exact allsum_congr n _ _ (fun S => by
        have : d (fun i => xor (U i) (S i)) = d (fun i => xor (U' i) (S i)) :=
          ld _ _ (fun i hi => by show xor (U i) (S i) = xor (U' i) (S i); rw [e i hi])
        rw [this])
    · intro U hU
      have hU' := ble_false _ _ hU
      apply allsum_md0
      intro S
      cases eS : Nat.ble (sz S n) k with
      | false =>
        rw [md_mul (by decide : 0 < 3), hc S eS, Nat.zero_mul]
        rfl
      | true =>
        have hS : sz S n ≤ k := Nat.le_of_ble_eq_true eS
        have tri := sz_tri S U n
        have e2 : sz (fun i => xor (S i) (U i)) n = sz (fun i => xor (U i) (S i)) n :=
          sz_congr _ _ n (fun i _ => by cases S i <;> cases U i <;> rfl)
        rw [e2] at tri
        have big : k + (l + 1) ≤ k + sz (fun i => xor (U i) (S i)) n := by
          have a1 : k + (l + 1) ≤ sz U n := by
            have : k + (l + 1) = k + l + 1 := by lib_nat
            rw [this]
            exact hU'
          exact Nat.le_trans a1 (Nat.le_trans tri (Nat.add_le_add_right hS _))
        have hd0 := hd _ (ble_false_of _ _ (add_le_cancel k _ _ big))
        rw [md_mul (by decide : 0 < 3), hd0, Nat.mul_zero]
        rfl
    · intro x
      have h3 : (0 : Nat) < 3 := by decide
      have step1 : allsum n (fun S => c S * ymon S x n) * allsum n (fun T => d T * ymon T x n)
          = allsum n (fun S => allsum n (fun T => d T * ymon T x n * (c S * ymon S x n))) := by
        rw [← allsum_mulc n (fun S => c S * ymon S x n)]
        exact allsum_congr n _ _ (fun S => by rw [allsum_mulc, Nat.mul_comm])
      have step2 : md 3 (allsum n (fun S => allsum n (fun T => d T * ymon T x n * (c S * ymon S x n))))
          = md 3 (allsum n (fun S => allsum n (fun T => c S * d T * ymon (fun i => xor (S i) (T i)) x n))) :=
        allsum_mdc n _ _ (fun S => allsum_mdc n _ _ (fun T => term_mul _ _ _ _ _ (ymon_mul S T x n)))
      have step3 : ∀ S, allsum n (fun T => c S * d T * ymon (fun i => xor (S i) (T i)) x n)
          = allsum n (fun U => c S * d (fun i => xor (U i) (S i)) * ymon U x n) := fun S => by
        have hF : Low n (fun T => c S * d T * ymon (fun i => xor (S i) (T i)) x n) := fun T T' e => by
          show c S * d T * ymon (fun i => xor (S i) (T i)) x n = c S * d T' * ymon (fun i => xor (S i) (T' i)) x n
          rw [ld T T' e, ymon_congr _ (fun i => xor (S i) (T' i)) x n (fun i hi => by
            show xor (S i) (T i) = xor (S i) (T' i)
            rw [e i hi])]
        rw [← xor_shift n _ S hF]
        exact allsum_congr n _ _ (fun U => by
          show c S * d (fun i => xor (U i) (S i)) * ymon (fun i => xor (S i) (xor (U i) (S i))) x n = _
          rw [ymon_congr _ U x n (fun i _ => by cases S i <;> cases U i <;> rfl)])
      have step4 : allsum n (fun S => allsum n (fun U => c S * d (fun i => xor (U i) (S i)) * ymon U x n))
          = allsum n (fun U => allsum n (fun S => c S * d (fun i => xor (U i) (S i))) * ymon U x n) := by
        rw [allsum_comm n n]
        exact allsum_congr n _ _ (fun U => allsum_mulc n _ _)
      show md 3 (f x * g x) = _
      rw [md_mul h3, he x, hg x, ← md_mul h3, step1, step2, allsum_congr n _ _ step3, step4]

end LibAccYMulS

#print axioms LibAccYMulS.sz_congr
#print axioms LibAccYMulS.add_le_cancel
#print axioms LibAccYMulS.term_mul
#print axioms LibAccYMulS.ysl_ys
#print axioms LibAccYMulS.ysl_add
#print axioms LibAccYMulS.ysl_const
#print axioms LibAccYMulS.ysl_mul
