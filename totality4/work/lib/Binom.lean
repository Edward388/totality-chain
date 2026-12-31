/-
  lib/Binom.lean — T46 shared library, cycle 18: binomial theorem in a commutative ring.

    C n k                    binomial coefficient (defined by Pascal's rule)
    C_zero_right, C_gt, pascal
    castN_add                image of (m + n) = sum of the images
    binom                    (a + b)^n = Σ_{k ≤ n} C(n,k) · a^k · b^(n−k)          (every commutative ring K)
  Sums are LibSum.sum (toSemi K) … (rng (n+1)), powers are LibRing.pw, coefficients are LibRing.castN.
  (FrobChain has only the natural-number version; this one holds in every CRing.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Sum
import lib.IntRing
import lib.Gcd

namespace LibBinom
open DetChain LibRing LibSum

def C : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => C n k + C n (k + 1)

theorem C_zero_right : ∀ n, C n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem C_gt : ∀ n k, C n (n + 1 + k) = 0
  | 0, k => by rw [show 0 + 1 + k = k + 1 by lib_nat]; rfl
  | n + 1, k => by
    rw [show n + 1 + 1 + k = (n + 1 + k) + 1 by lib_nat]
    show C n (n + 1 + k) + C n (n + 1 + k + 1) = 0
    rw [C_gt n k, show n + 1 + k + 1 = n + 1 + (k + 1) by lib_nat, C_gt n (k + 1)]

theorem pascal (n k : Nat) : C (n + 1) (k + 1) = C n k + C n (k + 1) := rfl

/-! ## Natural-number subtraction and list tools -/

theorem sub_add_self : ∀ k d : Nat, (k + d) - k = d
  | 0, d => by rw [FTAChain.nzero_add]; rfl
  | k + 1, d => by
    rw [show k + 1 + d = (k + d) + 1 by lib_nat, LibInt.nsub_succ_succ]
    exact sub_add_self k d

/-- j < n ⇒ n − j = (n − (j+1)) + 1. -/
theorem sub_succ_eq {n j : Nat} (h : j < n) : n - j = (n - (j + 1)) + 1 := by
  obtain ⟨d, hd⟩ := LibGcd.le_dest h
  have hd' : n = (j + 1) + d := hd
  rw [hd', show j + 1 + d = j + (d + 1) by lib_nat, sub_add_self,
    show j + (d + 1) = (j + 1) + d by lib_nat, sub_add_self]

theorem mem_app_single {A : Type} {x y : A} : ∀ {l : List A}, x ∈ l ++ [y] → x ∈ l ∨ x = y
  | [], h => by
    cases h with
    | head => exact Or.inr rfl
    | tail _ h' => exact nomatch h'
  | a :: l, h => by
    cases h with
    | head => exact Or.inl (.head _)
    | tail _ h' => cases mem_app_single h' with
      | inl h1 => exact Or.inl (.tail a h1)
      | inr h2 => exact Or.inr h2

theorem mem_rng : ∀ {n j : Nat}, j ∈ rng n → j < n
  | 0, _, h => nomatch h
  | n + 1, j, h => by
    cases mem_app_single h with
    | inl h1 => exact Nat.le.step (mem_rng h1)
    | inr h2 => rw [h2]; exact Nat.le.refl

/-! ## Binomial theorem -/

section Ring
variable {R : Type} (K : CRing R)

theorem castN_add (m : Nat) : ∀ n, castN K (m + n) = K.add (castN K m) (castN K n)
  | 0 => by show castN K m = K.add (castN K m) K.zero; lib_ring
  | n + 1 => by
    show K.add K.one (castN K (m + n)) = K.add (castN K m) (K.add K.one (castN K n))
    rw [castN_add m n]; lib_ring

/-- The k-th term. -/
def T (a b : R) (n k : Nat) : R := K.mul (castN K (C n k)) (K.mul (pw K a k) (pw K b (n - k)))

/-- New upper term: C n (j+1) a^(j+1) b^(n−j). -/
def U (a b : R) (n j : Nat) : R := K.mul (castN K (C n (j + 1))) (K.mul (pw K a (j + 1)) (pw K b (n - j)))

theorem sum_rng_one (f : Nat → R) : sum (toSemi K) f (rng 1) = f 0 := by
  show K.add (f 0) K.zero = f 0; lib_ring

theorem T_succ (a b : R) (n j : Nat) :
    T K a b (n + 1) (1 + j) = K.add (K.mul (T K a b n j) a) (U K a b n j) := by
  show K.mul (castN K (C (n + 1) (1 + j))) (K.mul (pw K a (1 + j)) (pw K b ((n + 1) - (1 + j))))
    = K.add (K.mul (K.mul (castN K (C n j)) (K.mul (pw K a j) (pw K b (n - j)))) a)
        (K.mul (castN K (C n (j + 1))) (K.mul (K.mul (pw K a j) a) (pw K b (n - j))))
  rw [show 1 + j = j + 1 by lib_nat, LibInt.nsub_succ_succ, pascal, castN_add]
  show K.mul (K.add (castN K (C n j)) (castN K (C n (j + 1)))) (K.mul (K.mul (pw K a j) a) (pw K b (n - j))) = _
  lib_ring

/-- S n · b = b^(n+1) + Σ_{j<n+1} U j. -/
theorem S_mul_b (a b : R) (n : Nat) :
    K.mul (sum (toSemi K) (T K a b n) (rng (n + 1))) b
      = K.add (T K a b (n + 1) 0) (sum (toSemi K) (U K a b n) (rng (n + 1))) := by
  rw [show n + 1 = 1 + n by lib_nat, sum_rng_add, sum_rng_one, show 1 + n = n + 1 by lib_nat,
    sum_rng_succ (toSemi K) (U K a b n) n]
  have hU : U K a b n n = K.zero := by
    show K.mul (castN K (C n (n + 1))) _ = K.zero
    rw [show C n (n + 1) = 0 from C_gt n 0]
    show K.mul K.zero _ = K.zero
    lib_ring
  have h0 : K.mul (T K a b n 0) b = T K a b (n + 1) 0 := by
    show K.mul (K.mul (castN K (C n 0)) (K.mul K.one (pw K b n))) b
      = K.mul (castN K (C (n + 1) 0)) (K.mul K.one (K.mul (pw K b n) b))
    rw [C_zero_right, C_zero_right]; lib_ring
  have hrest : K.mul (sum (toSemi K) (fun j => T K a b n (1 + j)) (rng n)) b = sum (toSemi K) (U K a b n) (rng n) := by
    rw [show K.mul (sum (toSemi K) (fun j => T K a b n (1 + j)) (rng n)) b
        = sum (toSemi K) (fun j => K.mul (T K a b n (1 + j)) b) (rng n) from sum_mul (toSemi K) b _ _]
    apply sum_ext_mem (toSemi K)
    intro j hj
    have hjn := mem_rng hj
    show K.mul (K.mul (castN K (C n (1 + j))) (K.mul (pw K a (1 + j)) (pw K b (n - (1 + j))))) b
      = K.mul (castN K (C n (j + 1))) (K.mul (pw K a (j + 1)) (pw K b (n - j)))
    rw [show 1 + j = j + 1 by lib_nat, sub_succ_eq hjn]
    show _ = K.mul (castN K (C n (j + 1))) (K.mul (pw K a (j + 1)) (K.mul (pw K b (n - (j + 1))) b))
    lib_ring
  show K.mul (K.add (T K a b n 0) (sum (toSemi K) (fun j => T K a b n (1 + j)) (rng n))) b
    = K.add (T K a b (n + 1) 0) (K.add (sum (toSemi K) (U K a b n) (rng n)) (U K a b n n))
  rw [hU, ← h0, ← hrest]
  lib_ring

/-- **Binomial theorem.** (a + b)^n = Σ_{k ≤ n} C(n,k) a^k b^(n−k). -/
theorem binom (a b : R) : ∀ n, pw K (K.add a b) n = sum (toSemi K) (T K a b n) (rng (n + 1))
  | 0 => by
    show K.one = K.add (K.mul (K.add K.one K.zero) (K.mul K.one K.one)) K.zero
    lib_ring
  | n + 1 => by
    show K.mul (pw K (K.add a b) n) (K.add a b) = sum (toSemi K) (T K a b (n + 1)) (rng (n + 1 + 1))
    rw [binom a b n]
    rw [show n + 1 + 1 = 1 + (n + 1) by lib_nat]
    rw [sum_rng_add (toSemi K) (T K a b (n + 1)) 1 (n + 1), sum_rng_one,
      sum_ext (toSemi K) _ _ (T_succ K a b n)]
    rw [show sum (toSemi K) (fun j => K.add (K.mul (T K a b n j) a) (U K a b n j)) (rng (n + 1))
        = K.add (sum (toSemi K) (fun j => K.mul (T K a b n j) a) (rng (n + 1))) (sum (toSemi K) (U K a b n) (rng (n + 1)))
        from sum_add (toSemi K) _ _ _]
    rw [show sum (toSemi K) (fun j => K.mul (T K a b n j) a) (rng (n + 1))
        = K.mul (sum (toSemi K) (T K a b n) (rng (n + 1))) a from (sum_mul (toSemi K) a _ _).symm]
    show _ = K.add (T K a b (n + 1) 0) (K.add (K.mul (sum (toSemi K) (T K a b n) (rng (n + 1))) a) (sum (toSemi K) (U K a b n) (rng (n + 1))))
    have hb := S_mul_b K a b n
    calc K.mul (sum (toSemi K) (T K a b n) (rng (n + 1))) (K.add a b)
        = K.add (K.mul (sum (toSemi K) (T K a b n) (rng (n + 1))) a) (K.mul (sum (toSemi K) (T K a b n) (rng (n + 1))) b) := by
          lib_ring
      _ = _ := by rw [hb]; lib_ring

end Ring

end LibBinom

#print axioms LibBinom.C_gt
#print axioms LibBinom.binom

#print axioms LibBinom.C_zero_right
#print axioms LibBinom.pascal
#print axioms LibBinom.sub_add_self
#print axioms LibBinom.sub_succ_eq
#print axioms LibBinom.mem_app_single
#print axioms LibBinom.mem_rng
#print axioms LibBinom.castN_add
#print axioms LibBinom.sum_rng_one
#print axioms LibBinom.T_succ
#print axioms LibBinom.S_mul_b
