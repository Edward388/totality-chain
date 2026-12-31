/-
  lib/TPHomogOnes.lean — T46 shared library, cycle 768 (G681): h_k(1, …, 1) = C(n + k − 1, k).

    pw_one         1^i = 1
    C_self         C(n, n) = 1
    cv_ones_C      Σ_{j≤k} C(n + j, j) = C(n + 1 + k, k)   (hockey stick, via castN)
    h_ones         h_k(1, …, 1) (n+1 ones) = C(n + k, k)
  Lean 4 core only, no axioms.
-/
import lib.TPSymHomog

namespace LibTPHomogOnes
open DetChain LibRing LibNewton LibBinom

variable {R : Type} (K : CRing R)

theorem pw_one : ∀ i, pw K K.one i = K.one
  | 0 => rfl
  | i + 1 => by show K.mul (pw K K.one i) K.one = K.one; rw [pw_one i]; lib_ring

theorem C_self : ∀ n, C n n = 1
  | 0 => rfl
  | n + 1 => by show C n n + C n (n + 1 + 0) = 1; rw [C_self n, C_gt n 0]

theorem cv_ones_C (n : Nat) : ∀ k, cv K (fun _ => K.one) (fun j => castN K (C (n + j) j)) k = castN K (C (n + 1 + k) k)
  | 0 => by
    show K.mul K.one (castN K (C (n + 0) 0)) = castN K (C (n + 1 + 0) 0)
    rw [C_zero_right, C_zero_right]; generalize castN K 1 = a; lib_ring
  | k + 1 => by
    show K.add (K.mul K.one (castN K (C (n + (k + 1)) (k + 1)))) (cv K (fun _ => K.one) (fun j => castN K (C (n + j) j)) k)
      = castN K (C (n + 1 + k) k + C (n + 1 + k) (k + 1))
    rw [cv_ones_C n k, castN_add, show n + (k + 1) = n + 1 + k from (Nat.succ_add n k).symm]
    generalize castN K (C (n + 1 + k) (k + 1)) = a; generalize castN K (C (n + 1 + k) k) = b; lib_ring

/-- **h_k(1, …, 1) = C(n + k, k)  (n + 1 ones).** -/
theorem h_ones : ∀ n k, LibTPHomog.hseq K (fun _ => K.one) (n + 1) k = castN K (C (n + k) k)
  | 0, k => by
    show cv K (pw K K.one) (LibCvAlg.dl K K.one) k = castN K (C (0 + k) k)
    rw [LibCvAlg.cv_dl_r, pw_one, Nat.zero_add, C_self]; show K.mul K.one K.one = K.add K.one K.zero; lib_ring
  | n + 1, k => by
    show cv K (pw K K.one) (LibTPHomog.hseq K (fun _ => K.one) (n + 1)) k = castN K (C (n + 1 + k) k)
    rw [cv_ext K k (pw K K.one) (fun _ => K.one) _ (fun j => castN K (C (n + j) j)) (pw_one K) (h_ones n)]
    exact cv_ones_C K n k

end LibTPHomogOnes

#print axioms LibTPHomogOnes.h_ones

#print axioms LibTPHomogOnes.pw_one
#print axioms LibTPHomogOnes.C_self
#print axioms LibTPHomogOnes.cv_ones_C
