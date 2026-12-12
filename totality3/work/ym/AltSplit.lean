/-
  ym/AltSplit — T45, G56e-4b5 (a′): the window alternating sum A_σ as (−1)^σ·(longer sum) + (alternating tail).
  For any f : ℕ → R, with s_k = (−1)^k,  S_σ(f) = f 0 + 2 Σ_{d<σ} s_{d+1} f(d+1)  (= Σ_{|d| ≤ σ} (−1)^d f(|d|)),
  T_σ,n(f) = Σ_{i<n} s_i (f(σ+i+1) − f(σ+i+2)):
      alt_split   s_σ S_σ − f(σ+1) = s_σ S_{σ+n} + T_σ,n + s_{n+1} f(σ+n+1)
  With f(d) = w_d φ(d) and σ + n = N (so f(N+1) = 0 beyond the coefficient list) this is
  A^w_σ = (−1)^σ Full^w + Tail^w of G56e-4b5.
  Lean 4 core only, no axioms.
-/
import ym.TripleA

namespace AltSplit

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R)

/-- s_k = (−1)^k -/
def sgn (k : Nat) : R := pwR K (K.neg K.one) k

/-- S_σ(f) = f 0 + 2 Σ_{d<σ} s_{d+1} f(d+1) -/
def Sm (f : Nat → R) (σ : Nat) : R :=
  K.add (f 0) (K.mul (K.add K.one K.one) (sumN K (fun d => K.mul (sgn K (d + 1)) (f (d + 1))) σ))

/-- T_σ,n(f) = Σ_{i<n} s_i (f(σ+i+1) − f(σ+i+2)) -/
def Tl (f : Nat → R) (σ n : Nat) : R :=
  sumN K (fun i => K.mul (sgn K i) (K.add (f (σ + i + 1)) (K.neg (f (σ + i + 2))))) n

theorem sgn_one : sgn K 1 = K.neg K.one := by
  show K.mul K.one (K.neg K.one) = K.neg K.one
  rw [K.one_mul]

theorem sgn_succ (n : Nat) : sgn K (n + 1) = K.neg (sgn K n) := by
  show K.mul (sgn K n) (K.neg K.one) = K.neg (sgn K n)
  lib_ring

theorem sgn_sq (σ : Nat) : K.mul (sgn K σ) (sgn K σ) = K.one := by
  unfold sgn
  rw [← GKS.pwR_add]
  exact TripleA.pwm_even K σ

theorem sgn_add (a b : Nat) : sgn K (a + b) = K.mul (sgn K a) (sgn K b) := GKS.pwR_add K _ a b

theorem alt_split (f : Nat → R) (σ : Nat) : ∀ n,
    K.add (K.mul (sgn K σ) (Sm K f σ)) (K.neg (f (σ + 1)))
      = K.add (K.add (K.mul (sgn K σ) (Sm K f (σ + n))) (Tl K f σ n)) (K.mul (sgn K (n + 1)) (f (σ + n + 1)))
  | 0 => by
    show _ = K.add (K.add (K.mul (sgn K σ) (Sm K f σ)) K.zero) (K.mul (sgn K 1) (f (σ + 1)))
    rw [sgn_one]
    lib_ring
  | n + 1 => by
    rw [alt_split f σ n]
    have s1 : sgn K (σ + n + 1) = K.mul (sgn K σ) (sgn K (n + 1)) := sgn_add K σ (n + 1)
    have s3 : sgn K (n + 1 + 1) = sgn K n := by
      rw [sgn_succ, sgn_succ]
      lib_ring
    show K.add (K.add (K.mul (sgn K σ) (K.add (f 0) (K.mul (K.add K.one K.one)
          (sumN K (fun d => K.mul (sgn K (d + 1)) (f (d + 1))) (σ + n))))) (Tl K f σ n))
          (K.mul (sgn K (n + 1)) (f (σ + n + 1)))
      = K.add (K.add (K.mul (sgn K σ) (K.add (f 0) (K.mul (K.add K.one K.one)
          (K.add (sumN K (fun d => K.mul (sgn K (d + 1)) (f (d + 1))) (σ + n))
            (K.mul (sgn K (σ + n + 1)) (f (σ + n + 1)))))))
          (K.add (Tl K f σ n) (K.mul (sgn K n) (K.add (f (σ + n + 1)) (K.neg (f (σ + n + 2)))))))
          (K.mul (sgn K (n + 1 + 1)) (f (σ + n + 2)))
    rw [s1, s3, sgn_succ K n]
    have s2 := sgn_sq K σ
    generalize sumN K (fun d => K.mul (sgn K (d + 1)) (f (d + 1))) (σ + n) = A
    generalize Tl K f σ n = B
    generalize f (σ + n + 1) = a
    generalize f (σ + n + 2) = b
    generalize f 0 = c
    generalize sgn K n = t
    generalize sgn K σ = u at s2 ⊢
    have hz : K.add K.one (K.neg (K.mul u u)) = K.zero := by rw [s2]; lib_ring
    have e : K.add (K.add (K.mul u (K.add c (K.mul (K.add K.one K.one) A))) B) (K.mul (K.neg t) a)
        = K.add (K.add (K.add (K.mul u (K.add c (K.mul (K.add K.one K.one) (K.add A (K.mul (K.mul u (K.neg t)) a)))))
            (K.add B (K.mul t (K.add a (K.neg b))))) (K.mul t b))
          (K.mul (K.neg (K.mul (K.add K.one K.one) (K.mul t a))) (K.add K.one (K.neg (K.mul u u)))) := by
      lib_ring
    rw [e, hz]
    lib_ring

end AltSplit

#print axioms AltSplit.sgn_one
#print axioms AltSplit.sgn_succ
#print axioms AltSplit.sgn_sq
#print axioms AltSplit.sgn_add
#print axioms AltSplit.alt_split
