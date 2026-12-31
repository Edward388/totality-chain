/-
  lib/DetPoly.lean — T46 shared library, cycle 615 (G363): expansion of det(A + xB) in all degrees.

  Any commutative ring, A, B any n×n:
    D k n A B x    D 0 = det(A + xB),  D (k+1) (n+1) = Σ_j sg_j (B₀ⱼ D_k(minor) + A₀ⱼ D_{k+1}(minor))
    D_split        D_k(x) = D_k(0) + x·D_{k+1}(x)
    det_poly_N     det(A + xB) = Σ_{k<N} x^k D_k(A, B, 0) + x^N D_N(A, B, x)     (all N)
    D_vanish       k > n ⇒ D_k n A B x = 0
    det_poly       det(A + xB) = Σ_{k ≤ n} x^k D_k(A, B, 0)                       (exact polynomial)
  (D 1 = DetPert.dq, D 2 = DetPert2.dq2. Characteristic polynomial coefficients: det(I − xM) = Σ x^k D_k(I, −M, 0).)
  Lean 4 core only, no axioms.
-/
import lib.DqRows

namespace LibDetPoly
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetPert

variable {R : Type} (K : CRing R)

def Dn : Nat → (Nat → Nat → R) → (Nat → Nat → R) → R → Nat → R
  | 0, A, B, x, 0 => det K 0 (pl K A B x)
  | 0, _, _, _, _ + 1 => K.zero
  | n + 1, A, B, x, 0 => det K (n + 1) (pl K A B x)
  | n + 1, A, B, x, k + 1 => sum (toSemi K) (fun j => K.mul (sg K j)
      (K.add (K.mul (B 0 j) (Dn n (minor A j) (minor B j) x k)) (K.mul (A 0 j) (Dn n (minor A j) (minor B j) x (k + 1))))) (rng (n + 1))

def D (k n : Nat) (A B : Nat → Nat → R) (x : R) : R := Dn K n A B x k

theorem D_zero (n : Nat) (A B : Nat → Nat → R) (x : R) : D K 0 n A B x = det K n (pl K A B x) := by
  cases n <;> rfl

theorem D_split : ∀ (n k : Nat) (A B : Nat → Nat → R) (x : R),
    D K k n A B x = K.add (D K k n A B K.zero) (K.mul x (D K (k + 1) n A B x))
  | 0, 0, _, _, x => by show K.one = K.add K.one (K.mul x K.zero); lib_ring
  | 0, k + 1, _, _, x => by show K.zero = K.add K.zero (K.mul x K.zero); lib_ring
  | n + 1, 0, A, B, x => by
    rw [D_zero K (n + 1) A B x, D_zero K (n + 1) A B K.zero]
    show sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (K.add (A 0 j) (K.mul x (B 0 j)))) (det K n (pl K (minor A j) (minor B j) x))) (rng (n + 1))
      = K.add (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (K.add (A 0 j) (K.mul K.zero (B 0 j)))) (det K n (pl K (minor A j) (minor B j) K.zero))) (rng (n + 1)))
          (K.mul x (sum (toSemi K) (fun j => K.mul (sg K j)
            (K.add (K.mul (B 0 j) (D K 0 n (minor A j) (minor B j) x)) (K.mul (A 0 j) (D K 1 n (minor A j) (minor B j) x)))) (rng (n + 1))))
    refine Eq.trans (sum_ext (toSemi K) _ (fun j => K.add (K.mul (K.mul (sg K j) (K.add (A 0 j) (K.mul K.zero (B 0 j)))) (det K n (pl K (minor A j) (minor B j) K.zero)))
        (K.mul x (K.mul (sg K j) (K.add (K.mul (B 0 j) (D K 0 n (minor A j) (minor B j) x)) (K.mul (A 0 j) (D K 1 n (minor A j) (minor B j) x)))))) (fun j => by
      have e := D_split n 0 (minor A j) (minor B j) x
      rw [D_zero, D_zero] at e
      rw [D_zero]
      generalize D K 1 n (minor A j) (minor B j) x = q at e ⊢
      generalize det K n (pl K (minor A j) (minor B j) K.zero) = d0 at e ⊢
      generalize det K n (pl K (minor A j) (minor B j) x) = d at e ⊢
      subst e
      generalize sg K j = s; generalize A 0 j = a; generalize B 0 j = b
      lib_ring) _) ?_
    refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _) ?_
    exact congrArg (K.add _) (mul_sum (toSemi K) x _ _).symm
  | n + 1, k + 1, A, B, x => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (D K k n (minor A j) (minor B j) x)) (K.mul (A 0 j) (D K (k + 1) n (minor A j) (minor B j) x)))) (rng (n + 1))
      = K.add (sum (toSemi K) (fun j => K.mul (sg K j)
          (K.add (K.mul (B 0 j) (D K k n (minor A j) (minor B j) K.zero)) (K.mul (A 0 j) (D K (k + 1) n (minor A j) (minor B j) K.zero)))) (rng (n + 1)))
          (K.mul x (sum (toSemi K) (fun j => K.mul (sg K j)
            (K.add (K.mul (B 0 j) (D K (k + 1) n (minor A j) (minor B j) x)) (K.mul (A 0 j) (D K (k + 2) n (minor A j) (minor B j) x)))) (rng (n + 1))))
    refine Eq.trans (sum_ext (toSemi K) _ (fun j => K.add (K.mul (sg K j)
          (K.add (K.mul (B 0 j) (D K k n (minor A j) (minor B j) K.zero)) (K.mul (A 0 j) (D K (k + 1) n (minor A j) (minor B j) K.zero))))
        (K.mul x (K.mul (sg K j) (K.add (K.mul (B 0 j) (D K (k + 1) n (minor A j) (minor B j) x)) (K.mul (A 0 j) (D K (k + 2) n (minor A j) (minor B j) x)))))) (fun j => by
      have e1 := D_split n k (minor A j) (minor B j) x
      have e2 := D_split n (k + 1) (minor A j) (minor B j) x
      generalize D K (k + 2) n (minor A j) (minor B j) x = r2 at e2 ⊢
      generalize D K (k + 1) n (minor A j) (minor B j) K.zero = r1 at e2 ⊢
      generalize D K (k + 1) n (minor A j) (minor B j) x = q1 at e1 e2 ⊢
      generalize D K k n (minor A j) (minor B j) K.zero = q0 at e1 ⊢
      generalize D K k n (minor A j) (minor B j) x = q at e1 ⊢
      subst e1; subst e2
      generalize sg K j = s; generalize A 0 j = a; generalize B 0 j = b
      lib_ring) _) ?_
    refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _) ?_
    exact congrArg (K.add _) (mul_sum (toSemi K) x _ _).symm

/-- **det(A + xB) = Σ_{k<N} x^k D_k(0) + x^N D_N(x).** -/
theorem det_poly_N (n : Nat) (A B : Nat → Nat → R) (x : R) : ∀ N,
    det K n (pl K A B x) = K.add (sum (toSemi K) (fun k => K.mul (pw K x k) (D K k n A B K.zero)) (rng N)) (K.mul (pw K x N) (D K N n A B x))
  | 0 => by
    rw [D_zero]
    show det K n (pl K A B x) = K.add K.zero (K.mul K.one (det K n (pl K A B x))); lib_ring
  | N + 1 => by
    refine Eq.trans (det_poly_N n A B x N) ?_
    rw [D_split K n N A B x, sum_rng_succ]
    show _ = K.add (K.add _ (K.mul (pw K x N) _)) (K.mul (K.mul (pw K x N) x) _)
    generalize sum (toSemi K) (fun k => K.mul (pw K x k) (D K k n A B K.zero)) (rng N) = S
    generalize pw K x N = p; generalize D K N n A B K.zero = d0; generalize D K (N + 1) n A B x = d1
    lib_ring

theorem D_vanish : ∀ (n k : Nat) (A B : Nat → Nat → R) (x : R), n < k → D K k n A B x = K.zero
  | 0, 0, _, _, _, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _, _, _, _ => rfl
  | _ + 1, 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, A, B, x, h => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (D K k n (minor A j) (minor B j) x)) (K.mul (A 0 j) (D K (k + 1) n (minor A j) (minor B j) x)))) (rng (n + 1)) = K.zero
    have hk : n < k := Nat.lt_of_succ_lt_succ h
    refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => by
      rw [D_vanish n k _ _ x hk, D_vanish n (k + 1) _ _ x (Nat.lt_succ_of_lt hk)]
      generalize sg K j = s; lib_ring) _) ?_
    exact sum_zero (toSemi K) _

/-- **det(A + xB) = Σ_{k ≤ n} x^k D_k(A, B, 0).** -/
theorem det_poly (n : Nat) (A B : Nat → Nat → R) (x : R) :
    det K n (pl K A B x) = sum (toSemi K) (fun k => K.mul (pw K x k) (D K k n A B K.zero)) (rng (n + 1)) := by
  rw [det_poly_N K n A B x (n + 1), D_vanish K n (n + 1) A B x (Nat.lt_succ_self n)]
  generalize sum (toSemi K) (fun k => K.mul (pw K x k) (D K k n A B K.zero)) (rng (n + 1)) = S
  lib_ring

end LibDetPoly

#print axioms LibDetPoly.D_split
#print axioms LibDetPoly.det_poly_N
#print axioms LibDetPoly.det_poly

#print axioms LibDetPoly.D_zero
#print axioms LibDetPoly.D_vanish
