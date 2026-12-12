/-
  ym/Homog — T45, G35b-2 (step A1): homogeneous polynomials of degree n as coefficient functions c (coefficient of
  X^m Y^{n−m}), evaluation hev, and the power of a linear form: (pX + qY)^k = hev k (m ↦ C(k,m) p^m q^{k−m}) X Y.
  Any commutative ring. Lean 4 core only, no axioms.
-/
import lib.Binom

namespace Homog

open DetChain LibRing LibSum

variable {R : Type} (K : CRing R)

/-- Σ_{m ≤ n} c_m X^m Y^{n−m} -/
def hev (n : Nat) (c : Nat → R) (X Y : R) : R :=
  sum (toSemi K) (fun m => K.mul (c m) (K.mul (pw K X m) (pw K Y (n - m)))) (rng (n + 1))

/-- coefficients of (pX + qY)^k -/
def linC (k : Nat) (p q : R) (m : Nat) : R := K.mul (castN K (LibBinom.C k m)) (K.mul (pw K p m) (pw K q (k - m)))

theorem pw_mul (a b : R) : ∀ n, pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n)
  | 0 => by show K.one = K.mul K.one K.one; rw [K.one_mul]
  | n + 1 => by
    show K.mul (pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pw K a n) a) (K.mul (pw K b n) b)
    rw [pw_mul a b n]; lib_ring

/-- **power of a linear form as a homogeneous polynomial** -/
theorem lin_pow (k : Nat) (p q X Y : R) :
    pw K (K.add (K.mul p X) (K.mul q Y)) k = hev K k (linC K k p q) X Y := by
  rw [LibBinom.binom K (K.mul p X) (K.mul q Y) k]
  apply sum_ext
  intro m
  show K.mul (castN K (LibBinom.C k m)) (K.mul (pw K (K.mul p X) m) (pw K (K.mul q Y) (k - m))) = _
  unfold linC
  rw [pw_mul, pw_mul]
  generalize pw K p m = A; generalize pw K X m = B; generalize pw K q (k - m) = C; generalize pw K Y (k - m) = D
  lib_ring


theorem ss : ∀ n m : Nat, (n + 1) - (m + 1) = n - m
  | _, 0 => rfl
  | n, m + 1 => by show Nat.pred ((n + 1) - (m + 1)) = Nat.pred (n - m); rw [ss n m]

theorem sub_le_succ {n m : Nat} (h : m < n + 1) : (n + 1) - m = (n - m) + 1 := by
  rw [LibBinom.sub_succ_eq h, ss]

theorem sum_addK {A : Type} (f g : A → R) (l : List A) :
    sum (toSemi K) (fun a => K.add (f a) (g a)) l = K.add (sum (toSemi K) f l) (sum (toSemi K) g l) :=
  sum_add (toSemi K) f g l

theorem sum_mulK {A : Type} (c : R) (f : A → R) (l : List A) :
    K.mul (sum (toSemi K) f l) c = sum (toSemi K) (fun a => K.mul (f a) c) l :=
  sum_mul (toSemi K) c f l

theorem sum_shift (f : Nat → R) (N : Nat) :
    sum (toSemi K) f (rng (N + 1)) = K.add (f 0) (sum (toSemi K) (fun m => f (m + 1)) (rng N)) := by
  have e : N + 1 = 1 + N := by lib_nat
  rw [e, rng_add, sum_append, sum_map, LibBinom.sum_rng_one]
  exact congrArg (K.add (f 0)) (sum_ext (toSemi K) _ _ (fun m => by show f (1 + m) = f (m + 1); rw [show 1 + m = m + 1 by lib_nat]) _)

/-- coefficients of c·(pX + qY) -/
def mulLin (c : Nat → R) (p q : R) : Nat → R
  | 0 => K.mul q (c 0)
  | m + 1 => K.add (K.mul p (c m)) (K.mul q (c (m + 1)))

/-- **multiplying by a linear form** (c supported in [0, n]). -/
theorem hev_mulLin (n : Nat) (c : Nat → R) (hc : c (n + 1) = K.zero) (p q X Y : R) :
    hev K (n + 1) (mulLin K c p q) X Y = K.mul (hev K n c X Y) (K.add (K.mul p X) (K.mul q Y)) := by
  unfold hev
  rw [sum_shift K _ (n + 1)]
  -- left: q c0 Y^{n+1} + Σ_{m≤n} (p c_m + q c_{m+1}) X^{m+1} Y^{n−m}
  have L : sum (toSemi K) (fun m => K.mul (mulLin K c p q (m + 1)) (K.mul (pw K X (m + 1)) (pw K Y ((n + 1) - (m + 1)))))
      (rng (n + 1)) = K.add
        (sum (toSemi K) (fun m => K.mul p (K.mul (c m) (K.mul (pw K X (m + 1)) (pw K Y (n - m))))) (rng (n + 1)))
        (sum (toSemi K) (fun m => K.mul q (K.mul (c (m + 1)) (K.mul (pw K X (m + 1)) (pw K Y (n - m))))) (rng (n + 1))) := by
    rw [← sum_addK]; apply sum_ext; intro m
    show K.mul (K.add (K.mul p (c m)) (K.mul q (c (m + 1)))) (K.mul (pw K X (m + 1)) (pw K Y ((n + 1) - (m + 1)))) = _
    rw [ss]; lib_ring
  rw [L]
  -- right: Σ c_m X^m Y^{n−m} (pX + qY)
  rw [sum_mulK]
  have R1 : sum (toSemi K) (fun m => K.mul (K.mul (c m) (K.mul (pw K X m) (pw K Y (n - m)))) (K.add (K.mul p X) (K.mul q Y)))
      (rng (n + 1)) = K.add
        (sum (toSemi K) (fun m => K.mul p (K.mul (c m) (K.mul (pw K X (m + 1)) (pw K Y (n - m))))) (rng (n + 1)))
        (sum (toSemi K) (fun m => K.mul q (K.mul (c m) (K.mul (pw K X m) (pw K Y ((n + 1) - m))))) (rng (n + 1))) := by
    rw [← sum_addK]; apply sum_ext_mem; intro m hm
    have h := sub_le_succ (LibBinom.mem_rng hm)
    show _ = K.add (K.mul p (K.mul (c m) (K.mul (K.mul (pw K X m) X) (pw K Y (n - m)))))
      (K.mul q (K.mul (c m) (K.mul (pw K X m) (pw K Y ((n + 1) - m)))))
    rw [h]; show _ = K.add _ (K.mul q (K.mul (c m) (K.mul (pw K X m) (K.mul (pw K Y (n - m)) Y)))); lib_ring
  rw [R1]
  -- the q-sum: shift it
  have Q : sum (toSemi K) (fun m => K.mul q (K.mul (c m) (K.mul (pw K X m) (pw K Y ((n + 1) - m))))) (rng (n + 1))
      = K.add (K.mul (mulLin K c p q 0) (K.mul (pw K X 0) (pw K Y ((n + 1) - 0))))
        (sum (toSemi K) (fun m => K.mul q (K.mul (c (m + 1)) (K.mul (pw K X (m + 1)) (pw K Y (n - m))))) (rng (n + 1))) := by
    rw [sum_shift K _ n, sum_rng_succ (toSemi K) _ n]
    have z : K.mul q (K.mul (c (n + 1)) (K.mul (pw K X (n + 1)) (pw K Y (n - n)))) = K.zero := by
      rw [hc]; lib_ring
    rw [z]; show _ = K.add _ (K.add _ K.zero); rw [DetChain.add_zero']
    congr 1
    · show _ = K.mul (K.mul q (c 0)) (K.mul K.one (pw K Y (n + 1 - 0))); lib_ring
    · apply sum_ext; intro m; rw [ss]
  rw [Q]
  generalize sum (toSemi K) (fun m => K.mul p (K.mul (c m) (K.mul (pw K X (m + 1)) (pw K Y (n - m))))) (rng (n + 1)) = A
  generalize sum (toSemi K) (fun m => K.mul q (K.mul (c (m + 1)) (K.mul (pw K X (m + 1)) (pw K Y (n - m))))) (rng (n + 1)) = B
  generalize K.mul (mulLin K c p q 0) (K.mul (pw K X 0) (pw K Y ((n + 1) - 0))) = Z
  lib_ring

/-- c supported in [0, n] -/
def Supp (n : Nat) (c : Nat → R) : Prop := ∀ j, c (n + 1 + j) = K.zero

theorem supp_mulLin (n : Nat) (c : Nat → R) (hc : Supp K n c) (p q : R) : Supp K (n + 1) (mulLin K c p q) := by
  intro j
  have e1 : n + 1 + 1 + j = (n + 1 + j) + 1 := by lib_nat
  have e2 : n + 1 + (j + 1) = n + 1 + 1 + j := by lib_nat
  rw [e1]
  show K.add (K.mul p (c (n + 1 + j))) (K.mul q (c (n + 1 + j + 1))) = K.zero
  have h2 := hc (j + 1); rw [e2, e1] at h2
  rw [hc j, h2]; lib_ring

/-- multiply d times by pX + qY -/
def iterLin (c : Nat → R) (p q : R) : Nat → Nat → R
  | 0 => c
  | d + 1 => mulLin K (iterLin c p q d) p q

/-- **c · (pX + qY)^d** -/
theorem hev_iter (k : Nat) (c : Nat → R) (hc : Supp K k c) (p q X Y : R) : ∀ d,
    Supp K (k + d) (iterLin K c p q d) ∧
    hev K (k + d) (iterLin K c p q d) X Y = K.mul (hev K k c X Y) (pw K (K.add (K.mul p X) (K.mul q Y)) d)
  | 0 => ⟨hc, by show _ = K.mul _ K.one; rw [K.mul_comm, K.one_mul]; rfl⟩
  | d + 1 => by
    obtain ⟨s, e⟩ := hev_iter k c hc p q X Y d
    refine ⟨supp_mulLin K (k + d) _ s p q, ?_⟩
    show hev K (k + d + 1) (mulLin K (iterLin K c p q d) p q) X Y = _
    rw [hev_mulLin K (k + d) _ (by have := s 0; rw [show k + d + 1 + 0 = k + d + 1 by lib_nat] at this; exact this), e]
    show _ = K.mul _ (K.mul (pw K _ d) _); lib_ring

theorem supp_linC (k : Nat) (p q : R) : Supp K k (linC K k p q) := by
  intro j
  show K.mul (castN K (LibBinom.C k (k + 1 + j))) _ = K.zero
  rw [LibBinom.C_gt]; show K.mul K.zero _ = K.zero; lib_ring

/-- **the column ℓ₁^k ℓ₂^d as a homogeneous polynomial of degree k + d.** -/
theorem hev_col (k d : Nat) (p1 q1 p2 q2 X Y : R) :
    hev K (k + d) (iterLin K (linC K k p1 q1) p2 q2 d) X Y
      = K.mul (pw K (K.add (K.mul p1 X) (K.mul q1 Y)) k) (pw K (K.add (K.mul p2 X) (K.mul q2 Y)) d) := by
  rw [(hev_iter K k _ (supp_linC K k p1 q1) p2 q2 X Y d).2, lin_pow K k p1 q1 X Y]

/-- a 2×2 coefficient matrix (ℓ₁ = p₁X + q₁Y, ℓ₂ = p₂X + q₂Y) -/
structure M2 (R : Type) where
  p1 : R
  q1 : R
  p2 : R
  q2 : R

def l1 (A : M2 R) (X Y : R) : R := K.add (K.mul A.p1 X) (K.mul A.q1 Y)
def l2 (A : M2 R) (X Y : R) : R := K.add (K.mul A.p2 X) (K.mul A.q2 Y)

/-- substitution: (A ∘ B)(X, Y) = A(ℓ₁^B, ℓ₂^B) -/
def comp (A B : M2 R) : M2 R :=
  ⟨K.add (K.mul A.p1 B.p1) (K.mul A.q1 B.p2), K.add (K.mul A.p1 B.q1) (K.mul A.q1 B.q2),
   K.add (K.mul A.p2 B.p1) (K.mul A.q2 B.p2), K.add (K.mul A.p2 B.q1) (K.mul A.q2 B.q2)⟩

/-- column (k, d) of the degree-(k+d) representation -/
def col (A : M2 R) (k d : Nat) : Nat → R := iterLin K (linC K k A.p1 A.q1) A.p2 A.q2 d

/-- **multiplicativity on values:** the column of A ∘ B at (X, Y) is the column of A evaluated at (ℓ₁^B, ℓ₂^B),
  i.e. Σ_m col_{k,d}(A∘B)_m X^m Y^{n−m} = Σ_m col_{k,d}(A)_m (ℓ₁^B)^m (ℓ₂^B)^{n−m}. -/
theorem hev_comp (A B : M2 R) (k d : Nat) (X Y : R) :
    hev K (k + d) (col K (comp K A B) k d) X Y = hev K (k + d) (col K A k d) (l1 K B X Y) (l2 K B X Y) := by
  unfold col
  rw [hev_col, hev_col]
  unfold comp l1 l2
  have e1 : K.add (K.mul (K.add (K.mul A.p1 B.p1) (K.mul A.q1 B.p2)) X) (K.mul (K.add (K.mul A.p1 B.q1) (K.mul A.q1 B.q2)) Y)
      = K.add (K.mul A.p1 (K.add (K.mul B.p1 X) (K.mul B.q1 Y))) (K.mul A.q1 (K.add (K.mul B.p2 X) (K.mul B.q2 Y))) := by lib_ring
  have e2 : K.add (K.mul (K.add (K.mul A.p2 B.p1) (K.mul A.q2 B.p2)) X) (K.mul (K.add (K.mul A.p2 B.q1) (K.mul A.q2 B.q2)) Y)
      = K.add (K.mul A.p2 (K.add (K.mul B.p1 X) (K.mul B.q1 Y))) (K.mul A.q2 (K.add (K.mul B.p2 X) (K.mul B.q2 Y))) := by lib_ring
  dsimp only
  rw [e1, e2]

end Homog

#print axioms Homog.pw_mul
#print axioms Homog.lin_pow
#print axioms Homog.sum_shift
#print axioms Homog.hev_mulLin
#print axioms Homog.hev_iter
#print axioms Homog.hev_col
#print axioms Homog.hev_comp
