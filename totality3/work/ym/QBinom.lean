/-
  ym/QBinom — T45, G44 route 8 (algebra, toward the finite Jacobi triple product): Cauchy's q-binomial theorem in any
  commutative ring,  ∏_{i<n} (1 + qⁱ x) = Σ_{k≤n} [n,k]_q · q^{k(k−1)/2} · xᵏ,  with [n,k]_q from the Pascal rule
  [n+1,k+1] = q^{k+1}[n,k+1] + [n,k]. Lean 4 core only, no axioms.
-/
import ym.AltSum
import ym.HeatDec

namespace QBinom

open YMChain LinkIntegral

variable {R : Type} (K : DetChain.CRing R)

/-- Gaussian binomial [n,k]_q -/
def G (q : R) : Nat → Nat → R
  | 0, 0 => K.one
  | 0, _ + 1 => K.zero
  | _ + 1, 0 => K.one
  | n + 1, k + 1 => K.add (K.mul (pwR K q (k + 1)) (G q n (k + 1))) (G q n k)

/-- k(k−1)/2 -/
def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + k

/-- Σ_{k<n} f k -/
def sumN (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sumN f n) (f n)

def prodQ (q x : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (K.add K.one x) (prodQ q (K.mul q x) n)

theorem sumN_ext (f g : Nat → R) (h : ∀ k, f k = g k) : ∀ n, sumN K f n = sumN K g n
  | 0 => rfl
  | n + 1 => by show K.add (sumN K f n) (f n) = K.add (sumN K g n) (g n); rw [sumN_ext f g h n, h n]

theorem sumN_add (f g : Nat → R) : ∀ n, sumN K (fun k => K.add (f k) (g k)) n = K.add (sumN K f n) (sumN K g n)
  | 0 => by show K.zero = K.add K.zero K.zero; rw [K.zero_add]
  | n + 1 => by
    show K.add (sumN K (fun k => K.add (f k) (g k)) n) (K.add (f n) (g n)) = K.add (K.add (sumN K f n) (f n)) (K.add (sumN K g n) (g n))
    rw [sumN_add f g n]; generalize sumN K f n = A; generalize sumN K g n = B; lib_ring

theorem sumN_mul (c : R) (f : Nat → R) : ∀ n, sumN K (fun k => K.mul c (f k)) n = K.mul c (sumN K f n)
  | 0 => by show K.zero = K.mul c K.zero; rw [DetChain.mul_zero]
  | n + 1 => by
    show K.add (sumN K (fun k => K.mul c (f k)) n) (K.mul c (f n)) = K.mul c (K.add (sumN K f n) (f n))
    rw [sumN_mul c f n]; generalize sumN K f n = A; lib_ring

/-- shift: Σ_{k<n+1} f k = f 0 + Σ_{k<n} f (k+1) -/
theorem sumN_shift (f : Nat → R) : ∀ n, sumN K f (n + 1) = K.add (f 0) (sumN K (fun k => f (k + 1)) n)
  | 0 => by show K.add K.zero (f 0) = K.add (f 0) K.zero; lib_ring
  | n + 1 => by
    show K.add (sumN K f (n + 1)) (f (n + 1)) = K.add (f 0) (K.add (sumN K (fun k => f (k + 1)) n) (f (n + 1)))
    rw [sumN_shift f n]; generalize sumN K (fun k => f (k + 1)) n = A; lib_ring

theorem G_top (q : R) : ∀ n k, n < k → G K q n k = K.zero
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h' : n < k := Nat.lt_of_succ_lt_succ h
    show K.add (K.mul (pwR K q (k + 1)) (G K q n (k + 1))) (G K q n k) = K.zero
    rw [G_top q n (k + 1) (Nat.lt_trans h' (Nat.lt_succ_self k)), G_top q n k h', DetChain.mul_zero, K.zero_add]

/-- the coefficient term T n k = [n,k] q^{tri k} xᵏ -/
def T (q x : R) (n k : Nat) : R := K.mul (K.mul (G K q n k) (pwR K q (tri k))) (pwR K x k)

/-- **Cauchy's q-binomial theorem** -/
theorem cauchy (q : R) : ∀ n x, prodQ K q x n = sumN K (T K q x n) (n + 1)
  | 0, x => by
    show K.one = K.add K.zero (K.mul (K.mul K.one K.one) K.one)
    rw [K.zero_add, K.one_mul, K.one_mul]
  | n + 1, x => by
    show K.mul (K.add K.one x) (prodQ K q (K.mul q x) n) = _
    rw [cauchy q n (K.mul q x)]
    -- RHS: Σ_{k<n+2} T (n+1) k = T (n+1) 0 + Σ_{k<n+1} T (n+1) (k+1)
    rw [sumN_shift K (T K q x (n + 1)) (n + 1)]
    have hk : ∀ k, T K q x (n + 1) (k + 1)
        = K.add (K.mul x (T K q (K.mul q x) n k)) (T K q (K.mul q x) n (k + 1)) := by
      intro k
      unfold T
      show K.mul (K.mul (K.add (K.mul (pwR K q (k + 1)) (G K q n (k + 1))) (G K q n k)) (pwR K q (tri k + k)))
          (K.mul (pwR K x k) x) = _
      rw [GKS.pwR_add, show tri (k + 1) = tri k + k from rfl, GKS.pwR_add, HeatDec.pw_mul_pw K q x (k + 1),
        HeatDec.pw_mul_pw K q x k]
      show _ = K.add (K.mul x (K.mul (K.mul (G K q n k) (pwR K q (tri k))) (K.mul (pwR K q k) (pwR K x k))))
        (K.mul (K.mul (G K q n (k + 1)) (K.mul (pwR K q (tri k)) (pwR K q k))) (K.mul (K.mul (pwR K q k) q) (K.mul (pwR K x k) x)))
      generalize G K q n k = a; generalize G K q n (k + 1) = b; generalize pwR K q (tri k) = t
      generalize pwR K q k = u; generalize pwR K x k = v
      rw [show pwR K q 1 = q by show K.mul K.one q = q; rw [K.one_mul]]
      lib_ring
    rw [sumN_ext K _ _ hk, sumN_add, sumN_mul]
    -- Σ_{k<n+1} T' (k+1) = Σ_{k<n+2} T' k − T' 0, and T' (n+1) = 0
    have top : T K q (K.mul q x) n (n + 1) = K.zero := by
      unfold T; rw [G_top K q n (n + 1) (Nat.lt_succ_self n)]; lib_ring
    have s2 := sumN_shift K (T K q (K.mul q x) n) (n + 1)
    show _ = K.add (T K q x (n + 1) 0) (K.add (K.mul x (sumN K (T K q (K.mul q x) n) (n + 1)))
      (sumN K (fun k => T K q (K.mul q x) n (k + 1)) (n + 1)))
    have s3 : sumN K (T K q (K.mul q x) n) (n + 1 + 1) = K.add (sumN K (T K q (K.mul q x) n) (n + 1)) K.zero := by
      show K.add _ (T K q (K.mul q x) n (n + 1)) = _; rw [top]
    rw [s3] at s2
    have e0 : T K q x (n + 1) 0 = K.one := by
      show K.mul (K.mul K.one K.one) K.one = K.one; rw [K.one_mul, K.one_mul]
    have e0' : T K q (K.mul q x) n 0 = K.one := by
      unfold T
      cases n with
      | zero => show K.mul (K.mul K.one K.one) K.one = K.one; rw [K.one_mul, K.one_mul]
      | succ n => show K.mul (K.mul K.one K.one) K.one = K.one; rw [K.one_mul, K.one_mul]
    rw [e0' ] at s2
    rw [e0]
    generalize sumN K (T K q (K.mul q x) n) (n + 1) = A at s2 ⊢
    generalize sumN K (fun k => T K q (K.mul q x) n (k + 1)) (n + 1) = B at s2 ⊢
    -- s2 : A + 0 = 1 + B
    have : B = K.add A (K.neg K.one) := by
      calc B = K.add (K.add K.one B) (K.neg K.one) := by lib_ring
        _ = K.add (K.add A K.zero) (K.neg K.one) := by rw [← s2]
        _ = K.add A (K.neg K.one) := by lib_ring
    rw [this]; lib_ring

/-- **ratio rule**: (q^{k+1} − 1)·[k+r, k+1] = (q^r − 1)·[k+r, k] -/
theorem ratio (q : R) (r : Nat) : ∀ k : Nat, K.mul (K.add (pwR K q (k + 1)) (K.neg K.one)) (G K q (k + r) (k + 1))
    = K.mul (K.add (pwR K q r) (K.neg K.one)) (G K q (k + r) k) := by
  induction r with
  | zero =>
    intro k
    show K.mul (K.add (pwR K q (k + 1)) (K.neg K.one)) (G K q k (k + 1)) = K.mul (K.add K.one (K.neg K.one)) (G K q k k)
    rw [G_top K q k (k + 1) (Nat.lt_succ_self k)]
    rw [DetChain.mul_zero, show K.add K.one (K.neg K.one) = K.zero by lib_ring, K.mul_comm, DetChain.mul_zero]
  | succ r ihr =>
    intro k
    induction k with
    | zero =>
      have ih := ihr 0
      rw [show 0 + r = r from Nat.zero_add r] at ih
      rw [show 0 + (r + 1) = r + 1 from Nat.zero_add (r + 1)]
      have g0 : ∀ n, G K q n 0 = K.one := fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl
      show K.mul (K.add (pwR K q 1) (K.neg K.one)) (K.add (K.mul (pwR K q 1) (G K q r 1)) (G K q r 0))
        = K.mul (K.add (K.mul (pwR K q r) q) (K.neg K.one)) (G K q (r + 1) 0)
      rw [g0, g0]; rw [g0] at ih
      rw [show pwR K q 1 = q by show K.mul K.one q = q; rw [K.one_mul]] at ih ⊢
      rw [show K.mul (K.add q (K.neg K.one)) (K.add (K.mul q (G K q r 1)) K.one)
          = K.add (K.mul q (K.mul (K.add q (K.neg K.one)) (G K q r 1))) (K.add q (K.neg K.one)) by lib_ring, ih]
      lib_ring
    | succ k ihk =>
      have ih1 := ihr (k + 1)
      have ih2 := ihk
      rw [show k + (r + 1) = k + 1 + r by lib_nat] at ih2
      rw [show k + 1 + (r + 1) = (k + 1 + r) + 1 by lib_nat]
      show K.mul (K.add (pwR K q (k + 1 + 1)) (K.neg K.one))
          (K.add (K.mul (pwR K q (k + 1 + 1)) (G K q (k + 1 + r) (k + 1 + 1))) (G K q (k + 1 + r) (k + 1)))
        = K.mul (K.add (pwR K q (r + 1)) (K.neg K.one))
          (K.add (K.mul (pwR K q (k + 1)) (G K q (k + 1 + r) (k + 1))) (G K q (k + 1 + r) k))
      generalize G K q (k + 1 + r) (k + 1 + 1) = A at ih1 ⊢
      generalize G K q (k + 1 + r) (k + 1) = B at ih1 ih2 ⊢
      generalize G K q (k + 1 + r) k = C at ih2 ⊢
      -- ih1: (q^{k+2} − 1) A = (q^r − 1) B ;  ih2: (q^{k+1} − 1) B = (q^{r+1} − 1) C
      have pa : pwR K q (k + 1 + 1) = K.mul (pwR K q (k + 1)) q := rfl
      have pr : pwR K q (r + 1) = K.mul (pwR K q r) q := rfl
      rw [pa] at ih1 ⊢; rw [pr] at ih2 ⊢
      generalize pwR K q (k + 1) = u at ih1 ih2 ⊢
      generalize pwR K q r = v at ih1 ih2 ⊢
      -- LHS = (uq)·(uq−1)A + (uq−1)B = uq(v−1)B + (uq−1)B = (uvq − 1)B
      -- RHS = (vq−1)uB + (vq−1)C = (vq−1)uB + (u−1)B = (uvq − 1)B
      have L : K.mul (K.add (K.mul u q) (K.neg K.one)) (K.add (K.mul (K.mul u q) A) B)
          = K.add (K.mul (K.mul u q) (K.mul (K.add (K.mul u q) (K.neg K.one)) A)) (K.mul (K.add (K.mul u q) (K.neg K.one)) B) := by lib_ring
      have Rr : K.mul (K.add (K.mul v q) (K.neg K.one)) (K.add (K.mul u B) C)
          = K.add (K.mul u (K.mul (K.add (K.mul v q) (K.neg K.one)) B)) (K.mul (K.add (K.mul v q) (K.neg K.one)) C) := by lib_ring
      rw [L, Rr, ih1, ← ih2]
      lib_ring

theorem G_diag (q : R) : ∀ n, G K q n n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.add (K.mul (pwR K q (n + 1)) (G K q n (n + 1))) (G K q n n) = K.one
    rw [G_top K q n (n + 1) (Nat.lt_succ_self n), DetChain.mul_zero, K.zero_add, G_diag q n]

/-- **three-term rule** (j = i+2, n = i+s): [n+2, j] = q^j[n,j] + (1 + q^{n+1})[n,j−1] + q^{n−j+2}[n,j−2] -/
theorem three (q : R) (i s : Nat) :
    G K q (i + s + 2) (i + 2) = K.add (K.add (K.mul (pwR K q (i + 2)) (G K q (i + s) (i + 2)))
      (K.mul (K.add K.one (pwR K q (i + s + 1))) (G K q (i + s) (i + 1)))) (K.mul (pwR K q s) (G K q (i + s) i)) := by
  -- two Pascal steps
  have p2 : G K q (i + s + 2) (i + 2) = K.add (K.mul (pwR K q (i + 2)) (K.add (K.mul (pwR K q (i + 2)) (G K q (i + s) (i + 2)))
      (G K q (i + s) (i + 1)))) (K.add (K.mul (pwR K q (i + 1)) (G K q (i + s) (i + 1))) (G K q (i + s) i)) := rfl
  rw [p2]
  cases s with
  | zero =>
    show K.add (K.mul (pwR K q (i + 2)) (K.add (K.mul (pwR K q (i + 2)) (G K q i (i + 2))) (G K q i (i + 1))))
        (K.add (K.mul (pwR K q (i + 1)) (G K q i (i + 1))) (G K q i i))
      = K.add (K.add (K.mul (pwR K q (i + 2)) (G K q i (i + 2))) (K.mul (K.add K.one (pwR K q (i + 1))) (G K q i (i + 1))))
        (K.mul K.one (G K q i i))
    rw [G_top K q i (i + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self i)), G_top K q i (i + 1) (Nat.lt_succ_self i), G_diag]
    lib_ring
  | succ s =>
    -- ratios: (q^{i+2}−1)[i+1+s, i+2] = (q^s − 1)[i+1+s, i+1];  (q^{i+1}−1)[i+1+s, i+1] = (q^{s+1} − 1)[i+1+s, i]
    have r1 := ratio K q s (i + 1)
    have r2 := ratio K q (s + 1) i
    rw [show i + (s + 1) = i + 1 + s by lib_nat] at r2 ⊢
    rw [show i + 1 + s + 1 = i + 1 + s + 1 from rfl]
    have e1 : pwR K q (i + 2) = K.mul (pwR K q (i + 1)) q := rfl
    have e2 : pwR K q (i + 1 + s + 1) = K.mul (pwR K q (i + 1)) (pwR K q (s + 1)) := by
      rw [show i + 1 + s + 1 = (i + 1) + (s + 1) by lib_nat, GKS.pwR_add]
    have e3 : pwR K q (s + 1) = K.mul (pwR K q s) q := rfl
    rw [show i + 1 + 1 = i + 2 from rfl] at r1
    rw [e1] at r1 ⊢; rw [e2]; rw [e3] at r2 ⊢
    generalize G K q (i + 1 + s) (i + 2) = A at r1 ⊢
    generalize G K q (i + 1 + s) (i + 1) = B at r1 r2 ⊢
    generalize G K q (i + 1 + s) i = C at r2 ⊢
    generalize pwR K q (i + 1) = u at r1 r2 ⊢
    generalize pwR K q s = v at r1 r2 ⊢
    -- r1: (uq−1)A = (v−1)B ; r2: (u−1)B = (vq−1)C. Goal LHS − RHS = uq(uq−1)A + (u − 1 − uvq + ... )B + (1 − vq)C
    have L : K.add (K.mul (K.mul u q) (K.add (K.mul (K.mul u q) A) B)) (K.add (K.mul u B) C)
        = K.add (K.add (K.mul (K.mul u q) (K.mul (K.add (K.mul u q) (K.neg K.one)) A)) (K.mul (K.mul u q) A))
          (K.add (K.add (K.mul (K.mul u q) B) (K.mul u B)) C) := by lib_ring
    have Rr : K.add (K.add (K.mul (K.mul u q) A) (K.mul (K.add K.one (K.mul u (K.mul v q))) B)) (K.mul (K.mul v q) C)
        = K.add (K.add (K.mul (K.mul u q) A) (K.add B (K.mul u (K.mul v (K.mul q B))))) (K.add C (K.mul (K.add (K.mul v q) (K.neg K.one)) C)) := by lib_ring
    rw [L, Rr, r1, ← r2]
    lib_ring

theorem G_zero (q : R) : ∀ n, G K q n 0 = K.one
  | 0 => rfl
  | _ + 1 => rfl

/-- three-term rule at j = 1 -/
theorem three1 (q : R) (n : Nat) :
    G K q (n + 2) 1 = K.add (K.mul (pwR K q 1) (G K q n 1)) (K.mul (K.add K.one (pwR K q (n + 1))) (G K q n 0)) := by
  have r := ratio K q n 0
  rw [show 0 + n = n from Nat.zero_add n] at r
  show K.add (K.mul (pwR K q 1) (K.add (K.mul (pwR K q 1) (G K q n 1)) (G K q n 0))) (G K q (n + 1) 0) = _
  rw [G_zero, G_zero]
  change K.mul (K.add (pwR K q 1) (K.neg K.one)) (G K q n 1) = K.mul (K.add (pwR K q n) (K.neg K.one)) (G K q n 0) at r
  rw [G_zero] at r
  have e1 : pwR K q 1 = q := by show K.mul K.one q = q; rw [K.one_mul]
  have e2 : pwR K q (n + 1) = K.mul (pwR K q n) q := rfl
  rw [e1] at r ⊢; rw [e2]
  generalize G K q n 1 = B at r ⊢; generalize pwR K q n = v at r ⊢
  have h : K.add (K.mul q (K.add (K.mul q B) K.one)) K.one
      = K.add (K.mul q (K.mul (K.add q (K.neg K.one)) B)) (K.add (K.mul q B) (K.add q K.one)) := by lib_ring
  rw [h, r]; lib_ring

/-- ∏_{m=a+1}^{a+k} (1 − q^m) -/
def pr (q : R) (a : Nat) : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (pr q a k) (K.add K.one (K.neg (pwR K q (a + k + 1))))

theorem pr_front (q : R) : ∀ k u, pr K q u (k + 1) = K.mul (K.add K.one (K.neg (pwR K q (u + 1)))) (pr K q (u + 1) k)
  | 0, u => by show K.mul K.one _ = K.mul _ K.one; rw [K.one_mul, show u + 0 + 1 = u + 1 by lib_nat, K.mul_comm, K.one_mul]
  | k + 1, u => by
    show K.mul (pr K q u (k + 1)) (K.add K.one (K.neg (pwR K q (u + (k + 1) + 1))))
      = K.mul _ (K.mul (pr K q (u + 1) k) (K.add K.one (K.neg (pwR K q (u + 1 + k + 1)))))
    rw [pr_front q k u, show u + (k + 1) + 1 = u + 1 + k + 1 by lib_nat]; lib_ring

/-- **ratio of central Gaussian binomials**: with N = k + u,
    pr(N, k)·[2N, N+k] = pr(u, k)·[2N, N] -/
theorem central (q : R) : ∀ k u, K.mul (pr K q (k + u) k) (G K q (2 * (k + u)) (k + u + k))
    = K.mul (pr K q u k) (G K q (2 * (k + u)) (k + u))
  | 0, u => by rw [show 0 + u + 0 = 0 + u by lib_nat]; rfl
  | k + 1, u => by
    have ih := central q k (u + 1)
    rw [show k + (u + 1) = k + 1 + u by lib_nat] at ih
    -- ratio step: (q^{i+1} − 1)[i+r, i+1] = (q^r − 1)[i+r, i] with i = 2k+1+u, r = u+1
    have rt := ratio K q (u + 1) (k + 1 + u + k)
    rw [show k + 1 + u + k + (u + 1) = 2 * (k + 1 + u) by lib_nat] at rt
    rw [show k + 1 + u + (k + 1) = k + 1 + u + k + 1 by lib_nat, pr_front K q k u]
    show K.mul (K.mul (pr K q (k + 1 + u) k) (K.add K.one (K.neg (pwR K q (k + 1 + u + k + 1)))))
        (G K q (2 * (k + 1 + u)) (k + 1 + u + k + 1)) = _
    generalize G K q (2 * (k + 1 + u)) (k + 1 + u + k + 1) = A at rt ⊢
    generalize G K q (2 * (k + 1 + u)) (k + 1 + u + k) = B at rt ih ⊢
    generalize G K q (2 * (k + 1 + u)) (k + 1 + u) = C at ih ⊢
    generalize pr K q (k + 1 + u) k = P1 at ih ⊢
    generalize pr K q (u + 1) k = P2 at ih ⊢
    generalize pwR K q (k + 1 + u + k + 1) = x at rt ⊢
    generalize pwR K q (u + 1) = y at rt ⊢
    -- rt : (x − 1) A = (y − 1) B ; ih : P1 B = P2 C ; goal P1 (1 − x) A = (1 − y) P2 C
    rw [show K.mul (K.mul P1 (K.add K.one (K.neg x))) A = K.mul (K.neg P1) (K.mul (K.add x (K.neg K.one)) A) by lib_ring, rt,
      show K.mul (K.neg P1) (K.mul (K.add y (K.neg K.one)) B) = K.mul (K.add K.one (K.neg y)) (K.mul P1 B) by lib_ring, ih]
    lib_ring

/-- **downward central ratio**: with N = k + u, pr(N, k)·[2N, u] = pr(u, k)·[2N, N] -/
theorem central_down (q : R) : ∀ k u, K.mul (pr K q (k + u) k) (G K q (2 * (k + u)) u)
    = K.mul (pr K q u k) (G K q (2 * (k + u)) (k + u))
  | 0, u => by rw [show 0 + u = u by lib_nat]
  | k + 1, u => by
    have ih := central_down q k (u + 1)
    rw [show k + (u + 1) = k + 1 + u by lib_nat] at ih
    -- ratio at i = u, r = 2k+2+u... : (q^{u+1} − 1)[u + r, u+1] = (q^r − 1)[u + r, u], r = 2(k+1+u) − u = 2k+2+u
    have rt := ratio K q (k + 1 + u + (k + 1)) u
    rw [show u + (k + 1 + u + (k + 1)) = 2 * (k + 1 + u) by lib_nat] at rt
    rw [pr_front K q k u]
    show K.mul (K.mul (pr K q (k + 1 + u) k) (K.add K.one (K.neg (pwR K q (k + 1 + u + k + 1))))) (G K q (2 * (k + 1 + u)) u) = _
    rw [show k + 1 + u + k + 1 = k + 1 + u + (k + 1) by lib_nat]
    generalize G K q (2 * (k + 1 + u)) u = A at rt ⊢
    generalize G K q (2 * (k + 1 + u)) (u + 1) = B at rt ih ⊢
    generalize G K q (2 * (k + 1 + u)) (k + 1 + u) = C at ih ⊢
    generalize pr K q (k + 1 + u) k = P1 at ih ⊢
    generalize pr K q (u + 1) k = P2 at ih ⊢
    generalize pwR K q (k + 1 + u + (k + 1)) = x at rt ⊢
    generalize pwR K q (u + 1) = y at rt ⊢
    -- rt : (y − 1) B = (x − 1) A ; ih : P1 B = P2 C ; goal : P1 (1 − x) A = (1 − y) P2 C
    rw [show K.mul (K.mul P1 (K.add K.one (K.neg x))) A = K.mul (K.neg P1) (K.mul (K.add x (K.neg K.one)) A) by lib_ring, ← rt,
      show K.mul (K.neg P1) (K.mul (K.add y (K.neg K.one)) B) = K.mul (K.add K.one (K.neg y)) (K.mul P1 B) by lib_ring, ih]
    lib_ring

end QBinom

#print axioms QBinom.cauchy
#print axioms QBinom.ratio
#print axioms QBinom.three
#print axioms QBinom.three1
#print axioms QBinom.central
#print axioms QBinom.central_down
