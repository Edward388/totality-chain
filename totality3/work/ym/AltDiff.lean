/-
  ym/AltDiff — T45, G78m (β → ∞ cell, size side): the two-sided alternating sum of an even sequence and its central
  second difference. For f on ℕ (read as an even function on ℤ) put
    T_N(f) = f 0 + 2 Σ_{k=1}^{N} (−1)^k f k,     (Df) 0 = 2(f 1 − f 0),  (Df)(k+1) = f k − 2 f(k+1) + f(k+2).
  Then  T_N(Df) + 4 T_N(f) = 2 (−1)^N (f N + f(N+1))           (alt_second)
  so T(f) = −¼ T(Df) + boundary, and j iterations give T(f) = (−¼)^j T(D^j f) + boundary terms (alt_iter).
  Used for ϑ₄(x) = Σ_k (−1)^k x^{k²} (difference of the even and odd half-lattice Gaussian sums of the heat-kernel
  product) without Poisson summation. Lean 4 core only, no axioms.
-/
import ym.AltSum
import ym.Signed

namespace AltDiff

open YMChain

variable {R : Type} (K : DetChain.CRing R)

/-- (−1)^n -/
def sg : Nat → R
  | 0 => K.one
  | n + 1 => K.neg (sg n)

/-- 2 -/
def two : R := K.add K.one K.one

/-- T_N(f) = f 0 + 2 Σ_{k=1}^{N} (−1)^k f k -/
def tS (f : Nat → R) : Nat → R
  | 0 => f 0
  | N + 1 => K.add (tS f N) (K.mul (two K) (K.mul (sg K (N + 1)) (f (N + 1))))

/-- central second difference of the even extension -/
def dd (f : Nat → R) : Nat → R
  | 0 => K.mul (two K) (K.add (f 1) (K.neg (f 0)))
  | k + 1 => K.add (K.add (f k) (K.neg (K.mul (two K) (f (k + 1))))) (f (k + 2))

/-- **second-difference identity**: T_N(Df) + 4 T_N(f) = 2(−1)^N (f N + f(N+1)) -/
theorem alt_second (f : Nat → R) : ∀ N, K.add (tS K (dd K f) N) (K.mul (K.mul (two K) (two K)) (tS K f N))
    = K.mul (two K) (K.mul (sg K N) (K.add (f N) (f (N + 1))))
  | 0 => by
    show K.add (K.mul (two K) (K.add (f 1) (K.neg (f 0)))) (K.mul (K.mul (two K) (two K)) (f 0))
      = K.mul (two K) (K.mul K.one (K.add (f 0) (f 1)))
    unfold two; lib_ring
  | N + 1 => by
    have ih := alt_second f N
    show K.add (K.add (tS K (dd K f) N) (K.mul (two K) (K.mul (K.neg (sg K N))
          (K.add (K.add (f N) (K.neg (K.mul (two K) (f (N + 1))))) (f (N + 2))))))
        (K.mul (K.mul (two K) (two K)) (K.add (tS K f N) (K.mul (two K) (K.mul (K.neg (sg K N)) (f (N + 1))))))
      = K.mul (two K) (K.mul (K.neg (sg K N)) (K.add (f (N + 1)) (f (N + 2))))
    have e : K.add (K.add (tS K (dd K f) N) (K.mul (two K) (K.mul (K.neg (sg K N))
          (K.add (K.add (f N) (K.neg (K.mul (two K) (f (N + 1))))) (f (N + 2))))))
        (K.mul (K.mul (two K) (two K)) (K.add (tS K f N) (K.mul (two K) (K.mul (K.neg (sg K N)) (f (N + 1))))))
        = K.add (K.add (tS K (dd K f) N) (K.mul (K.mul (two K) (two K)) (tS K f N)))
          (K.mul (two K) (K.mul (K.neg (sg K N)) (K.add (K.add (f N) (K.mul (two K) (f (N + 1)))) (f (N + 2))))) := by
      unfold two; lib_ring
    rw [e, ih]
    generalize sg K N = g; generalize f N = a; generalize f (N + 1) = b; generalize f (N + 2) = c
    show K.add (K.mul (two K) (K.mul g (K.add a b))) (K.mul (two K) (K.mul (K.neg g) (K.add (K.add a (K.mul (two K) b)) c)))
      = K.mul (two K) (K.mul (K.neg g) (K.add b c))
    unfold two; lib_ring

/-- j-fold central second difference -/
def ddj (f : Nat → R) : Nat → Nat → R
  | 0 => f
  | j + 1 => dd K (ddj f j)

/-- boundary of level j: 2(−1)^N (D^j f N + D^j f (N+1)) -/
def bd (f : Nat → R) (N j : Nat) : R := K.mul (two K) (K.mul (sg K N) (K.add (ddj K f j N) (ddj K f j (N + 1))))

/-- **iterated identity** (as a recursion): T(D^j f) = bd_j − 4·T(D^{j}… ) written step by step:
  T_N(D^{j+1} f) + 4 T_N(D^j f) = bd(f, N, j) -/
theorem alt_iter (f : Nat → R) (N j : Nat) :
    K.add (tS K (ddj K f (j + 1)) N) (K.mul (K.mul (two K) (two K)) (tS K (ddj K f j) N)) = bd K f N j :=
  alt_second K (ddj K f j) N

/-- 4^j -/
def p4 : Nat → R
  | 0 => K.one
  | j + 1 => K.mul (K.mul (two K) (two K)) (p4 j)

/-- accumulated boundary: B_0 = 0, B_{j+1} = 4 B_j + (−1)^j bd_j -/
def bs (f : Nat → R) (N : Nat) : Nat → R
  | 0 => K.zero
  | j + 1 => K.add (K.mul (K.mul (two K) (two K)) (bs f N j)) (K.mul (sg K j) (bd K f N j))

/-- **j-fold form**: 4^j T_N(f) = (−1)^j T_N(D^j f) + B_j -/
theorem alt_mul (f : Nat → R) (N : Nat) : ∀ j,
    K.mul (p4 K j) (tS K f N) = K.add (K.mul (sg K j) (tS K (ddj K f j) N)) (bs K f N j)
  | 0 => by
    show K.mul K.one (tS K f N) = K.add (K.mul K.one (tS K f N)) K.zero
    lib_ring
  | j + 1 => by
    have ih := alt_mul f N j
    have it := alt_iter K f N j
    show K.mul (K.mul (K.mul (two K) (two K)) (p4 K j)) (tS K f N)
      = K.add (K.mul (K.neg (sg K j)) (tS K (ddj K f (j + 1)) N))
          (K.add (K.mul (K.mul (two K) (two K)) (bs K f N j)) (K.mul (sg K j) (bd K f N j)))
    rw [← it]
    have e : K.mul (K.mul (K.mul (two K) (two K)) (p4 K j)) (tS K f N)
        = K.mul (K.mul (two K) (two K)) (K.mul (p4 K j) (tS K f N)) := by lib_ring
    rw [e, ih]
    generalize tS K (ddj K f (j + 1)) N = A; generalize tS K (ddj K f j) N = B; generalize bs K f N j = C
    generalize sg K j = g; generalize two K = t
    lib_ring

variable (O : ORing K)

theorem neg_neg' (a : R) : K.neg (K.neg a) = a := by lib_ring

/-- a sign keeps a two-sided bound -/
theorem sg_bnd (u g : R) (h1 : O.le (K.neg u) g) (h2 : O.le g u) :
    ∀ n, O.le (K.neg u) (K.mul (sg K n) g) ∧ O.le (K.mul (sg K n) g) u
  | 0 => by
    have e : K.mul (sg K 0) g = g := by show K.mul K.one g = g; lib_ring
    rw [e]; exact ⟨h1, h2⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := sg_bnd u g h1 h2 n
    have e : K.mul (sg K (n + 1)) g = K.neg (K.mul (sg K n) g) := by show K.mul (K.neg (sg K n)) g = _; lib_ring
    rw [e]
    refine ⟨Signed.neg_le_neg K O _ _ b, ?_⟩
    have c := Signed.neg_le_neg K O _ _ a
    rw [neg_neg'] at c; exact c

/-- sum of absolute bounds U_N = u 0 + 2 Σ_{k=1}^{N} u k -/
def tU (u : Nat → R) : Nat → R
  | 0 => u 0
  | N + 1 => K.add (tU u N) (K.mul (two K) (u (N + 1)))

/-- **|T_N(g)| ≤ U_N** for |g_k| ≤ u_k -/
theorem t_bnd (g u : Nat → R) (h : ∀ k, O.le (K.neg (u k)) (g k) ∧ O.le (g k) (u k)) :
    ∀ N, O.le (K.neg (tU K u N)) (tS K g N) ∧ O.le (tS K g N) (tU K u N)
  | 0 => h 0
  | N + 1 => by
    obtain ⟨a, b⟩ := t_bnd g u h N
    obtain ⟨c, d⟩ := sg_bnd K O (u (N + 1)) (g (N + 1)) (h (N + 1)).1 (h (N + 1)).2 (N + 1)
    have c2 := O.add_le_add _ _ _ _ c c
    have d2 := O.add_le_add _ _ _ _ d d
    have e1 : ∀ x : R, K.add x x = K.mul (two K) x := fun x => by unfold two; lib_ring
    rw [e1, e1] at d2; rw [e1, e1] at c2
    constructor
    · have := O.add_le_add _ _ _ _ a c2
      have e : K.add (K.neg (tU K u N)) (K.mul (two K) (K.neg (u (N + 1))))
          = K.neg (K.add (tU K u N) (K.mul (two K) (u (N + 1)))) := by lib_ring
      rw [e] at this; exact this
    · exact O.add_le_add _ _ _ _ b d2

end AltDiff

#print axioms AltDiff.alt_second
#print axioms AltDiff.alt_iter
#print axioms AltDiff.alt_mul
#print axioms AltDiff.sg_bnd
#print axioms AltDiff.t_bnd
