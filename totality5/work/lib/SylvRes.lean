/-
  lib/SylvRes.lean — T46 shared library: the Sylvester resultant lies in the ideal (f, g) (any commutative ring;
  agent1 Trager norms / primitive elements, agent2 resultant identities of coverings).
  f = f_0 + … + f_m x^m (list of length m + 1), g = g_0 + … + g_n x^n (length n + 1). The Sylvester matrix of size
  m + n has rows x^i f (i < n) and x^i g (i < m) in the monomial basis 1, x, …, x^(m+n−1):
    cf p k            k-th coefficient (0 beyond the end)
    sum_cf            Σ_(k<N) p_k x^k = p(x)  when |p| ≤ N
    rowP, sylv        rows and the Sylvester matrix
    sylv_vec          (S (x^k)_k)_i = x^i f(x)  (i < n),  = x^(i−n) g(x)  (n ≤ i < n + m)
    sylv_bezout       det S = f(x) · Σ_(i<n) c_i x^i + g(x) · Σ_(i<m) d_i x^i   with c_i = adjL S 0 i,
                      d_i = adjL S 0 (n + i) independent of x
    sylv_common_root  f(x) = g(x) = 0 ⇒ det S = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DetPolyList

namespace LibSylvRes
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPoly LibDetTrick LibAdj LibDetPolyList

variable {R : Type} (K : CRing R)

def cf : List R → Nat → R
  | [], _ => K.zero
  | a :: _, 0 => a
  | _ :: l, k + 1 => cf l k

/-- **Σ_(k<N) p_k x^k = p(x)** for |p| ≤ N. -/
theorem sum_cf (x : R) : ∀ (p : List R) (N : Nat), p.length ≤ N →
    sum (toSemi K) (fun k => K.mul (cf K p k) (pw K x k)) (rng N) = ev K p x
  | [], N, _ => by
    show sum (toSemi K) (fun k => K.mul K.zero (pw K x k)) (rng N) = K.zero
    refine (sum_ext (toSemi K) _ (fun _ => K.zero) (fun k => by lib_ring) _).trans ?_
    exact sum_zero (toSemi K) _
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a :: p, N + 1, h => by
    rw [show N + 1 = 1 + N by lib_nat, sum_rng_add, LibBinom.sum_rng_one]
    have ih := sum_cf x p N (Nat.le_of_succ_le_succ h)
    have e : sum (toSemi K) (fun j => K.mul (cf K (a :: p) (1 + j)) (pw K x (1 + j))) (rng N)
        = K.mul x (sum (toSemi K) (fun k => K.mul (cf K p k) (pw K x k)) (rng N)) := by
      refine (sum_ext (toSemi K) _ (fun k => K.mul x (K.mul (cf K p k) (pw K x k))) (fun j => ?_) _).trans
        (mul_sum (toSemi K) x (fun k => K.mul (cf K p k) (pw K x k)) _).symm
      rw [show 1 + j = j + 1 by lib_nat]
      show K.mul (cf K p j) (K.mul (pw K x j) x) = _
      lib_ring
    rw [e, ih]
    show K.add (K.mul a K.one) (K.mul x (ev K p x)) = K.add a (K.mul x (ev K p x))
    lib_ring

theorem len_zeros_app (l : List R) : ∀ i, (zeros K i ++ l).length = i + l.length
  | 0 => by show l.length = 0 + l.length; lib_nat
  | i + 1 => by
    show (zeros K i ++ l).length + 1 = i + 1 + l.length
    rw [len_zeros_app l i]; lib_nat

def rowP (n : Nat) (f g : List R) (i : Nat) : List R := cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ g)

def sylv (n : Nat) (f g : List R) (i k : Nat) : R := cf K (rowP K n f g i) k

theorem blt_true {i n : Nat} (h : i < n) : Nat.blt i n = true := by
  show Nat.ble (i + 1) n = true
  exact Nat.ble_eq_true_of_le h

theorem blt_false (n i : Nat) : Nat.blt (n + i) n = false := by
  show Nat.ble (n + i + 1) n = false
  cases h : Nat.ble (n + i + 1) n with
  | false => rfl
  | true =>
    have hle := Nat.le_of_ble_eq_true h
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right n i)) hle) (Nat.lt_irrefl n)

theorem add_sub_left' : ∀ n i : Nat, n + i - n = i
  | 0, i => by show (0 + i) - 0 = i; rw [Nat.zero_add]; rfl
  | n + 1, i => by
    rw [show n + 1 + i = (n + i) + 1 by lib_nat, Nat.succ_sub_succ, add_sub_left' n i]

/-- **Rows of S times (x^k)_k.** -/
theorem sylv_row_f (m n : Nat) (f g : List R) (hf : f.length = m + 1) (x : R) (i : Nat) (hi : i < n) :
    mv K (n + m) (sylv K n f g) (pw K x) i = K.mul (pw K x i) (ev K f x) := by
  show sum (toSemi K) (fun k => K.mul (cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ g)) k) (pw K x k)) (rng (n + m)) = _
  rw [blt_true hi]
  show sum (toSemi K) (fun k => K.mul (cf K (zeros K i ++ f) k) (pw K x k)) (rng (n + m)) = _
  have hb : (zeros K i ++ f).length ≤ n + m := by
    rw [len_zeros_app, hf]
    calc i + (m + 1) = (i + 1) + m := by lib_nat
      _ ≤ n + m := Nat.add_le_add_right hi m
  rw [sum_cf K x _ _ hb, ev_zeros]

theorem sylv_row_g (m n : Nat) (f g : List R) (hg : g.length = n + 1) (x : R) (i : Nat) (hi : i < m) :
    mv K (n + m) (sylv K n f g) (pw K x) (n + i) = K.mul (pw K x i) (ev K g x) := by
  show sum (toSemi K) (fun k => K.mul (cf K (cond (Nat.blt (n + i) n) (zeros K (n + i) ++ f) (zeros K (n + i - n) ++ g)) k) (pw K x k)) (rng (n + m)) = _
  rw [blt_false, add_sub_left']
  show sum (toSemi K) (fun k => K.mul (cf K (zeros K i ++ g) k) (pw K x k)) (rng (n + m)) = _
  have hb : (zeros K i ++ g).length ≤ n + m := by
    rw [len_zeros_app, hg]
    calc i + (n + 1) = (i + 1) + n := by lib_nat
      _ ≤ m + n := Nat.add_le_add_right hi n
      _ = n + m := by lib_nat
  rw [sum_cf K x _ _ hb, ev_zeros]

/-- **The resultant is in the ideal (f, g)**: det S = f(x) u(x) + g(x) v(x), coefficients of u, v from adjL S. -/
theorem sylv_bezout (m n : Nat) (f g : List R) (hf : f.length = m + 1) (hg : g.length = n + 1) (x : R) (hN : 0 < n + m) :
    det K (n + m) (sylv K n f g)
      = K.add (K.mul (ev K f x) (sum (toSemi K) (fun i => K.mul (adjL K (n + m) (sylv K n f g) 0 i) (pw K x i)) (rng n)))
          (K.mul (ev K g x) (sum (toSemi K) (fun i => K.mul (adjL K (n + m) (sylv K n f g) 0 (n + i)) (pw K x i)) (rng m))) := by
  have h1 := mmul_assoc (toSemi K) (n + m) (adjL K (n + m) (sylv K n f g)) (sylv K n f g) (fun k _ => pw K x k) 0 0
  have hl : mmul (toSemi K) (n + m) (mmul (toSemi K) (n + m) (adjL K (n + m) (sylv K n f g)) (sylv K n f g)) (fun k _ => pw K x k) 0 0
      = det K (n + m) (sylv K n f g) := by
    refine (mmul_congr_l K (n + m) _ (fun a b => K.mul (det K (n + m) (sylv K n f g)) (idM K a b)) (fun k _ => pw K x k) 0 0
      (fun j hj => ?_)).trans ?_
    · rw [adjL_left K (n + m) _ 0 j hN hj, idM_symm]; lib_ring
    · show sum (toSemi K) (fun j => K.mul (K.mul (det K (n + m) (sylv K n f g)) (idM K 0 j)) (pw K x j)) (rng (n + m)) = _
      refine (sum_ext (toSemi K) _ (fun j => K.mul (det K (n + m) (sylv K n f g)) (K.mul (idM K 0 j) (pw K x j))) (fun j => by lib_ring) _).trans ?_
      refine (mul_sum (toSemi K) _ (fun j => K.mul (idM K 0 j) (pw K x j)) _).symm.trans ?_
      show K.mul _ (sum (toSemi K) (fun j => K.mul (idM K 0 j) (pw K x j)) (rng (n + m))) = _
      rw [sum_idM K (n + m) (pw K x) 0 hN]
      show K.mul _ K.one = _; lib_ring
  rw [← hl, h1]
  show sum (toSemi K) (fun j => K.mul (adjL K (n + m) (sylv K n f g) 0 j) (mv K (n + m) (sylv K n f g) (pw K x) j)) (rng (n + m)) = _
  rw [sum_rng_add]
  have ef : sum (toSemi K) (fun j => K.mul (adjL K (n + m) (sylv K n f g) 0 j) (mv K (n + m) (sylv K n f g) (pw K x) j)) (rng n)
      = K.mul (ev K f x) (sum (toSemi K) (fun i => K.mul (adjL K (n + m) (sylv K n f g) 0 i) (pw K x i)) (rng n)) := by
    refine (sum_ext_mem (toSemi K) _ (fun i => K.mul (ev K f x) (K.mul (adjL K (n + m) (sylv K n f g) 0 i) (pw K x i))) (rng n)
      (fun i hi => ?_)).trans (mul_sum (toSemi K) _ _ _).symm
    show K.mul _ (mv K (n + m) (sylv K n f g) (pw K x) i) = _
    rw [sylv_row_f K m n f g hf x i (LibBinom.mem_rng hi)]; lib_ring
  have eg : sum (toSemi K) (fun j => K.mul (adjL K (n + m) (sylv K n f g) 0 (n + j)) (mv K (n + m) (sylv K n f g) (pw K x) (n + j))) (rng m)
      = K.mul (ev K g x) (sum (toSemi K) (fun i => K.mul (adjL K (n + m) (sylv K n f g) 0 (n + i)) (pw K x i)) (rng m)) := by
    refine (sum_ext_mem (toSemi K) _ (fun i => K.mul (ev K g x) (K.mul (adjL K (n + m) (sylv K n f g) 0 (n + i)) (pw K x i))) (rng m)
      (fun i hi => ?_)).trans (mul_sum (toSemi K) _ _ _).symm
    show K.mul _ (mv K (n + m) (sylv K n f g) (pw K x) (n + i)) = _
    rw [sylv_row_g K m n f g hg x i (LibBinom.mem_rng hi)]; lib_ring
  show K.add (sum (toSemi K) (fun j => K.mul (adjL K (n + m) (sylv K n f g) 0 j) (mv K (n + m) (sylv K n f g) (pw K x) j)) (rng n))
    (sum (toSemi K) (fun j => K.mul (adjL K (n + m) (sylv K n f g) 0 (n + j)) (mv K (n + m) (sylv K n f g) (pw K x) (n + j))) (rng m)) = _
  rw [ef, eg]

/-- **A common root kills the resultant.** -/
theorem sylv_common_root (m n : Nat) (f g : List R) (hf : f.length = m + 1) (hg : g.length = n + 1) (x : R) (hN : 0 < n + m)
    (h1 : ev K f x = K.zero) (h2 : ev K g x = K.zero) : det K (n + m) (sylv K n f g) = K.zero := by
  rw [sylv_bezout K m n f g hf hg x hN, h1, h2]; lib_ring

/-- **Example**: Res(x − 1, x − 2) = 1 (Sylvester determinant over Int, by decide). -/
theorem demo_res : det LibInt.intR (1 + 1) (sylv LibInt.intR 1 [-1, 1] [-2, 1]) = 1 := by decide

end LibSylvRes

#print axioms LibSylvRes.sum_cf
#print axioms LibSylvRes.len_zeros_app
#print axioms LibSylvRes.blt_true
#print axioms LibSylvRes.blt_false
#print axioms LibSylvRes.add_sub_left'
#print axioms LibSylvRes.sylv_row_f
#print axioms LibSylvRes.sylv_row_g
#print axioms LibSylvRes.sylv_bezout
#print axioms LibSylvRes.sylv_common_root
#print axioms LibSylvRes.demo_res
