/-
  lib/SU2LevelSpec.lean — T46 shared library: S-matrix (spectral) formula for level-k walks with arbitrary end points
  V k i m c (lib/SU2LevelStart) and for their trace, at a primitive N-th root of unity q (N = 2k + 4, q q' = 1, domain),
  t_j = q^j + q'^j, s_a(j) = (q^j)^(a+1) − (q'^j)^(a+1).
    point_V       s_c s_i t_j^m = s_c s_0 Σ_(n≤k) V k i m n chi_n(t_j)          (i ≤ k)
    V_spectral    Σ_(j<N) s_c s_i t_j^m = −2N V k i m c                        (i, c ≤ k)
    V_trace       Σ_(i≤k) (−2N) V k i m i = Σ_(j<N) (Σ_(i≤k) s_i(j)^2) t_j^m   (closed walks from all starts)
    s0_sq         s_0(j)^2 = t_j^2 − 4
    sq_rows       Σ_(i≤k) s_i(j)^2 = s_0(j)^2 Σ_(n≤k) chi_n(t_j)^2
    sq_rows_val   s_0(j) = 0  or  Σ_(i≤k) s_i(j)^2 = −2(k + 2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelSym
import lib.SU2WalkSpec
import lib.SU2Verlinde

namespace LibSU2LevelSpec
open DetChain LibRing LibCharOrth LibSU2SMatrix LibSU2VerlindeInv LibSU2VerlindeGen LibSU2VerlindeTrunc LibSU2Walks
  LibSU2WalkSpec LibSU2LevelStart LibSU2LevelSym LibSU2Verlinde

variable {R : Type} (K : CRing R)

/-- **Pointwise: s_c s_i t_j^m = s_c s_0 Σ_(n≤k) V k i m n chi_n(t_j).** -/
theorem point_V (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (k i : Nat) (hi : i ≤ k)
    (hN : pw K q (k + k + 4) = K.one) (c m j : Nat) :
    K.mul (sv K q q' c j) (K.mul (sv K q q' i j) (pw K (tp K q q' j) m))
      = K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (sS K (fun n => K.mul (castN K (V k i m n)) (ch K q q' n j)) (k + 1))) := by
  have z : K.mul (sv K q q' 0 j) (ch K q q' (k + 1) j) = K.zero := by rw [s0_chi K q q' hq, s_k1 K q q' hq k hN j]
  rw [← s0_chi K q q' hq i j]
  match hK _ _ z with
  | Or.inl h0 =>
    rw [h0]; generalize sv K q q' c j = u; generalize pw K (tp K q q' j) m = x; generalize ch K q q' i j = y; lib_ring
  | Or.inr h1 =>
    have e := V_expand K (tp K q q' j) k i hi h1 m
    show _ = K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j)
      (sS K (fun n => K.mul (castN K (V k i m n)) (LibSU2Char.chi K (tp K q q' j) K.one n)) (k + 1)))
    rw [← e]
    show K.mul _ (K.mul (K.mul _ (LibSU2Char.chi K (tp K q q' j) K.one i)) _) = _
    generalize sv K q q' c j = u; generalize sv K q q' 0 j = v; generalize pw K (tp K q q' j) m = x
    generalize LibSU2Char.chi K (tp K q q' j) K.one i = y; lib_ring

/-- **Spectral formula: Σ_(j<N) s_c s_i t_j^m = −2N V k i m c.** -/
theorem V_spectral (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (m i c : Nat) (hi : i ≤ k) (hc : c ≤ k) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' i j) (pw K (tp K q q' j) m))) N
      = K.mul (castN K (V k i m c)) (K.neg (K.add (castN K N) (castN K N))) := by
  have hN4 : pw K q (k + k + 4) = K.one := by rw [← hNk]; exact hN
  rw [sS_congr K _ _ (point_V K hK q q' hq k i hi hN4 c m) N, walk_swap,
    single K _ _ c (k + 1) (fun n hn hne => T_ne K q q' N k hNk hP hK hq hN n c (Nat.le_of_lt_succ hn) hc hne)
      (Nat.lt_succ_of_le hc),
    T_eq K q q' N k hNk hP hK hq hN c hc]

/-- Σ_(i≤k) s_i(j)^2. -/
def rows (q q' : R) (k j : Nat) : R := sS K (fun i => K.mul (sv K q q' i j) (sv K q q' i j)) (k + 1)

/-- **Trace: Σ_(i≤k) (−2N) V k i m i = Σ_(j<N) (Σ_(i≤k) s_i(j)^2) t_j^m.** -/
theorem V_trace (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (m : Nat) :
    sS K (fun i => K.mul (castN K (V k i m i)) (K.neg (K.add (castN K N) (castN K N)))) (k + 1)
      = sS K (fun j => K.mul (rows K q q' k j) (pw K (tp K q q' j) m)) N := by
  rw [sS_congr_lt K _ (fun i => sS K (fun j => K.mul (sv K q q' i j) (K.mul (sv K q q' i j) (pw K (tp K q q' j) m))) N) (k + 1)
      (fun i hi => (V_spectral K hK q q' hq N k hNk hP hN m i i (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hi)).symm),
    ← sS_swap K (fun j i => K.mul (sv K q q' i j) (K.mul (sv K q q' i j) (pw K (tp K q q' j) m))) (k + 1) N]
  exact sS_congr K _ _ (fun j => by
    show _ = K.mul (rows K q q' k j) (pw K (tp K q q' j) m)
    have e : K.mul (rows K q q' k j) (pw K (tp K q q' j) m) = K.mul (pw K (tp K q q' j) m) (rows K q q' k j) := by
      generalize rows K q q' k j = a; generalize pw K (tp K q q' j) m = b; lib_ring
    rw [e]; unfold rows; rw [← sS_mul_left]
    exact sS_congr K _ _ (fun i => by
      generalize sv K q q' i j = a; generalize pw K (tp K q q' j) m = b; lib_ring) (k + 1)) N

/-- **s_0(j)^2 = t_j^2 − 4.** -/
theorem s0_sq (q q' : R) (hq : K.mul q q' = K.one) (j : Nat) :
    K.mul (sv K q q' 0 j) (sv K q q' 0 j) = K.add (K.mul (tp K q q' j) (tp K q q' j)) (K.neg (castN K 4)) := by
  have h : K.mul (pw K q j) (pw K q' j) = K.one := by
    have e := xy_one K q q' hq j 1
    have e' : K.mul (K.mul K.one (pw K q j)) (K.mul K.one (pw K q' j)) = K.one := e
    rw [← e']; generalize pw K q j = x; generalize pw K q' j = y; lib_ring
  show K.mul (K.add (K.mul K.one (pw K q j)) (K.neg (K.mul K.one (pw K q' j)))) (K.add (K.mul K.one (pw K q j)) (K.neg (K.mul K.one (pw K q' j))))
    = K.add (K.mul (K.add (pw K q j) (pw K q' j)) (K.add (pw K q j) (pw K q' j)))
        (K.neg (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))
  generalize pw K q j = x at h ⊢; generalize pw K q' j = y at h ⊢
  have r : K.mul (K.add (K.mul K.one x) (K.neg (K.mul K.one y))) (K.add (K.mul K.one x) (K.neg (K.mul K.one y)))
      = K.add (K.mul (K.add x y) (K.add x y)) (K.neg (K.add (K.mul x y) (K.add (K.mul x y) (K.add (K.mul x y) (K.add (K.mul x y) K.zero))))) := by
    lib_ring
  rw [r, h]

/-- **Σ_(i≤k) s_i(j)^2 = s_0(j)^2 Σ_(n≤k) chi_n(t_j)^2.** -/
theorem sq_rows (q q' : R) (hq : K.mul q q' = K.one) (j : Nat) : ∀ k,
    rows K q q' k j = K.mul (K.mul (sv K q q' 0 j) (sv K q q' 0 j)) (sqS K (tp K q q' j) k)
  | 0 => by
    show K.add (K.mul (sv K q q' 0 j) (sv K q q' 0 j)) K.zero
      = K.mul (K.mul (sv K q q' 0 j) (sv K q q' 0 j)) (K.mul K.one K.one)
    generalize sv K q q' 0 j = a; lib_ring
  | k + 1 => by
    have ih := sq_rows q q' hq j k
    have es := s0_chi K q q' hq (k + 1) j
    show K.add (K.mul (sv K q q' (k + 1) j) (sv K q q' (k + 1) j)) (rows K q q' k j)
      = K.mul (K.mul (sv K q q' 0 j) (sv K q q' 0 j))
          (K.add (sqS K (tp K q q' j) k) (K.mul (ch K q q' (k + 1) j) (ch K q q' (k + 1) j)))
    rw [ih, ← es]
    generalize sv K q q' 0 j = a; generalize ch K q q' (k + 1) j = b; generalize sqS K (tp K q q' j) k = c; lib_ring

/-- **Global dimension in S-matrix rows: s_0(j) = 0 or Σ_(i≤k) s_i(j)^2 = −2(k + 2).** -/
theorem sq_rows_val (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (k : Nat) (hN : pw K q (k + k + 4) = K.one) (j : Nat) :
    sv K q q' 0 j = K.zero ∨ rows K q q' k j = K.neg (castN K (2 * (k + 2))) := by
  have z : K.mul (sv K q q' 0 j) (ch K q q' (k + 1) j) = K.zero := by rw [s0_chi K q q' hq, s_k1 K q q' hq k hN j]
  match hK _ _ z with
  | Or.inl h0 => exact Or.inl h0
  | Or.inr h1 =>
    refine Or.inr ?_
    rw [sq_rows K q q' hq j k, s0_sq K q q' hq j, ← global_dim K (tp K q q' j) k h1]
    generalize tp K q q' j = t; generalize sqS K t k = S; generalize castN K 4 = f; lib_ring

end LibSU2LevelSpec

#print axioms LibSU2LevelSpec.point_V
#print axioms LibSU2LevelSpec.V_spectral
#print axioms LibSU2LevelSpec.V_trace
#print axioms LibSU2LevelSpec.s0_sq
#print axioms LibSU2LevelSpec.sq_rows
#print axioms LibSU2LevelSpec.sq_rows_val
