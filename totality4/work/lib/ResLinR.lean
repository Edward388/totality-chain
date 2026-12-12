/-
  lib/ResLinR.lean — T46 shared library: the resultant with a linear polynomial in the second slot,
  Res(f, x − a) = f(a) (deg f = m; any commutative ring), and the swap Res(x − a, g) = (−1)^n Res(g, x − a).
    len_row_r     row lengths of the Sylvester matrix of f and x − a are ≤ 1 + m
    col0_gen      after col_0 += Σ a^k col_k, column 0 of a coefficient-row matrix is (row r)(a)
    res_lin_r     det (sylv 1 f [−a, 1]) = f(a)
    res_lin_r_root  f(a) = 0 ↔ Res(f, x − a) = 0 (as two implications)
    res_swap_lin  Res(x − a, g) = (−1)^n Res(g, x − a)
    res_prod_r    Res(Π (x − b_i), x − a) = Π (a − b_i)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResRoots

namespace LibResLinR
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibResLin LibDetCol

variable {R : Type} (K : CRing R)

/-- **Column 0 after the operation is the row polynomial at a.** -/
theorem col0_gen (N : Nat) (P : Nat → List R) (a : R) (r : Nat) (hlen : (P r).length ≤ 1 + N) :
    At K (fun i k => cf K (P i) k) (pw K a) N r 0 = ev K (P r) a := by
  have es : sum (toSemi K) (fun j => K.mul (pw K a (j + 1)) (cf K (P r) (j + 1))) (rng N)
      = sum (toSemi K) (fun j => K.mul (cf K (P r) (1 + j)) (pw K a (1 + j))) (rng N) :=
    sum_ext (toSemi K) _ _ (fun j => by rw [show 1 + j = j + 1 by lib_nat]; lib_ring) _
  calc At K (fun i k => cf K (P i) k) (pw K a) N r 0
      = K.add (cf K (P r) 0) (sum (toSemi K) (fun j => K.mul (pw K a (j + 1)) (cf K (P r) (j + 1))) (rng N)) := rfl
    _ = K.add (K.mul (cf K (P r) 0) (pw K a 0))
          (sum (toSemi K) (fun j => K.mul (cf K (P r) (1 + j)) (pw K a (1 + j))) (rng N)) := by
        rw [es]; show _ = K.add (K.mul _ K.one) _; lib_ring
    _ = sum (toSemi K) (fun k => K.mul (cf K (P r) k) (pw K a k)) (rng (1 + N)) := by
        rw [sum_rng_add, LibBinom.sum_rng_one]; rfl
    _ = ev K (P r) a := sum_cf K a _ (1 + N) hlen

theorem len_row_r (m : Nat) (f : List R) (a : R) (hf : f.length = m + 1) (r : Nat) (hr : r < 1 + m) :
    (rowP K 1 f [K.neg a, K.one] r).length ≤ 1 + m := by
  cases r with
  | zero => show (zeros K 0 ++ f).length ≤ 1 + m; rw [len_zeros_app, hf]; exact Nat.le_of_eq (by lib_nat)
  | succ i =>
    show (zeros K i ++ [K.neg a, K.one]).length ≤ 1 + m
    rw [len_zeros_app]
    have : i + 1 ≤ m := Nat.le_of_succ_le_succ (Nat.le_trans hr (Nat.le_of_eq (show 1 + m = m + 1 by lib_nat)))
    exact Nat.le_trans (Nat.le_of_eq (show i + 2 = 1 + (i + 1) by lib_nat)) (Nat.add_le_add_left this 1)

/-- **Res(f, x − a) = f(a).** -/
theorem res_lin_r (m : Nat) (f : List R) (a : R) (hf : f.length = m + 1) :
    det K (1 + m) (sylv K 1 f [K.neg a, K.one]) = ev K f a := by
  rw [show 1 + m = m + 1 by lib_nat]
  have h1 := det_lincomb K (m + 1) (sylv K 1 f [K.neg a, K.one]) (pw K a) m (Nat.lt_succ_self m)
  rw [← h1, det_col_expand]
  have hc : ∀ r, r < m + 1 → At K (sylv K 1 f [K.neg a, K.one]) (pw K a) m r 0 = ev K (rowP K 1 f [K.neg a, K.one] r) a :=
    fun r hr => col0_gen K m (rowP K 1 f [K.neg a, K.one]) a r
      (len_row_r K m f a hf r (Nat.lt_of_lt_of_le hr (Nat.le_of_eq (by lib_nat))))
  have hm : cminor (At K (sylv K 1 f [K.neg a, K.one]) (pw K a) m) 0
      = fun i k => cf K (zeros K i ++ [K.neg a, K.one]) (k + 1) := rfl
  have p3 : det K m (cminor (At K (sylv K 1 f [K.neg a, K.one]) (pw K a) m) 0) = K.one := by
    rw [hm, det_lower K m _ (fun i j hij _ => cf_lin_upper K a i (j + 1) (Nat.succ_lt_succ hij))]
    exact diag_one K m _ (fun i _ => cf_lin_diag K a i)
  rw [show m + 1 = 1 + m by lib_nat, sum_rng_add, LibBinom.sum_rng_one]
  have p1 : sum (toSemi K) (fun j => K.mul (K.mul (sg K (1 + j)) (At K (sylv K 1 f [K.neg a, K.one]) (pw K a) m (1 + j) 0))
      (det K m (cminor (At K (sylv K 1 f [K.neg a, K.one]) (pw K a) m) (1 + j)))) (rng m) = K.zero :=
    (sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng m) (fun j hj => by
      have hjm := LibBinom.mem_rng hj
      rw [hc (1 + j) (by
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjm 1) (Nat.le_of_eq (by lib_nat)))]
      rw [show 1 + j = j + 1 by lib_nat]
      show K.mul (K.mul (sg K (j + 1)) (ev K (zeros K j ++ [K.neg a, K.one]) a)) _ = K.zero
      rw [ev_zeros, ev_lin]; lib_ring)).trans (sum_zero (toSemi K) _)
  rw [p1, hc 0 (Nat.succ_pos m), p3]
  show K.add (K.mul (K.mul K.one (ev K (zeros K 0 ++ f) a)) K.one) K.zero = _
  show K.add (K.mul (K.mul K.one (ev K f a)) K.one) K.zero = _
  lib_ring

theorem res_lin_r_root (m : Nat) (f : List R) (a : R) (hf : f.length = m + 1) :
    (ev K f a = K.zero → det K (1 + m) (sylv K 1 f [K.neg a, K.one]) = K.zero) ∧
    (det K (1 + m) (sylv K 1 f [K.neg a, K.one]) = K.zero → ev K f a = K.zero) := by
  rw [res_lin_r K m f a hf]; exact ⟨fun h => h, fun h => h⟩

/-- **Res(x − a, g) = (−1)^n Res(g, x − a).** -/
theorem res_swap_lin (n : Nat) (a : R) (g : List R) (hg : g.length = n + 1) :
    det K (n + 1) (sylv K n [K.neg a, K.one] g) = K.mul (sg K n) (det K (1 + n) (sylv K 1 g [K.neg a, K.one])) := by
  rw [res_lin K n a g hg, res_lin_r K n g a hg]

/-- **Res(Π (x − b_i), x − a) = Π (a − b_i).** -/
theorem res_prod_r (a : R) (bs : List R) :
    det K (1 + bs.length) (sylv K 1 (LibResRoots.prodLin K bs) [K.neg a, K.one]) = LibPolyFactor.prodX K a bs := by
  rw [res_lin_r K bs.length _ a (LibResRoots.len_prodLin K bs), LibResRoots.ev_prodLin]

end LibResLinR

#print axioms LibResLinR.col0_gen
#print axioms LibResLinR.len_row_r
#print axioms LibResLinR.res_lin_r
#print axioms LibResLinR.res_lin_r_root
#print axioms LibResLinR.res_swap_lin
#print axioms LibResLinR.res_prod_r
