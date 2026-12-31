/-
  lib/TridiagEig.lean — T46 shared library, cycle 395 (G69): eigenvectors of constant tridiagonal matrices.

  T = tri (diagonal s, superdiagonal 1, subdiagonal xy), size m, v_k = h_k(x, y) (TridiagConst.hS):
    pick_out    t ≥ m ⇒ Σ_{k<m} [k = t] f k = 0
    split3      T_jk v_k = [k = j] s v_k + [k = j+1] v_k + [k+1 = j] xy v_k
    tri_eig     h_m(x, y) = 0, j < m ⇒ (T v)_j = (s + x + y) v_j
  (h_{j+2} = (x+y) h_{j+1} − xy h_j is the eigen-equation; boundary conditions h_{−1} = 0 (not used in the formula) and h_m = 0.
   x = e^{iθ}, y = e^{−iθ}: algebraic version of the sine eigenvectors of the discrete Laplacian.)
  Lean 4 core only, no axioms.
-/
import lib.DiagConic

namespace LibTridiagEig
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibTridiag LibTridiagConst

variable {R : Type} (K : CRing R)

theorem pick_out (m t : Nat) (ht : m ≤ t) (f : Nat → R) :
    sum (toSemi K) (fun k => K.mul (indK (toSemi K) (decide (k = t))) (f k)) (rng m) = K.zero := by
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng m) (fun k hk => by
    rw [decide_eq_false (fun (e : k = t) => by subst e; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (LibBinom.mem_rng hk) ht))]
    show K.mul K.zero (f k) = K.zero; lib_ring)]
  exact sum_zero (toSemi K) _

theorem pick_le (m t : Nat) (f : Nat → R) (hf : m ≤ t → f t = K.zero) :
    sum (toSemi K) (fun k => K.mul (indK (toSemi K) (decide (k = t))) (f k)) (rng m) = f t := by
  cases Nat.decLt t m with
  | isTrue h => exact LibDetKernel.pick_rng K m t h f
  | isFalse h => rw [pick_out K m t (Nat.le_of_not_lt h), hf (Nat.le_of_not_lt h)]

theorem split3 (s x y : R) (v : Nat → R) (j k : Nat) :
    K.mul (tri K (fun _ => s) (fun _ => K.one) (fun _ => K.mul x y) j k) (v k)
      = K.add (K.add (K.mul (indK (toSemi K) (decide (k = j))) (K.mul s (v k)))
          (K.mul (indK (toSemi K) (decide (k = j + 1))) (v k)))
          (K.mul (indK (toSemi K) (decide (k + 1 = j))) (K.mul (K.mul x y) (v k))) := by
  show K.mul (cond (Nat.beq j k) s (cond (Nat.beq (j + 1) k) K.one (cond (Nat.beq j (k + 1)) (K.mul x y) K.zero))) (v k) = _
  cases Nat.decEq k j with
  | isTrue e =>
    subst e
    rw [LibMod.beq_self, decide_eq_true rfl, decide_eq_false (Nat.ne_of_lt (Nat.lt_succ_self k)),
      decide_eq_false (Nat.ne_of_gt (Nat.lt_succ_self k))]
    show K.mul s (v k) = K.add (K.add (K.mul K.one (K.mul s (v k))) (K.mul K.zero (v k))) (K.mul K.zero (K.mul (K.mul x y) (v k)))
    lib_ring
  | isFalse e =>
    rw [LibDetAlt.beq_ne (fun h => e h.symm), decide_eq_false e]
    cases Nat.decEq k (j + 1) with
    | isTrue e2 =>
      subst e2
      rw [LibMod.beq_self, decide_eq_true rfl, decide_eq_false (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self j) (Nat.lt_succ_self (j + 1))))]
      show K.mul K.one (v (j + 1)) = K.add (K.add (K.mul K.zero (K.mul s (v (j + 1)))) (K.mul K.one (v (j + 1))))
        (K.mul K.zero (K.mul (K.mul x y) (v (j + 1))))
      lib_ring
    | isFalse e2 =>
      rw [LibDetAlt.beq_ne (fun h => e2 h.symm), decide_eq_false e2]
      cases Nat.decEq (k + 1) j with
      | isTrue e3 =>
        subst e3
        rw [LibMod.beq_self, decide_eq_true rfl]
        show K.mul (K.mul x y) (v k) = K.add (K.add (K.mul K.zero (K.mul s (v k))) (K.mul K.zero (v k)))
          (K.mul K.one (K.mul (K.mul x y) (v k)))
        lib_ring
      | isFalse e3 =>
        rw [LibDetAlt.beq_ne (fun h => e3 h.symm), decide_eq_false e3]
        show K.mul K.zero (v k) = K.add (K.add (K.mul K.zero (K.mul s (v k))) (K.mul K.zero (v k)))
          (K.mul K.zero (K.mul (K.mul x y) (v k)))
        lib_ring

/-- **h_m(x, y) = 0 ⇒ T (h_k)_k = (s + x + y)(h_k)_k.** -/
theorem tri_eig (s x y : R) (m : Nat) (hm : hS K x y m = K.zero) (j : Nat) (hj : j < m) :
    sum (toSemi K) (fun k => K.mul (tri K (fun _ => s) (fun _ => K.one) (fun _ => K.mul x y) j k) (hS K x y k)) (rng m)
      = K.mul (K.add s (K.add x y)) (hS K x y j) := by
  rw [sum_ext (toSemi K) _ _ (split3 K s x y (hS K x y) j)]
  refine Eq.trans (sum_add (toSemi K) _ _ _) ?_
  have e1 := sum_add (toSemi K) (fun k => K.mul (indK (toSemi K) (decide (k = j))) (K.mul s (hS K x y k)))
    (fun k => K.mul (indK (toSemi K) (decide (k = j + 1))) (hS K x y k)) (rng m)
  show K.add (sum (toSemi K) (fun k => (toSemi K).add _ _) (rng m)) _ = _
  rw [e1]
  show K.add (K.add _ _) _ = _
  rw [LibDetKernel.pick_rng K m j hj (fun k => K.mul s (hS K x y k)),
    pick_le K m (j + 1) (hS K x y) (fun h => by
      rw [show j + 1 = m from Nat.le_antisymm hj h]; exact hm)]
  cases j with
  | zero =>
    rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun k => by
      rw [decide_eq_false (fun (h : k + 1 = 0) => Nat.noConfusion h)]; show K.mul K.zero _ = K.zero; lib_ring)]
    rw [show sum (toSemi K) (fun _ => K.zero) (rng m) = K.zero from sum_zero (toSemi K) _]
    show K.add (K.add (K.mul s K.one) (K.add (K.mul K.one x) (K.mul y K.one))) K.zero = K.mul (K.add s (K.add x y)) K.one
    lib_ring
  | succ j' =>
    rw [sum_ext (toSemi K) _ (fun k => K.mul (indK (toSemi K) (decide (k = j'))) (K.mul (K.mul x y) (hS K x y k)))
      (fun k => by
        rw [LibGS.decide_congr (p := k + 1 = j' + 1) (q := k = j') Nat.succ.inj (fun h => h ▸ rfl)])]
    rw [LibDetKernel.pick_rng K m j' (Nat.lt_trans (Nat.lt_succ_self j') hj) _, hS_rec]
    generalize hS K x y (j' + 1) = P
    generalize hS K x y j' = Q
    lib_ring

end LibTridiagEig

#print axioms LibTridiagEig.pick_out
#print axioms LibTridiagEig.split3
#print axioms LibTridiagEig.tri_eig

#print axioms LibTridiagEig.pick_le
