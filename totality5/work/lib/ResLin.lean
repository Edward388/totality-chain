/-
  lib/ResLin.lean — T46 shared library: the resultant with a linear polynomial, Res(x − a, g) = (−1)^n g(a)
  (deg g = n; any commutative ring), by the column operation col_0 += Σ_k a^k col_k.
    det_col_addmul    col_k += c · col_j (j ≠ k) leaves det unchanged
    At, det_lincomb   col_0 := col_0 + Σ_(j<t) c_(j+1) col_(j+1) leaves det unchanged
    diag_one          diagProd A n = 1 when the diagonal is 1
    beq_self, cf_lin_diag, cf_lin_upper, ev_lin, col0   helpers (col0: column 0 after the operation is row r at a)
    res_lin           det (sylv n [−a, 1] g) = (−1)^n g(a)
    res_lin_root      g(a) = 0 ⇒ Res = 0, and Res = 0 ⇒ g(a) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SylvRes
import lib.DetCol
import lib.DetRowsSmul
import lib.Fermat
import lib.Euler

namespace LibResLin
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibDetCol

variable {R : Type} (K : CRing R)

theorem beq_self : ∀ k : Nat, Nat.beq k k = true
  | 0 => rfl
  | k + 1 => beq_self k

/-- **Adding a multiple of another column does not change det.** -/
theorem det_col_addmul (n : Nat) (A B : Nat → Nat → R) (j k : Nat) (hjk : j ≠ k) (hj : j < n) (hk : k < n) (c : R)
    (h1 : ∀ r, B r k = K.add (A r k) (K.mul c (A r j))) (h2 : ∀ r i, i ≠ k → B r i = A r i) : det K n B = det K n A := by
  have hadd := det_col_add K n A B (fun r i => cond (Nat.beq i k) (K.mul c (A r j)) (A r i)) k hk
    (fun r => by rw [h1 r]; show _ = K.add (A r k) (cond (Nat.beq k k) _ _); rw [beq_self k]; rfl)
    h2 (fun r i hi => by
      show cond (Nat.beq i k) _ _ = _
      cases e : Nat.beq i k with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true e) hi)
  have hsm := det_col_smul K n (fun r i => cond (Nat.beq i k) (A r j) (A r i))
    (fun r i => cond (Nat.beq i k) (K.mul c (A r j)) (A r i)) k c hk
    (fun r => by show cond (Nat.beq k k) _ _ = K.mul c (cond (Nat.beq k k) _ _); rw [beq_self k]; rfl)
    (fun r i hi => by
      show cond (Nat.beq i k) _ _ = cond (Nat.beq i k) _ _
      cases e : Nat.beq i k with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true e) hi)
  have hz := det_col_eq K n (fun r i => cond (Nat.beq i k) (A r j) (A r i)) j k hjk hj hk (fun r => by
    show cond (Nat.beq j k) _ _ = cond (Nat.beq k k) _ _
    rw [beq_self k]
    cases e : Nat.beq j k with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true e) hjk)
  rw [hadd, hsm, hz]; lib_ring

def At (A : Nat → Nat → R) (c : Nat → R) (t : Nat) : Nat → Nat → R := fun r k =>
  cond (Nat.beq k 0) (K.add (A r 0) (sum (toSemi K) (fun j => K.mul (c (j + 1)) (A r (j + 1))) (rng t))) (A r k)

/-- **col_0 := col_0 + Σ_(j<t) c_(j+1) col_(j+1) leaves det unchanged** (t < N). -/
theorem det_lincomb (N : Nat) (A : Nat → Nat → R) (c : Nat → R) : ∀ t, t < N → det K N (At K A c t) = det K N A
  | 0, _ => det_ext K N _ _ (fun r k _ _ => by
      show cond (Nat.beq k 0) (K.add (A r 0) K.zero) (A r k) = A r k
      cases e : Nat.beq k 0 with
      | false => rfl
      | true => rw [Nat.eq_of_beq_eq_true e]; show K.add (A r 0) K.zero = A r 0; lib_ring)
  | t + 1, ht => by
    rw [← det_lincomb N A c t (Nat.lt_of_succ_lt ht)]
    refine det_col_addmul K N (At K A c t) (At K A c (t + 1)) (t + 1) 0 (fun h => Nat.noConfusion h) ht
      (Nat.lt_of_le_of_lt (Nat.zero_le t) (Nat.lt_of_succ_lt ht)) (c (t + 1)) (fun r => ?_) (fun r i hi => ?_)
    · show K.add (A r 0) (sum (toSemi K) _ (rng (t + 1))) = K.add (K.add (A r 0) (sum (toSemi K) _ (rng t))) (K.mul (c (t + 1)) (A r (t + 1)))
      rw [sum_rng_succ]
      show K.add (A r 0) (K.add (sum (toSemi K) _ (rng t)) (K.mul (c (t + 1)) (A r (t + 1)))) = _
      lib_ring
    · show cond (Nat.beq i 0) _ _ = cond (Nat.beq i 0) _ _
      cases e : Nat.beq i 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true e) hi

theorem diag_one : ∀ (n : Nat) (A : Nat → Nat → R), (∀ i, i < n → A i i = K.one) → diagProd K A n = K.one
  | 0, _, _ => rfl
  | n + 1, A, h => by
    show K.mul (A 0 0) (diagProd K (fun i k => A (i + 1) (k + 1)) n) = K.one
    rw [h 0 (Nat.succ_pos n), diag_one n _ (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]; lib_ring

theorem cf_lin_diag (a : R) : ∀ i, cf K (zeros K i ++ [K.neg a, K.one]) (i + 1) = K.one
  | 0 => rfl
  | i + 1 => cf_lin_diag a i

theorem cf_lin_upper (a : R) : ∀ i k, i + 1 < k → cf K (zeros K i ++ [K.neg a, K.one]) k = K.zero
  | 0, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, 1, h => absurd h (Nat.lt_irrefl 1)
  | 0, _ + 2, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | i + 1, k + 1, h => cf_lin_upper a i k (Nat.lt_of_succ_lt_succ h)

theorem ev_lin (a : R) : ev K [K.neg a, K.one] a = K.zero := by
  show K.add (K.neg a) (K.mul a (K.add K.one (K.mul a K.zero))) = K.zero; lib_ring

/-- **Column 0 after the operation is (row r)(a).** -/
theorem col0 (n : Nat) (a : R) (g : List R) (hg : g.length = n + 1) (r : Nat) (hr : r < n + 1) :
    At K (sylv K n [K.neg a, K.one] g) (pw K a) n r 0 = ev K (rowP K n [K.neg a, K.one] g r) a := by
  have hlen : (rowP K n [K.neg a, K.one] g r).length ≤ 1 + n := by
    show (cond (Nat.blt r n) (zeros K r ++ [K.neg a, K.one]) (zeros K (r - n) ++ g)).length ≤ 1 + n
    cases e : Nat.blt r n with
    | true =>
      show (zeros K r ++ [K.neg a, K.one]).length ≤ 1 + n
      rw [len_zeros_app]
      exact Nat.le_trans (Nat.le_of_eq (show r + 2 = 1 + (r + 1) by lib_nat)) (Nat.add_le_add_left (Nat.le_of_ble_eq_true e) 1)
    | false =>
      have hrn : r = n := Nat.le_antisymm (Nat.le_of_lt_succ hr) (match Nat.lt_or_ge r n with
        | Or.inl h => absurd (Nat.ble_eq_true_of_le h) (by show ¬ Nat.blt r n = true; rw [e]; exact Bool.noConfusion)
        | Or.inr h => h)
      show (zeros K (r - n) ++ g).length ≤ 1 + n
      rw [hrn, Nat.sub_self, len_zeros_app, hg]; exact Nat.le_of_eq (by lib_nat)
  have es : sum (toSemi K) (fun j => K.mul (pw K a (j + 1)) (cf K (rowP K n [K.neg a, K.one] g r) (j + 1))) (rng n)
      = sum (toSemi K) (fun j => K.mul (cf K (rowP K n [K.neg a, K.one] g r) (1 + j)) (pw K a (1 + j))) (rng n) :=
    sum_ext (toSemi K) _ _ (fun j => by rw [show 1 + j = j + 1 by lib_nat]; lib_ring) _
  calc At K (sylv K n [K.neg a, K.one] g) (pw K a) n r 0
      = K.add (cf K (rowP K n [K.neg a, K.one] g r) 0)
          (sum (toSemi K) (fun j => K.mul (pw K a (j + 1)) (cf K (rowP K n [K.neg a, K.one] g r) (j + 1))) (rng n)) := rfl
    _ = K.add (K.mul (cf K (rowP K n [K.neg a, K.one] g r) 0) (pw K a 0))
          (sum (toSemi K) (fun j => K.mul (cf K (rowP K n [K.neg a, K.one] g r) (1 + j)) (pw K a (1 + j))) (rng n)) := by
        rw [es]; show _ = K.add (K.mul _ K.one) _; lib_ring
    _ = sum (toSemi K) (fun k => K.mul (cf K (rowP K n [K.neg a, K.one] g r) k) (pw K a k)) (rng (1 + n)) := by
        rw [sum_rng_add, LibBinom.sum_rng_one]; rfl
    _ = ev K (rowP K n [K.neg a, K.one] g r) a := sum_cf K a _ (1 + n) hlen

/-- **Res(x − a, g) = (−1)^n g(a).** -/
theorem res_lin (n : Nat) (a : R) (g : List R) (hg : g.length = n + 1) :
    det K (n + 1) (sylv K n [K.neg a, K.one] g) = K.mul (sg K n) (ev K g a) := by
  have h1 := det_lincomb K (n + 1) (sylv K n [K.neg a, K.one] g) (pw K a) n (Nat.lt_succ_self n)
  rw [← h1, det_col_expand, sum_rng_succ]
  have p1 : sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (At K (sylv K n [K.neg a, K.one] g) (pw K a) n j 0))
      (det K n (cminor (At K (sylv K n [K.neg a, K.one] g) (pw K a) n) j))) (rng n) = K.zero :=
    (sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng n) (fun j hj => by
      have hjn := LibBinom.mem_rng hj
      rw [col0 K n a g hg j (Nat.lt_succ_of_lt hjn)]
      show K.mul (K.mul (sg K j) (ev K (cond (Nat.blt j n) (zeros K j ++ [K.neg a, K.one]) (zeros K (j - n) ++ g)) a)) _ = K.zero
      rw [blt_true hjn]
      show K.mul (K.mul (sg K j) (ev K (zeros K j ++ [K.neg a, K.one]) a)) _ = K.zero
      rw [ev_zeros, ev_lin]; lib_ring)).trans (sum_zero (toSemi K) _)
  have p2 : At K (sylv K n [K.neg a, K.one] g) (pw K a) n n 0 = ev K g a := by
    rw [col0 K n a g hg n (Nat.lt_succ_self n)]
    show ev K (cond (Nat.blt n n) (zeros K n ++ [K.neg a, K.one]) (zeros K (n - n) ++ g)) a = _
    rw [LibDetRowsSmul.blt_self, Nat.sub_self]; rfl
  have hc : ∀ r k, r < n → cminor (At K (sylv K n [K.neg a, K.one] g) (pw K a) n) n r k
      = cf K (zeros K r ++ [K.neg a, K.one]) (k + 1) := fun r k hr => by
    show At K (sylv K n [K.neg a, K.one] g) (pw K a) n (cond (Nat.blt r n) r (r + 1)) (k + 1) = _
    rw [blt_true hr]
    show cf K (cond (Nat.blt r n) (zeros K r ++ [K.neg a, K.one]) (zeros K (r - n) ++ g)) (k + 1) = _
    rw [blt_true hr]; rfl
  have p3 : det K n (cminor (At K (sylv K n [K.neg a, K.one] g) (pw K a) n) n) = K.one := by
    rw [det_lower K n _ (fun i j hij hjn => by
      rw [hc i j (Nat.lt_trans hij hjn)]; exact cf_lin_upper K a i (j + 1) (Nat.succ_lt_succ hij))]
    exact diag_one K n _ (fun i hi => by rw [hc i i hi]; exact cf_lin_diag K a i)
  rw [p1, p2, p3]
  show K.add K.zero (K.mul (K.mul (sg K n) (ev K g a)) K.one) = _
  lib_ring

/-- **x − a and g have Res = 0 exactly when g(a) = 0.** -/
theorem res_lin_root (n : Nat) (a : R) (g : List R) (hg : g.length = n + 1) :
    (ev K g a = K.zero → det K (n + 1) (sylv K n [K.neg a, K.one] g) = K.zero) ∧
    (det K (n + 1) (sylv K n [K.neg a, K.one] g) = K.zero → ev K g a = K.zero) := by
  rw [res_lin K n a g hg]
  have hs : K.mul (sg K n) (sg K n) = K.one := by
    show K.mul (pw K (K.neg K.one) n) (pw K (K.neg K.one) n) = K.one
    rw [← LibEuler.mul_pw_r K (K.neg K.one) (K.neg K.one) n]
    rw [show K.mul (K.neg K.one) (K.neg K.one) = K.one by lib_ring]; exact LibFermat.pw_one K n
  refine ⟨fun h => by rw [h]; lib_ring, fun h => ?_⟩
  have : ev K g a = K.mul (K.mul (sg K n) (sg K n)) (ev K g a) := by rw [hs]; lib_ring
  rw [this, show K.mul (K.mul (sg K n) (sg K n)) (ev K g a) = K.mul (sg K n) (K.mul (sg K n) (ev K g a)) by lib_ring, h]
  lib_ring

end LibResLin

#print axioms LibResLin.beq_self
#print axioms LibResLin.det_col_addmul
#print axioms LibResLin.det_lincomb
#print axioms LibResLin.diag_one
#print axioms LibResLin.cf_lin_diag
#print axioms LibResLin.cf_lin_upper
#print axioms LibResLin.ev_lin
#print axioms LibResLin.col0
#print axioms LibResLin.res_lin
#print axioms LibResLin.res_lin_root
