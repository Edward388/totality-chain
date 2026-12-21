/-
  lib/ResMulA.lean — T46 shared library: tail evaluations and the column transform behind Res(f, (x − b) h) = f(b) Res(f, h).
    ev_drop_succ    ev (drop k p) b = p_k + b · ev (drop (k+1) p) b
    cf_drop         (drop j p)_t = p_(j+t)
    len_drop        |p| ≤ j + M ⇒ |drop j p| ≤ M
    Ub, su_entry    U_(kj) = b^(k−j) (j ≤ k), 0 otherwise;  (S U)_(rj) = ev (drop j row_r) b  (|row_r| ≤ N, j < N)
    det_Ub          det U = 1
    ev_drop_lgo     ev (drop j ((x − b)·q with carry c)) b = (c :: q)_j        (lib/ResRoots lgo)
    ev_drop_zeros   ev (drop j (0^i ++ p)) b = b^(i−j) ev p b  (j ≤ i),  ev (drop (j−i) p) b  (i ≤ j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResRoots

namespace LibResMulA
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibResRoots

variable {R : Type} (K : CRing R)

theorem ev_drop_succ (b : R) : ∀ (p : List R) (k : Nat),
    ev K (p.drop k) b = K.add (cf K p k) (K.mul b (ev K (p.drop (k + 1)) b))
  | [], 0 => by show K.zero = K.add K.zero (K.mul b K.zero); lib_ring
  | [], _ + 1 => by show K.zero = K.add K.zero (K.mul b K.zero); lib_ring
  | _ :: _, 0 => rfl
  | _ :: q, k + 1 => ev_drop_succ b q k

theorem cf_drop : ∀ (p : List R) (j t : Nat), cf K (p.drop j) t = cf K p (j + t)
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, t => by rw [Nat.zero_add]; rfl
  | _ :: q, j + 1, t => by
    rw [show j + 1 + t = (j + t) + 1 by lib_nat]
    exact cf_drop q j t

theorem len_drop (M : Nat) : ∀ (p : List R) (j : Nat), p.length ≤ j + M → (p.drop j).length ≤ M
  | [], 0, _ => Nat.zero_le _
  | [], _ + 1, _ => Nat.zero_le _
  | _ :: _, 0, h => Nat.le_trans h (Nat.le_of_eq (by lib_nat))
  | _ :: q, j + 1, h => len_drop M q j (Nat.le_of_succ_le_succ (Nat.le_trans h (Nat.le_of_eq (by lib_nat))))

theorem add_sub_le : ∀ (j N : Nat), j ≤ N → j + (N - j) = N
  | 0, N, _ => by rw [Nat.zero_add]; rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, N + 1, h => by
    rw [Nat.succ_sub_succ, show j + 1 + (N - j) = (j + (N - j)) + 1 by lib_nat, add_sub_le j N (Nat.le_of_succ_le_succ h)]

def Ub (b : R) : Nat → Nat → R := fun k j => cond (Nat.blt k j) K.zero (pw K b (k - j))

theorem blt_of_lt {k j : Nat} (h : k < j) : Nat.blt k j = true := Nat.ble_eq_true_of_le h

theorem blt_false_of_le {k j : Nat} (h : j ≤ k) : Nat.blt k j = false := by
  cases e : Nat.blt k j with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl _)

/-- **(S U)_(rj) = ev (drop j row) b.** -/
theorem su_entry (b : R) (N : Nat) (p : List R) (hp : p.length ≤ N) (j : Nat) (hj : j ≤ N) :
    sum (toSemi K) (fun k => K.mul (cf K p k) (Ub K b k j)) (rng N) = ev K (p.drop j) b := by
  have hN : N = j + (N - j) := (add_sub_le j N hj).symm
  rw [hN, sum_rng_add]
  have z : sum (toSemi K) (fun k => K.mul (cf K p k) (Ub K b k j)) (rng j) = K.zero :=
    (sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun k hk => by
      show K.mul _ (cond (Nat.blt k j) K.zero _) = K.zero
      rw [blt_of_lt (LibBinom.mem_rng hk)]; show K.mul _ K.zero = K.zero; lib_ring)).trans (sum_zero (toSemi K) _)
  rw [z]
  have t : sum (toSemi K) (fun t => K.mul (cf K p (j + t)) (Ub K b (j + t) j)) (rng (N - j))
      = sum (toSemi K) (fun t => K.mul (cf K (p.drop j) t) (pw K b t)) (rng (N - j)) :=
    sum_ext (toSemi K) _ _ (fun t => by
      show K.mul _ (cond (Nat.blt (j + t) j) K.zero (pw K b (j + t - j))) = _
      rw [blt_false_of_le (Nat.le_add_right j t), add_sub_left', cf_drop]; rfl) _
  rw [t, sum_cf K b _ _ (len_drop (N - j) p j (hN ▸ hp))]
  show K.add K.zero _ = _; lib_ring

theorem det_Ub (b : R) (N : Nat) : det K N (Ub K b) = K.one := by
  rw [det_lower K N _ (fun i j hij _ => by
    show cond (Nat.blt i j) K.zero _ = K.zero; rw [blt_of_lt hij]; rfl)]
  exact LibResLin.diag_one K N _ (fun i _ => by
    show cond (Nat.blt i i) K.zero (pw K b (i - i)) = K.one
    rw [blt_false_of_le (Nat.le_refl i), show i - i = 0 from add_sub_left' i 0]; rfl)

theorem ev_drop_lgo (b : R) : ∀ (q : List R) (c : R) (j : Nat), ev K ((lgo K b q c).drop j) b = cf K (c :: q) j
  | [], c, 0 => by show K.add c (K.mul b K.zero) = c; lib_ring
  | [], _, 1 => rfl
  | [], _, _ + 2 => rfl
  | d :: q, c, 0 => by
    show K.add (K.add c (K.neg (K.mul b d))) (K.mul b (ev K (lgo K b q d) b)) = c
    have := ev_drop_lgo b q d 0
    rw [show (lgo K b q d).drop 0 = lgo K b q d from rfl] at this
    rw [this]; show K.add (K.add c (K.neg (K.mul b d))) (K.mul b d) = c; lib_ring
  | d :: q, _, j + 1 => ev_drop_lgo b q d j

theorem ev_drop_zeros_le (b : R) (p : List R) : ∀ (i j : Nat), j ≤ i →
    ev K ((zeros K i ++ p).drop j) b = K.mul (pw K b (i - j)) (ev K p b)
  | i, 0, _ => by rw [Nat.sub_zero]; exact ev_zeros K p b i
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, j + 1, h => by
    rw [Nat.succ_sub_succ]
    exact ev_drop_zeros_le b p i j (Nat.le_of_succ_le_succ h)

theorem ev_drop_zeros_ge (b : R) (p : List R) : ∀ (i j : Nat),
    ev K ((zeros K i ++ p).drop (i + j)) b = ev K (p.drop j) b
  | 0, j => by rw [Nat.zero_add]; rfl
  | i + 1, j => by
    rw [show i + 1 + j = (i + j) + 1 by lib_nat]
    exact ev_drop_zeros_ge b p i j

end LibResMulA

#print axioms LibResMulA.ev_drop_succ
#print axioms LibResMulA.cf_drop
#print axioms LibResMulA.len_drop
#print axioms LibResMulA.add_sub_le
#print axioms LibResMulA.blt_of_lt
#print axioms LibResMulA.blt_false_of_le
#print axioms LibResMulA.su_entry
#print axioms LibResMulA.det_Ub
#print axioms LibResMulA.ev_drop_lgo
#print axioms LibResMulA.ev_drop_zeros_le
#print axioms LibResMulA.ev_drop_zeros_ge
