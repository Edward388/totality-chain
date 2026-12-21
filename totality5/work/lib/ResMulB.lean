/-
  lib/ResMulB.lean — T46 shared library: multiplicativity of the resultant in a linear factor,
  Res(f, (x − b) h) = f(b) · Res(f, h)   (deg f = m, deg h = n; any commutative ring).
  With M = L (S U), U the tail-evaluation column transform of lib/ResMulA and L the row operation
  row_r −= b · row_(r−1) (1 ≤ r ≤ n): column 0 of M is (f(b), 0, …, 0) and the minor of M at (0, 0) is the
  Sylvester matrix of f and h; det L = det U = 1.
    sum_one, sum_none, sum_first          small sum lemmas
    dl, el, Lm, lm_entry, det_Lm          the row operation and its determinant
    cf_zeros0, ev_drop_zl, cf_shift0      tails of 0^i ++ (x − b) h
    Tm, tm_f, tm_g, Mm, mm_f0, mm_00, mm_fs, mm_g     entries of S U and L S U
    res_mul_lin, res_mul_lin_root         Res(f, (x − b) h) = f(b) Res(f, h)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResMulA
import lib.DetMul

namespace LibResMulB
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibResRoots LibResMulA LibDetCol LibMat

variable {R : Type} (K : CRing R)

theorem sum_one (F : Nat → R) (t : Nat) : ∀ m, t < m → (∀ j, j < m → j ≠ t → F j = K.zero) →
    sum (toSemi K) F (rng m) = F t
  | 0, ht, _ => absurd ht (Nat.not_lt_zero _)
  | m + 1, ht, hF => by
    rw [sum_rng_succ]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with
    | inl e =>
      rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun j hj => hF j (Nat.lt_succ_of_lt (LibBinom.mem_rng hj))
        (fun ej => Nat.lt_irrefl m (by have := LibBinom.mem_rng hj; rw [ej, e] at this; exact this))),
        show sum (toSemi K) (fun _ => K.zero) (rng m) = K.zero from sum_zero (toSemi K) _, e]
      show K.add K.zero (F m) = F m; lib_ring
    | inr hlt =>
      rw [sum_one F t m hlt (fun j hj hne => hF j (Nat.lt_succ_of_lt hj) hne),
        hF m (Nat.lt_succ_self m) (fun e => Nat.lt_irrefl m (e ▸ hlt))]
      show K.add (F t) K.zero = F t; lib_ring

theorem sum_none (F : Nat → R) (m : Nat) (h : ∀ j, j < m → F j = K.zero) : sum (toSemi K) F (rng m) = K.zero :=
  (sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun j hj => h j (LibBinom.mem_rng hj))).trans (sum_zero (toSemi K) _)

theorem sum_first (F : Nat → R) : ∀ n, sum (toSemi K) F (rng (n + 1)) = K.add (F 0) (sum (toSemi K) (fun j => F (j + 1)) (rng n))
  | 0 => by rw [LibBinom.sum_rng_one]; show F 0 = K.add (F 0) K.zero; lib_ring
  | n + 1 => by
    rw [sum_rng_succ, sum_first F n, sum_rng_succ]
    show K.add (K.add (F 0) _) _ = K.add (F 0) (K.add _ _); lib_ring

theorem beq_false {r k : Nat} (h : r ≠ k) : Nat.beq r k = false := by
  cases e : Nat.beq r k with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

def dl (r k : Nat) : R := cond (Nat.beq r k) K.one K.zero
def el (n r k : Nat) : R := cond (Nat.beq r (k + 1) && Nat.ble r n) K.one K.zero
def Lm (n : Nat) (b : R) : Nat → Nat → R := fun r k => K.add (dl K r k) (K.mul (K.neg b) (el K n r k))

theorem dl_sum (N r j : Nat) (hr : r < N) (T : Nat → Nat → R) :
    sum (toSemi K) (fun k => K.mul (dl K r k) (T k j)) (rng N) = T r j := by
  rw [sum_one K _ r N hr (fun k _ hk => by
    show K.mul (cond (Nat.beq r k) K.one K.zero) _ = K.zero
    rw [beq_false (fun e => hk e.symm)]; show K.mul K.zero _ = K.zero; lib_ring)]
  show K.mul (cond (Nat.beq r r) K.one K.zero) _ = _
  rw [LibResLin.beq_self r]; show K.mul K.one _ = _; lib_ring

theorem el_sum_s (n N s j : Nat) (hs : s + 1 ≤ n) (hN : s < N) (T : Nat → Nat → R) :
    sum (toSemi K) (fun k => K.mul (el K n (s + 1) k) (T k j)) (rng N) = T s j := by
  rw [sum_one K _ s N hN (fun k _ hk => by
    show K.mul (cond (Nat.beq s k && Nat.ble (s + 1) n) K.one K.zero) _ = K.zero
    rw [beq_false (fun e => hk e.symm)]; show K.mul K.zero _ = K.zero; lib_ring)]
  show K.mul (cond (Nat.beq s s && Nat.ble (s + 1) n) K.one K.zero) _ = _
  rw [LibResLin.beq_self s, Nat.ble_eq_true_of_le hs]; show K.mul K.one _ = _; lib_ring

theorem el_sum_0 (n N j : Nat) (T : Nat → Nat → R) :
    sum (toSemi K) (fun k => K.mul (el K n 0 k) (T k j)) (rng N) = K.zero :=
  sum_none K _ N (fun _ _ => by show K.mul K.zero _ = K.zero; lib_ring)

theorem el_sum_big (n N r j : Nat) (hr : n < r) (T : Nat → Nat → R) :
    sum (toSemi K) (fun k => K.mul (el K n r k) (T k j)) (rng N) = K.zero :=
  sum_none K _ N (fun k _ => by
    show K.mul (cond (Nat.beq r (k + 1) && Nat.ble r n) K.one K.zero) _ = K.zero
    have hb : Nat.ble r n = false := by
      cases e : Nat.ble r n with
      | false => rfl
      | true => exact absurd (Nat.lt_of_lt_of_le hr (Nat.le_of_ble_eq_true e)) (Nat.lt_irrefl _)
    rw [hb]
    cases Nat.beq r (k + 1) with
    | false => show K.mul K.zero _ = K.zero; lib_ring
    | true => show K.mul K.zero _ = K.zero; lib_ring)

theorem lm_entry (n N : Nat) (b : R) (T : Nat → Nat → R) (r j : Nat) :
    mmul (toSemi K) N (Lm K n b) T r j
      = K.add (sum (toSemi K) (fun k => K.mul (dl K r k) (T k j)) (rng N))
          (K.mul (K.neg b) (sum (toSemi K) (fun k => K.mul (el K n r k) (T k j)) (rng N))) := by
  show sum (toSemi K) (fun k => K.mul (Lm K n b r k) (T k j)) (rng N) = _
  refine (sum_ext (toSemi K) _ (fun k => K.add (K.mul (dl K r k) (T k j)) (K.mul (K.neg b) (K.mul (el K n r k) (T k j))))
    (fun k => by show K.mul (K.add _ (K.mul _ _)) _ = _; lib_ring) _).trans ?_
  refine (sum_add (toSemi K) _ _ _).trans ?_
  exact congrArg (K.add _) (mul_sum (toSemi K) (K.neg b) _ _).symm

theorem det_Lm (n N : Nat) (b : R) : det K N (Lm K n b) = K.one := by
  rw [det_lower K N _ (fun i j hij _ => by
    show K.add (cond (Nat.beq i j) K.one K.zero) (K.mul (K.neg b) (cond (Nat.beq i (j + 1) && Nat.ble i n) K.one K.zero)) = K.zero
    rw [beq_false (Nat.ne_of_lt hij), beq_false (Nat.ne_of_lt (Nat.lt_succ_of_lt hij))]
    show K.add K.zero (K.mul (K.neg b) K.zero) = K.zero; lib_ring)]
  exact LibResLin.diag_one K N _ (fun i _ => by
    show K.add (cond (Nat.beq i i) K.one K.zero) (K.mul (K.neg b) (cond (Nat.beq i (i + 1) && Nat.ble i n) K.one K.zero)) = K.one
    rw [LibResLin.beq_self i, beq_false (Nat.ne_of_lt (Nat.lt_succ_self i))]
    show K.add K.one (K.mul (K.neg b) K.zero) = K.one; lib_ring)

theorem cf_zeros0 (h : List R) : ∀ i, cf K (zeros K i ++ K.zero :: h) 0 = K.zero
  | 0 => rfl
  | _ + 1 => rfl

theorem ev_drop_zl (b : R) (h : List R) : ∀ i j,
    ev K ((zeros K i ++ lgo K b h K.zero).drop j) b = cf K (zeros K i ++ K.zero :: h) j
  | 0, j => ev_drop_lgo K b h K.zero j
  | i + 1, 0 => by
    show K.add K.zero (K.mul b (ev K (zeros K i ++ lgo K b h K.zero) b)) = K.zero
    have := ev_drop_zl b h i 0
    rw [show (zeros K i ++ lgo K b h K.zero).drop 0 = zeros K i ++ lgo K b h K.zero from rfl, cf_zeros0] at this
    rw [this]; lib_ring
  | i + 1, j + 1 => ev_drop_zl b h i j

theorem cf_shift0 (h : List R) : ∀ i j, cf K (zeros K i ++ K.zero :: h) (j + 1) = cf K (zeros K i ++ h) j
  | 0, _ => rfl
  | i + 1, 0 => cf_zeros0 K h i
  | i + 1, j + 1 => cf_shift0 h i j

/-- S U for S = Sylvester(f, (x − b) h) of size n + m + 1. -/
def Tm (n m : Nat) (f h : List R) (b : R) : Nat → Nat → R :=
  mmul (toSemi K) (n + m + 1) (sylv K (n + 1) f (lmul K b h)) (Ub K b)

def Mm (n m : Nat) (f h : List R) (b : R) : Nat → Nat → R :=
  mmul (toSemi K) (n + m + 1) (Lm K n b) (Tm K n m f h b)

theorem tm_f (n m : Nat) (f h : List R) (b : R) (hf : f.length = m + 1) (k j : Nat) (hk : k ≤ n) (hj : j ≤ n + m + 1) :
    Tm K n m f h b k j = ev K ((zeros K k ++ f).drop j) b := by
  have hrow : rowP K (n + 1) f (lmul K b h) k = zeros K k ++ f := by
    show cond (Nat.blt k (n + 1)) _ _ = _; rw [blt_of_lt (Nat.lt_succ_of_le hk)]; rfl
  show sum (toSemi K) (fun k' => K.mul (cf K (rowP K (n + 1) f (lmul K b h) k) k') (Ub K b k' j)) (rng (n + m + 1)) = _
  rw [hrow]
  refine su_entry K b (n + m + 1) _ ?_ j hj
  rw [len_zeros_app, hf]
  exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_right hk (m + 1))

theorem tm_g (n m : Nat) (f h : List R) (b : R) (hh : h.length = n + 1) (i j : Nat) (hi : i < m) (hj : j ≤ n + m + 1) :
    Tm K n m f h b (n + 1 + i) j = cf K (zeros K i ++ K.zero :: h) j := by
  have hrow : rowP K (n + 1) f (lmul K b h) (n + 1 + i) = zeros K i ++ lgo K b h K.zero := by
    show cond (Nat.blt (n + 1 + i) (n + 1)) _ (zeros K (n + 1 + i - (n + 1)) ++ lgo K b h K.zero) = _
    rw [blt_false_of_le (Nat.le_add_right (n + 1) i), add_sub_left']; rfl
  show sum (toSemi K) (fun k' => K.mul (cf K (rowP K (n + 1) f (lmul K b h) (n + 1 + i)) k') (Ub K b k' j)) (rng (n + m + 1)) = _
  rw [hrow, su_entry K b (n + m + 1) _ ?_ j hj, ev_drop_zl]
  rw [len_zeros_app, len_lgo, hh]
  exact Nat.le_trans (Nat.le_of_eq (show i + (n + 1 + 1) = (n + 1) + (i + 1) by lib_nat))
    (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hi) (n + 1)) (Nat.le_of_eq (show (n + 1) + m = n + m + 1 by lib_nat)))

theorem mm_00 (n m : Nat) (f h : List R) (b : R) (hf : f.length = m + 1) : Mm K n m f h b 0 0 = ev K f b := by
  show mmul (toSemi K) (n + m + 1) (Lm K n b) (Tm K n m f h b) 0 0 = _
  rw [lm_entry, dl_sum K _ 0 0 (Nat.succ_pos _), el_sum_0, tm_f K n m f h b hf 0 0 (Nat.zero_le _) (Nat.zero_le _)]
  show K.add (ev K f b) (K.mul (K.neg b) K.zero) = _; lib_ring

theorem mm_f0 (n m : Nat) (f h : List R) (b : R) (hf : f.length = m + 1) (s : Nat) (hs : s + 1 ≤ n) :
    Mm K n m f h b (s + 1) 0 = K.zero := by
  show mmul (toSemi K) (n + m + 1) (Lm K n b) (Tm K n m f h b) (s + 1) 0 = _
  have hN : s + 1 < n + m + 1 := Nat.lt_succ_of_le (Nat.le_trans hs (Nat.le_add_right n m))
  rw [lm_entry, dl_sum K _ (s + 1) 0 hN, el_sum_s K n _ s 0 hs (Nat.lt_of_succ_lt hN),
    tm_f K n m f h b hf (s + 1) 0 hs (Nat.zero_le _), tm_f K n m f h b hf s 0 (Nat.le_of_succ_le hs) (Nat.zero_le _)]
  show K.add (ev K (zeros K (s + 1) ++ f) b) (K.mul (K.neg b) (ev K (zeros K s ++ f) b)) = K.zero
  rw [ev_zeros, ev_zeros]
  show K.add (K.mul (K.mul (pw K b s) b) (ev K f b)) (K.mul (K.neg b) (K.mul (pw K b s) (ev K f b))) = K.zero
  lib_ring

theorem mm_fs (n m : Nat) (f h : List R) (b : R) (hf : f.length = m + 1) (s j : Nat) (hs : s + 1 ≤ n) (hj : j + 1 ≤ n + m + 1) :
    Mm K n m f h b (s + 1) (j + 1) = cf K (zeros K s ++ f) j := by
  show mmul (toSemi K) (n + m + 1) (Lm K n b) (Tm K n m f h b) (s + 1) (j + 1) = _
  have hN : s + 1 < n + m + 1 := Nat.lt_succ_of_le (Nat.le_trans hs (Nat.le_add_right n m))
  rw [lm_entry, dl_sum K _ (s + 1) (j + 1) hN, el_sum_s K n _ s (j + 1) hs (Nat.lt_of_succ_lt hN),
    tm_f K n m f h b hf (s + 1) (j + 1) hs hj, tm_f K n m f h b hf s (j + 1) (Nat.le_of_succ_le hs) hj]
  show K.add (ev K ((zeros K s ++ f).drop j) b) (K.mul (K.neg b) (ev K ((zeros K s ++ f).drop (j + 1)) b)) = _
  rw [ev_drop_succ K b (zeros K s ++ f) j]; lib_ring

theorem mm_g (n m : Nat) (f h : List R) (b : R) (hh : h.length = n + 1) (i j : Nat) (hi : i < m) (hj : j ≤ n + m + 1) :
    Mm K n m f h b (n + 1 + i) j = cf K (zeros K i ++ K.zero :: h) j := by
  show mmul (toSemi K) (n + m + 1) (Lm K n b) (Tm K n m f h b) (n + 1 + i) j = _
  have hN : n + 1 + i < n + m + 1 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (n + 1)) (Nat.le_of_eq (by lib_nat))
  rw [lm_entry, dl_sum K _ _ j hN, el_sum_big K n _ _ j (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right _ i)),
    tm_g K n m f h b hh i j hi hj]
  show K.add _ (K.mul (K.neg b) K.zero) = _; lib_ring

theorem det_Mm (n m : Nat) (f h : List R) (b : R) :
    det K (n + m + 1) (Mm K n m f h b) = det K (n + m + 1) (sylv K (n + 1) f (lmul K b h)) := by
  show det K (n + m + 1) (mmul (toSemi K) (n + m + 1) (Lm K n b) (mmul (toSemi K) (n + m + 1) (sylv K (n + 1) f (lmul K b h)) (Ub K b))) = _
  refine (LibDetMul.det_mul K _ _ _).trans ?_
  rw [det_Lm]
  refine (congrArg (K.mul K.one) (LibDetMul.det_mul K _ _ _)).trans ?_
  rw [det_Ub]; lib_ring

/-- **Res(f, (x − b) h) = f(b) · Res(f, h).** -/
theorem res_mul_lin (m n : Nat) (f h : List R) (b : R) (hf : f.length = m + 1) (hh : h.length = n + 1) :
    det K ((n + 1) + m) (sylv K (n + 1) f (lmul K b h)) = K.mul (ev K f b) (det K (n + m) (sylv K n f h)) := by
  rw [show (n + 1) + m = n + m + 1 by lib_nat, ← det_Mm, det_col_expand, sum_first]
  have hz : sum (toSemi K) (fun j => K.mul (K.mul (sg K (j + 1)) (Mm K n m f h b (j + 1) 0))
      (det K (n + m) (cminor (Mm K n m f h b) (j + 1)))) (rng (n + m)) = K.zero :=
    sum_none K _ _ (fun r hr => by
      have h0 : Mm K n m f h b (r + 1) 0 = K.zero := by
        cases Nat.lt_or_ge r n with
        | inl hrn => exact mm_f0 K n m f h b hf r hrn
        | inr hrn =>
          obtain ⟨i, hi⟩ := Nat.le.dest hrn
          have e : r + 1 = n + 1 + i := by rw [← hi]; lib_nat
          rw [e, mm_g K n m f h b hh i 0 (by
            have : n + i < n + m := by rw [hi]; exact hr
            exact Nat.lt_of_add_lt_add_left this) (Nat.zero_le _)]
          exact cf_zeros0 K h i
      rw [h0]; lib_ring)
  rw [hz, mm_00 K n m f h b hf]
  have hm : det K (n + m) (cminor (Mm K n m f h b) 0) = det K (n + m) (sylv K n f h) :=
    det_ext K (n + m) _ _ (fun r j hr hj => by
      show Mm K n m f h b (r + 1) (j + 1) = cf K (rowP K n f h r) j
      have hj1 : j + 1 ≤ n + m + 1 := Nat.succ_le_succ (Nat.le_of_lt hj)
      cases Nat.lt_or_ge r n with
      | inl hrn =>
        rw [mm_fs K n m f h b hf r j hrn hj1]
        show _ = cf K (cond (Nat.blt r n) _ _) j
        rw [blt_of_lt hrn]; rfl
      | inr hrn =>
        obtain ⟨i, hi⟩ := Nat.le.dest hrn
        have e : r + 1 = n + 1 + i := by rw [← hi]; lib_nat
        have him : i < m := by
          have : n + i < n + m := by rw [hi]; exact hr
          exact Nat.lt_of_add_lt_add_left this
        rw [e, mm_g K n m f h b hh i (j + 1) him hj1, cf_shift0]
        show _ = cf K (cond (Nat.blt r n) _ (zeros K (r - n) ++ h)) j
        rw [blt_false_of_le hrn, ← hi, add_sub_left']; rfl)
  rw [hm]
  show K.add (K.mul (K.mul K.one (ev K f b)) _) K.zero = _; lib_ring

/-- **Res(f, (x − b) h) = 0 when f(b) = 0.** -/
theorem res_mul_lin_root (m n : Nat) (f h : List R) (b : R) (hf : f.length = m + 1) (hh : h.length = n + 1)
    (hb : ev K f b = K.zero) : det K ((n + 1) + m) (sylv K (n + 1) f (lmul K b h)) = K.zero := by
  rw [res_mul_lin K m n f h b hf hh, hb]; lib_ring

end LibResMulB

#print axioms LibResMulB.sum_one
#print axioms LibResMulB.sum_none
#print axioms LibResMulB.sum_first
#print axioms LibResMulB.beq_false
#print axioms LibResMulB.dl_sum
#print axioms LibResMulB.el_sum_s
#print axioms LibResMulB.el_sum_0
#print axioms LibResMulB.el_sum_big
#print axioms LibResMulB.lm_entry
#print axioms LibResMulB.det_Lm
#print axioms LibResMulB.cf_zeros0
#print axioms LibResMulB.ev_drop_zl
#print axioms LibResMulB.cf_shift0
#print axioms LibResMulB.tm_f
#print axioms LibResMulB.tm_g
#print axioms LibResMulB.mm_00
#print axioms LibResMulB.mm_f0
#print axioms LibResMulB.mm_fs
#print axioms LibResMulB.mm_g
#print axioms LibResMulB.det_Mm
#print axioms LibResMulB.res_mul_lin
#print axioms LibResMulB.res_mul_lin_root
