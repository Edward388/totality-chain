/-
  lib/ResTop.lean — T46 shared library: dropping a zero top coefficient of g in the Sylvester resultant
  when f is monic, and the reduction Res(f, g) = ± Res(f, g mod f).
    cf_ge, cf_zeros_ge     coefficients past the length vanish
    colc, det_colc          cycling the last column to the front costs sg N
    res_drop_top            cf f m = 1, cf g j = 0 (j ≥ n + 1) ⇒ Res_(n+1)(f, g) = (−1)^m Res_n(f, g)
    res_drop                iterated: Res_(d+e)(f, g) = ((−1)^m)^e Res_d(f, g) when deg g ≤ d
    res_mod                 g' = g + h f, deg g ≤ d ⇒ Res_(d+e)(f, g') = ((−1)^m)^e Res_d(f, g)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResRed
import lib.ResSwap
import lib.DetCol

namespace LibResTop
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibResMulA LibResMulB LibDetCol LibMat LibDetTrans
  LibResSwap LibResRed

variable {R : Type} (K : CRing R)

theorem cf_ge : ∀ (p : List R) (k : Nat), p.length ≤ k → cf K p k = K.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: p, k + 1, h => cf_ge p k (Nat.le_of_succ_le_succ h)

theorem cf_zeros_congr (g g0 : List R) (h : ∀ j, cf K g j = cf K g0 j) :
    ∀ t k, cf K (zeros K t ++ g) k = cf K (zeros K t ++ g0) k
  | 0, k => h k
  | _ + 1, 0 => rfl
  | t + 1, k + 1 => cf_zeros_congr g g0 h t k

/-- column index after moving the last column (index N) to the front. -/
def colc (N : Nat) : Nat → Nat
  | 0 => N
  | k + 1 => k

theorem det_colc (N : Nat) (A : Nat → Nat → R) :
    det K (N + 1) (fun i k => A i (colc N k)) = K.mul (sg K N) (det K (N + 1) A) := by
  have e1 : det K (N + 1) (fun i k => A i (colc N k)) = det K (N + 1) (Cr N (LibMat.trans A) 1) := by
    rw [← det_trans K (N + 1) (fun i k => A i (colc N k))]
    refine det_ext K (N + 1) _ _ (fun r j _ _ => ?_)
    cases r with
    | zero => rfl
    | succ k => rfl
  rw [e1, det_cr K N (LibMat.trans A) 1 (Nat.succ_le_succ (Nat.zero_le N)), det_trans]
  show K.mul (K.mul K.one (sg K N)) _ = _; lib_ring

/-- **Drop a zero top coefficient of g** (f monic of degree m). -/
theorem res_drop_top (n m : Nat) (f g : List R) (hf : f.length = m + 1) (hm : cf K f m = K.one)
    (hz : ∀ j, n + 1 ≤ j → cf K g j = K.zero) :
    det K ((n + 1) + m) (sylv K (n + 1) f g) = K.mul (sg K m) (det K (n + m) (sylv K n f g)) := by
  have hN : (n + 1) + m = (n + m) + 1 := by lib_nat
  rw [hN]
  have hsq : det K (n + m + 1) (sylv K (n + 1) f g)
      = K.mul (sg K (n + m)) (det K (n + m + 1) (fun i k => sylv K (n + 1) f g i (colc (n + m) k))) := by
    rw [det_colc]
    have hs := sg_sq K (n + m)
    calc det K (n + m + 1) (sylv K (n + 1) f g)
        = K.mul (K.mul (sg K (n + m)) (sg K (n + m))) (det K (n + m + 1) (sylv K (n + 1) f g)) := by rw [hs]; lib_ring
      _ = _ := by lib_ring
  rw [hsq, det_col_expand K (n + m) _]
  rw [sum_one K _ n (n + m + 1) (Nat.lt_succ_of_le (Nat.le_add_right n m)) (fun j hj hne => by
    show K.mul (K.mul (sg K j) (cf K (cond (Nat.blt j (n + 1)) (zeros K j ++ f) (zeros K (j - (n + 1)) ++ g)) (n + m))) _ = K.zero
    cases Nat.lt_or_ge j (n + 1) with
    | inl hj1 =>
      have hjn : j < n := by
        cases Nat.lt_or_ge j n with
        | inl h => exact h
        | inr h => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ hj1) h) hne
      rw [blt_of_lt hj1]
      obtain ⟨d, hd⟩ := Nat.le.dest hjn
      have hc : cf K (zeros K j ++ f) (n + m) = K.zero := by
        rw [show n + m = j + (d + 1 + m) by rw [← hd]; lib_nat, cf_zeros_add,
          cf_ge K f _ (by rw [hf]; exact Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left m d)) (Nat.le_of_eq (by lib_nat)))]
      show K.mul (K.mul _ (cf K (zeros K j ++ f) (n + m))) _ = K.zero
      rw [hc]; lib_ring
    | inr hj1 =>
      obtain ⟨t, ht⟩ := Nat.le.dest hj1
      subst ht
      rw [blt_false_of_le (Nat.le_add_right (n + 1) t), add_sub_left']
      have htm : t < m := by
        have : n + 1 + t < n + 1 + m := Nat.lt_of_lt_of_le hj (Nat.le_of_eq (by lib_nat))
        exact Nat.lt_of_add_lt_add_left this
      obtain ⟨e, he⟩ := Nat.le.dest htm
      have hc : cf K (zeros K t ++ g) (n + m) = K.zero := by
        rw [show n + m = t + (n + 1 + e) by rw [← he]; lib_nat, cf_zeros_add, hz _ (Nat.le_add_right _ _)]
      show K.mul (K.mul _ (cf K (zeros K t ++ g) (n + m))) _ = K.zero
      rw [hc]; lib_ring)]
  have h00 : sylv K (n + 1) f g n (colc (n + m) 0) = K.one := by
    show cf K (cond (Nat.blt n (n + 1)) (zeros K n ++ f) (zeros K (n - (n + 1)) ++ g)) (n + m) = K.one
    rw [blt_of_lt (Nat.lt_succ_self n)]
    show cf K (zeros K n ++ f) (n + m) = K.one
    rw [cf_zeros_add, hm]
  have hmin : det K (n + m) (cminor (fun i k => sylv K (n + 1) f g i (colc (n + m) k)) n)
      = det K (n + m) (sylv K n f g) := by
    refine det_ext K (n + m) _ _ (fun i k _ _ => ?_)
    show cf K (rowP K (n + 1) f g (cond (Nat.blt i n) i (i + 1))) k = cf K (rowP K n f g i) k
    cases Nat.lt_or_ge i n with
    | inl hin =>
      rw [blt_of_lt hin]
      show cf K (cond (Nat.blt i (n + 1)) _ _) k = cf K (cond (Nat.blt i n) _ _) k
      rw [blt_of_lt hin, blt_of_lt (Nat.lt_succ_of_lt hin)]; rfl
    | inr hin =>
      rw [blt_false_of_le hin]
      show cf K (cond (Nat.blt (i + 1) (n + 1)) _ (zeros K (i + 1 - (n + 1)) ++ g)) k
        = cf K (cond (Nat.blt i n) _ (zeros K (i - n) ++ g)) k
      rw [blt_false_of_le (Nat.succ_le_succ hin), blt_false_of_le hin, Nat.succ_sub_succ]; rfl
  rw [h00, hmin, show sg K (n + m) = K.mul (sg K n) (sg K m) from sg_add K n m]
  have hs := sg_sq K n
  calc K.mul (K.mul (sg K n) (sg K m)) (K.mul (K.mul (sg K n) K.one) (det K (n + m) (sylv K n f g)))
      = K.mul (K.mul (sg K n) (sg K n)) (K.mul (sg K m) (det K (n + m) (sylv K n f g))) := by lib_ring
    _ = _ := by rw [hs]; lib_ring

/-- **Res_(d+e)(f, g) = ((−1)^m)^e Res_d(f, g)** for f monic of degree m and deg g ≤ d. -/
theorem res_drop (d m : Nat) (f g : List R) (hf : f.length = m + 1) (hm : cf K f m = K.one)
    (hz : ∀ j, d + 1 ≤ j → cf K g j = K.zero) : ∀ e,
    det K ((d + e) + m) (sylv K (d + e) f g) = K.mul (pw K (sg K m) e) (det K (d + m) (sylv K d f g))
  | 0 => by show det K (d + m) (sylv K d f g) = K.mul K.one _; lib_ring
  | e + 1 => by
    rw [show d + (e + 1) = (d + e) + 1 from rfl,
      res_drop_top K (d + e) m f g hf hm (fun j hj => hz j (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right d e)) hj)),
      res_drop d m f g hf hm hz e]
    show _ = K.mul (K.mul (pw K (sg K m) e) (sg K m)) _; lib_ring

/-- **Res(f, g + h f) = ((−1)^m)^e Res_d(f, g)**: reduction of g modulo a monic f
    (coefficient form; deg h < K', K' + m ≤ d + e + 1, deg g ≤ d). -/
theorem res_mod (d e m K' : Nat) (f g g' : List R) (h : Nat → R) (hf : f.length = m + 1) (hm : cf K f m = K.one)
    (hz : ∀ j, d + 1 ≤ j → cf K g j = K.zero) (hK : K' + m ≤ (d + e) + 1)
    (hg' : ∀ j, cf K g' j = K.add (cf K g j) (sum (toSemi K) (fun k => K.mul (h k) (cf K (zeros K k ++ f) j)) (rng K'))) :
    det K ((d + e) + m) (sylv K (d + e) f g') = K.mul (pw K (sg K m) e) (det K (d + m) (sylv K d f g)) := by
  rw [res_add_mul K (d + e) m K' f g g' h hK hg', res_drop K d m f g hf hm hz e]

/-- demo: Res(x² − 2, x³) computed directly and via x³ = x · (x² − 2) + 2x. -/
theorem demo_direct : det LibInt.intR (3 + 2) (sylv LibInt.intR 3 [-2, 0, 1] [0, 0, 0, 1]) = -8 := by decide

theorem demo_reduced : det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [-2, 0, 1] [0, 2]) = -8 := by decide

end LibResTop

#print axioms LibResTop.cf_ge
#print axioms LibResTop.cf_zeros_congr
#print axioms LibResTop.det_colc
#print axioms LibResTop.res_drop_top
#print axioms LibResTop.res_drop
#print axioms LibResTop.res_mod
#print axioms LibResTop.demo_direct
#print axioms LibResTop.demo_reduced
