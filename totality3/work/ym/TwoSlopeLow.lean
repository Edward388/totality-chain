/-
  ym/TwoSlopeLow — T45, MK-dec step M8 (b): all rows of the product of a two-slope list, with a fixed gain, for 19/20 ≤ P ≤ P0 < 1.
    dbl_tail    a sequence with y_j ≤ (j+1) h^{2j}: the pairs beyond S add at most 2 h^S / (1−h)^4 to a product coefficient
    head        the first L + 2 terms of the two-slope list T(P0⁴; L; P²) are the heat list of P
    low_ex      the rows n ≤ n1, from ym/HeatUni.row_uni and the two facts above
    mid_ex      **∃ μ > 0, L1, for all 19/20 ≤ P ≤ P0, L ≥ L1, N ≥ L and all n:
                (1 + μ)(n+1) A_{n+1} ≤ (n+2) t_n A_n**   (with ym/TwoSlopeTail.tail_ex for the large rows)
  Hypothesis on the ordered field: Archimedean.  Lean 4 core only, no axioms.
-/
import ym.HeatUni
import ym.TwoSlopeTail
import ym.SecondRing

namespace TwoSlopeLow

open YMChain LinkIntegral SU2Char HeatR HeatPair MKDecFlow MKHalf MKSplit HeatHalfJoin HeatLowPf TwoParent TwoSlopeTail

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem SS_succ (f : Nat → Nat → R) (N : Nat) :
    SS K f (N + 1) = K.add (SS K f N) (K.add (QBinom.sumN K (fun j => f j N) N) (QBinom.sumN K (f N) (N + 1))) := by
  have e : QBinom.sumN K (fun j => QBinom.sumN K (f j) (N + 1)) N
      = K.add (QBinom.sumN K (fun j => QBinom.sumN K (f j) N) N) (QBinom.sumN K (fun j => f j N) N) :=
    QBinom.sumN_add K (fun j => QBinom.sumN K (f j) N) (fun j => f j N) N
  show K.add (QBinom.sumN K (fun j => QBinom.sumN K (f j) (N + 1)) N) (QBinom.sumN K (f N) (N + 1))
    = K.add (QBinom.sumN K (fun j => QBinom.sumN K (f j) N) N) (K.add (QBinom.sumN K (fun j => f j N) N) (QBinom.sumN K (f N) (N + 1)))
  rw [e]
  generalize QBinom.sumN K (fun j => QBinom.sumN K (f j) N) N = a
  generalize QBinom.sumN K (fun j => f j N) N = b
  generalize QBinom.sumN K (f N) (N + 1) = c
  lib_ring

/-! ## cutting a product coefficient -/

section cut
variable (h1 : O.le K.zero K.one) (y : Nat → R) (hy : ∀ j, O.le K.zero (y j))

include h1 hy in
theorem tm_nn' (m j k : Nat) : O.le K.zero (tm K y m j k) :=
  O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (O.mul_nonneg _ _ (hy j) (hy k))

include h1 hy in
theorem tm_le (m j k : Nat) : O.le (tm K y m j k) (K.mul (y j) (y k)) := by
  have a := O.mul_le_mul_right _ _ _ (SecondRing.cg_one K O h1 j k m) (O.mul_nonneg _ _ (hy j) (hy k))
  rw [K.one_mul] at a
  exact a

include h1 hy in
theorem dbl_mono (m S : Nat) : ∀ d, O.le (dbl K y S m) (dbl K y (S + d) m)
  | 0 => O.le_refl _
  | d + 1 => by
    have ih := dbl_mono m S d
    have a := HeatLRPair.sumN_nn_lt K O (fun j => tm K y m j (S + d)) (S + d) (fun j _ => tm_nn' K O h1 y hy m j (S + d))
    have b := HeatLRPair.sumN_nn_lt K O (tm K y m (S + d)) (S + d + 1) (fun j _ => tm_nn' K O h1 y hy m (S + d) j)
    have e : dbl K y (S + (d + 1)) m = K.add (dbl K y (S + d) m) (K.add (QBinom.sumN K (fun j => tm K y m j (S + d)) (S + d))
        (QBinom.sumN K (tm K y m (S + d)) (S + d + 1))) := SS_succ K (tm K y m) (S + d)
    rw [e]
    exact UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ ih) (UVRec.nn_add K O _ _ a b)) (by
      generalize dbl K y (S + d) m = p
      generalize dbl K y S m = q
      lib_ring)

include h1 hy in
theorem dbl_nn (m N : Nat) : O.le K.zero (dbl K y N m) := by
  have a := dbl_mono K O h1 y hy m 0 N
  rw [Nat.zero_add] at a
  exact a

include h1 hy in
theorem dbl_step (m N : Nat) :
    O.le (dbl K y (N + 1) m) (K.add (dbl K y N m) (K.mul (cN K 2) (K.mul (y N) (QBinom.sumN K y (N + 1))))) := by
  have a := TripleE.sumN_mono_lt K O (fun j => tm K y m j N) (fun j => K.mul (y N) (y j)) N (fun j _ =>
    O.le_trans _ _ _ (tm_le K O h1 y hy m j N) (R2aAbs.leq K O _ _ (K.mul_comm _ _)))
  have b := TripleE.sumN_mono_lt K O (tm K y m N) (fun j => K.mul (y N) (y j)) (N + 1) (fun j _ => tm_le K O h1 y hy m N j)
  rw [QBinom.sumN_mul K (y N) y N] at a
  rw [QBinom.sumN_mul K (y N) y (N + 1)] at b
  have c := O.mul_nonneg _ _ (hy N) (hy N)
  have e : dbl K y (N + 1) m = K.add (dbl K y N m) (K.add (QBinom.sumN K (fun j => tm K y m j N) N)
      (QBinom.sumN K (tm K y m N) (N + 1))) := SS_succ K (tm K y m) N
  have z : QBinom.sumN K y (N + 1) = K.add (QBinom.sumN K y N) (y N) := rfl
  rw [e]
  rw [z] at b ⊢
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ a) (UVRec.to_sub K O _ _ b)) c) ?_
  generalize dbl K y N m = p
  generalize QBinom.sumN K (fun j => tm K y m j N) N = q
  generalize QBinom.sumN K (tm K y m N) (N + 1) = r
  generalize QBinom.sumN K y N = s
  generalize y N = t
  unfold cN
  ring_z

variable (h : R) (hh : O.le K.zero h) (hh1 : O.le h K.one)

include h1 hh hh1 in
/-- (n+1)(1−h) h^n ≤ 1 − h^{n+1} -/
theorem geo1 : ∀ n, O.le (K.mul (K.mul (cN K (n + 1)) (K.add K.one (K.neg h))) (pwR K h n)) (K.add K.one (K.neg (pwR K h (n + 1))))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.mul (K.mul (K.add K.one K.zero) (K.add K.one (K.neg h))) K.one = K.add K.one (K.neg (K.mul K.one h))
      lib_ring)
  | n + 1 => by
    have ih := geo1 n
    have a := O.mul_nonneg _ _ hh (UVRec.to_sub K O _ _ ih)
    have p1 : O.le (pwR K h (n + 1)) K.one := Tail.pw_le_one K O h1 h hh hh1 (n + 1)
    have b := O.mul_nonneg _ _ (UVRec.to_sub K O _ _ hh1) (UVRec.to_sub K O _ _ p1)
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ a b) ?_
    rw [show cN K (n + 1 + 1) = K.add K.one (cN K (n + 1)) from rfl, show pwR K h (n + 1 + 1) = K.mul (pwR K h (n + 1)) h from rfl,
      show pwR K h (n + 1) = K.mul (pwR K h n) h from rfl]
    lib_ring

variable (hyb : ∀ j, O.le (y j) (K.mul (cN K (j + 1)) (pwR K h (2 * j))))

include h1 hh hh1 hyb in
/-- (1−h)² y_N ≤ h^N − h^{N+1} -/
theorem y_tele (N : Nat) : O.le (K.mul (K.mul (K.add K.one (K.neg h)) (K.add K.one (K.neg h))) (y N)) (K.add (pwR K h N) (K.neg (pwR K h (N + 1)))) := by
  have d := UVRec.to_sub K O _ _ hh1
  have pn := ThetaDup5.pw_nn K O h hh h1
  have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ d d) (UVRec.to_sub K O _ _ (hyb N))
  have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ d (pn N)) (UVRec.to_sub K O _ _ (geo1 K O h1 h hh hh1 N))
  have c := O.mul_nonneg _ _ (O.mul_nonneg _ _ d (pn N)) (pn (N + 1))
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ a b) c) ?_
  rw [show 2 * N = N + N by lib_nat, GKS.pwR_add K h N N, show pwR K h (N + 1) = K.mul (pwR K h N) h from rfl]
  generalize pwR K h N = p
  generalize y N = z
  generalize cN K (N + 1) = c
  lib_ring

include h1 hh hh1 hyb in
theorem y_sum : ∀ N, O.le (K.mul (K.mul (K.add K.one (K.neg h)) (K.add K.one (K.neg h))) (QBinom.sumN K y N)) (K.add K.one (K.neg (pwR K h N)))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.mul _ K.zero = K.add K.one (K.neg K.one)
      lib_ring)
  | N + 1 => by
    have a := UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ (y_sum N)) (UVRec.to_sub K O _ _ (y_tele K O h1 y h hh hh1 hyb N))
    refine UVRec.of_cert K O _ _ _ a ?_
    rw [show QBinom.sumN K y (N + 1) = K.add (QBinom.sumN K y N) (y N) from rfl]
    generalize QBinom.sumN K y N = s
    generalize y N = z
    generalize pwR K h (N + 1) = p
    lib_ring

def d4 (h : R) : R := K.mul (K.mul (K.add K.one (K.neg h)) (K.add K.one (K.neg h))) (K.mul (K.add K.one (K.neg h)) (K.add K.one (K.neg h)))

include h1 hy hh hh1 hyb in
/-- **the pairs beyond S** -/
theorem dbl_tail (m S : Nat) : ∀ d, O.le (K.mul (d4 K h) (dbl K y (S + d) m))
    (K.add (K.mul (d4 K h) (dbl K y S m)) (K.mul (cN K 2) (K.add (pwR K h S) (K.neg (pwR K h (S + d))))))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.mul (d4 K h) (dbl K y S m) = K.add (K.mul (d4 K h) (dbl K y S m)) (K.mul (cN K 2) (K.add (pwR K h S) (K.neg (pwR K h S))))
      generalize K.mul (d4 K h) (dbl K y S m) = x
      lib_ring)
  | d + 1 => by
    have ih := dbl_tail m S d
    have dn := UVRec.to_sub K O _ _ hh1
    have d2 := O.mul_nonneg _ _ dn dn
    have st := O.mul_nonneg _ _ (O.mul_nonneg _ _ d2 d2) (UVRec.to_sub K O _ _ (dbl_step K O h1 y hy m (S + d)))
    have c2 := B2Box.cN_nn K O h1 2
    have t := UVRec.to_sub K O _ _ (y_tele K O h1 y h hh hh1 hyb (S + d))
    have s := UVRec.to_sub K O _ _ (O.le_trans _ _ _ (y_sum K O h1 y h hh hh1 hyb (S + d + 1))
      (UVRec.of_cert K O _ K.one _ (ThetaDup5.pw_nn K O h hh h1 (S + d + 1)) (by lib_ring)))
    have a := O.mul_nonneg _ _ c2 t
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ c2 (O.mul_nonneg _ _ d2 (hy (S + d)))) s
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ ih) st) (UVRec.nn_add K O _ _ a b)) ?_
    show K.add (K.add (K.mul (d4 K h) (dbl K y S m)) (K.mul (cN K 2) (K.add (pwR K h S) (K.neg (pwR K h (S + d + 1))))))
      (K.neg (K.mul (d4 K h) (dbl K y (S + d + 1) m))) = _
    unfold d4
    generalize dbl K y (S + d + 1) m = x1
    generalize dbl K y (S + d) m = x0
    generalize dbl K y S m = xs
    generalize pwR K h (S + d + 1) = p1
    generalize pwR K h (S + d) = p0
    generalize pwR K h S = ps
    generalize QBinom.sumN K y (S + d + 1) = z
    generalize y (S + d) = v
    generalize cN K 2 = c
    lib_ring

include h1 hh in
/-- 2 h^S is below any positive constant for large S -/
theorem small (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (hd : YMChain.Pos K O (K.add K.one (K.neg h))) (c : R) (hc : YMChain.Pos K O c) :
    ∃ S0, ∀ S, S0 ≤ S → O.le (K.mul (cN K 2) (pwR K h S)) c := by
  have hh1 : O.le h K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have p := B2Box.pos_mul K O _ _ hd hc
  obtain ⟨n, hn⟩ := harch _ (cN K 2) p.1 p.2
  have hn' : O.le (cN K 2) (K.mul (cN K n) (K.mul (K.add K.one (K.neg h)) c)) := by
    cases O.le_total (cN K 2) (K.mul (cN K n) (K.mul (K.add K.one (K.neg h)) c)) with
    | inl a => exact a
    | inr a => exact absurd a hn
  refine ⟨n, fun S hS => ?_⟩
  have hs := O.le_trans _ _ _ hn' (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ hS) p.1)
  have g := VTailEv.geo K O h1 h hh hh1 S
  have w := ThetaDup5.pw_nn K O h hh h1 S
  have a := O.mul_nonneg _ _ hc.1 (UVRec.to_sub K O _ _ g)
  have b := O.mul_nonneg _ _ w (UVRec.to_sub K O _ _ hs)
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ a b) (O.mul_nonneg _ _ hc.1 w)) ?_
  generalize pwR K h S = q
  generalize cN K S = s
  generalize cN K 2 = t
  lib_ring

end cut

/-! ## the two-slope list -/

/-- the u-coefficients of T(P0⁴; L; P²) -/
def uu (P0 P : R) (L : Nat) : Nat → R := MonoRef.us K (rT K (f4 K P0) L (K.mul P P))

theorem co_dbl (P0 P : R) (L N m : Nat) :
    co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) m = dbl K (yy K (uu K P0 P L)) (N + 3) m := by
  have len : (T K (f4 K P0) L (K.mul P P) N).length = N + 1 + 2 := len_T K _ _ _ _
  rw [L1Full.co_prodL K _ (N + 1) len, TwoParent.cgc_dbl K _ (N + 2) m len]
  exact TwoParent.dbl_ext K _ _ (N + 2 + 1) m (fun j hj => co_in K _ L _ N j hj)

theorem us_low (P0 P : R) (L : Nat) : ∀ k, k ≤ L + 1 → uu K P0 P L k = uu K P P L k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := us_low P0 P L k (Nat.le_of_succ_le h)
    have hk := Nat.le_of_succ_le_succ h
    show K.mul (rT K (f4 K P0) L (K.mul P P) k) (uu K P0 P L k) = K.mul (rT K (f4 K P) L (K.mul P P) k) (uu K P P L k)
    rw [rT_low K (f4 K P0) (K.mul P P) L k hk, rT_low K (f4 K P) (K.mul P P) L k hk, ih]

/-- **the head of the two-slope product is the heat product** -/
theorem head (P0 P : R) (N0 m : Nat) : dbl K (yy K (uu K P0 P (N0 + 1))) (N0 + 3) m = hc K P (N0 + 3) m := by
  have e1 : dbl K (yy K (uu K P0 P (N0 + 1))) (N0 + 3) m = dbl K (yy K (uu K P P (N0 + 1))) (N0 + 3) m :=
    TwoParent.dbl_ext K _ _ _ m (fun j hj => by
      show K.mul _ _ = K.mul _ _
      rw [us_low K P0 P (N0 + 1) j (Nat.le_of_lt_succ hj)])
  have len : (T K (f4 K P) (N0 + 1) (K.mul P P) N0).length = N0 + 2 + 1 := len_T K _ _ _ _
  rw [e1]
  unfold hc
  rw [← heat_list K P (N0 + 1) N0, TwoParent.cgc_dbl K _ (N0 + 2) m len]
  exact (TwoParent.dbl_ext K _ _ (N0 + 2 + 1) m (fun j hj => co_in K _ (N0 + 1) _ N0 j hj)).symm

section bd
variable (h1 : O.le K.zero K.one) (P0 P : R) (L : Nat) (hP : O.le K.zero P) (hPP : O.le P P0) (hP1 : O.le P0 K.one)

include h1 hP hPP hP1 in
theorem rT_bd (k : Nat) : O.le K.zero (rT K (f4 K P0) L (K.mul P P) k) ∧ O.le (rT K (f4 K P0) L (K.mul P P) k) (K.mul P0 P0) := by
  have hP0 := O.le_trans _ _ _ hP hPP
  have P1 := O.le_trans _ _ _ hPP hP1
  have a0 := O.mul_nonneg _ _ hP hP
  have b0 := O.mul_nonneg _ _ hP0 hP0
  have a1 := mul_le_one K O h1 _ _ hP P1 P1
  have b1 := mul_le_one K O h1 _ _ hP0 hP1 hP1
  have r00 : O.le K.zero (K.mul (K.mul P P) P) := O.mul_nonneg _ _ a0 hP
  have s0 : ∀ k, O.le K.zero (MonoRef.step (K.mul P P) (K.mul P0 P0) L k) := fun k => by
    cases MonoRef.step_or (K.mul P P) (K.mul P0 P0) L k with
    | inl e => rw [e]; exact a0
    | inr e => rw [e]; exact b0
  have s1 : ∀ k, O.le (MonoRef.step (K.mul P P) (K.mul P0 P0) L k) K.one := fun k => by
    cases MonoRef.step_or (K.mul P P) (K.mul P0 P0) L k with
    | inl e => rw [e]; exact a1
    | inr e => rw [e]; exact b1
  have an := anti K O _ _ r00 s0 s1 0 k
  rw [Nat.zero_add] at an
  have t0 : O.le K.zero (rT K (K.mul P0 P0) L P k) := MonoRef.rs_nn K O _ _ r00 s0 k
  have c : O.le (rT K (K.mul P0 P0) L P k) P0 := by
    refine O.le_trans _ _ _ an ?_
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (O.mul_nonneg _ _ hP (UVRec.to_sub K O _ _ a1)) (UVRec.to_sub K O _ _ hPP)) ?_
    show K.add P0 (K.neg (K.mul (K.mul P P) P)) = _
    lib_ring
  rw [rT_sq]
  exact ⟨O.mul_nonneg _ _ t0 t0, mul_mono K O _ _ _ _ t0 hP0 c c⟩

include h1 hP hPP hP1 in
theorem uu_nn (k : Nat) : O.le K.zero (uu K P0 P L k) :=
  MonoRef.us_nn K O h1 _ (fun k => (rT_bd K O h1 P0 P L hP hPP hP1 k).1) k

include h1 hP hPP hP1 in
theorem uu_bd : ∀ k, O.le (uu K P0 P L k) (pwR K P0 (2 * k))
  | 0 => O.le_refl _
  | k + 1 => by
    have ih := uu_bd k
    have b := rT_bd K O h1 P0 P L hP hPP hP1 k
    have hP0 := O.le_trans _ _ _ hP hPP
    have m := mul_mono K O _ _ _ _ b.1 (ThetaDup5.pw_nn K O P0 hP0 h1 (2 * k)) b.2 ih
    refine O.le_trans _ _ _ m (R2aAbs.leq K O _ _ ?_)
    rw [show 2 * (k + 1) = 2 * k + 2 by lib_nat]
    show _ = K.mul (K.mul (pwR K P0 (2 * k)) P0) P0
    lib_ring

end bd

/-- **one row from the heat row and the small tail** -/
theorem row_cert (h1 : O.le K.zero K.one) (μ e q A1 A0 H1 H0 : R) (n : Nat) (hμ : O.le K.zero μ) (hq : O.le K.zero q)
    (h2 : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 2) μ)))) (hA : O.le A1 (K.add H1 (K.mul μ e)))
    (hr : O.le (K.mul (cN K (n + 1)) H1) (K.mul (cN K (n + 2)) (K.mul (K.mul q (K.add K.one (K.neg (K.mul (cN K 2) μ)))) H0)))
    (hH : O.le H0 A0) (he : O.le e (K.mul q H0)) (hA0 : O.le K.zero A0) :
    O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) A1) (K.mul (K.mul (cN K (n + 2)) q) A0) := by
  have c := fun k => B2Box.cN_nn K O h1 k
  have m1 := UVRec.nn_add K O _ _ h1 hμ
  have a1 := O.mul_nonneg _ _ (c (n + 1)) (UVRec.to_sub K O _ _ hA)
  have a2 := UVRec.to_sub K O _ _ hr
  have a3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c (n + 2)) hq) h2) (UVRec.to_sub K O _ _ hH)
  have a4 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c (n + 1)) hμ) (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ he) (O.mul_nonneg _ _ hq (UVRec.to_sub K O _ _ hH)))
  have a5 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hμ hq) hA0
  have a6 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hμ hμ) (O.mul_nonneg _ _ (c (n + 2)) hq)) hA0
  have s := UVRec.nn_add K O _ _ (O.mul_nonneg _ _ m1 (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ a1 a2) a3) (UVRec.nn_add K O _ _ a4 a5))) a6
  refine UVRec.of_cert K O _ _ _ s ?_
  rw [show cN K (n + 2) = K.add K.one (cN K (n + 1)) from rfl]
  generalize cN K (n + 1) = p
  unfold cN
  ring_z

section main
variable (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
  (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (P0 : R) (hP0 : O.le K.zero P0)
  (hd : YMChain.Pos K O (K.add K.one (K.neg P0)))

include F h1 h10 harch hP0 hd in
/-- **the rows n ≤ n1** -/
theorem low_ex (n1 : Nat) : ∃ μ L2, YMChain.Pos K O μ ∧ ∀ P L n N, O.le (cN K 19) (K.mul (cN K 20) P) → O.le P P0 → L2 ≤ L → L ≤ N → n ≤ n1 →
      O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1)))
        (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul P0 P0) L P n)) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) n)) := by
  have c := fun k => B2Box.cN_nn K O h1 k
  have hP1 : O.le P0 K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  obtain ⟨ε, J, hε, ε2, HU⟩ := HeatUni.row_uni K O h1 h10 F harch P0 hP0 hd
  obtain ⟨μ, hμ, eμ⟩ := pdiv K O h10 F ε (cN K 2) hε (B2Box.pos_succ K O h1 h10 1)
  obtain ⟨q0, hq0, eq0⟩ := pdiv K O h10 F (cN K 19) (cN K 20) (B2Box.pos_succ K O h1 h10 18) (B2Box.pos_succ K O h1 h10 19)
  obtain ⟨e, he, E⟩ := HeatUni.low_all K O h1 h10 q0 hq0 n1
  have pq := VLrSeq.pos_pwR K O h1 h10 q0 hq0 (2 * n1 + 3)
  have p16 := B2Box.pos_succ K O h1 h10 15
  obtain ⟨e1, he1, ee1⟩ := pdiv K O h10 F _ (cN K 16) (B2Box.pos_mul K O _ _ pq he) p16
  have hd4 : YMChain.Pos K O (d4 K P0) := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hd hd) (B2Box.pos_mul K O _ _ hd hd)
  obtain ⟨S0, HS⟩ := small K O h1 P0 hP0 harch hd _ (B2Box.pos_mul K O _ _ hd4 (B2Box.pos_mul K O _ _ hμ he1))
  refine ⟨μ, J + S0 + n1 + 1, hμ, fun P L n N h19 hPP hL hN hn => ?_⟩
  obtain ⟨t, ht⟩ := VQChunk.le_ex hL
  have hL' : L = J + S0 + n1 + t + 1 := by rw [ht]; lib_nat
  generalize hN0 : J + S0 + n1 + t = N0 at hL'
  subst hL'
  obtain ⟨d, hdN⟩ := VQChunk.le_ex hN
  have eN : N + 3 = N0 + 3 + (d + 1) := by rw [hdN]; lib_nat
  have JS : J ≤ N0 + 3 := by
    rw [← hN0, show J + S0 + n1 + t + 3 = J + (S0 + n1 + t + 3) by lib_nat]; exact Nat.le_add_right _ _
  have SS0 : S0 ≤ N0 + 3 := by
    rw [← hN0, show J + S0 + n1 + t + 3 = S0 + (J + n1 + t + 3) by lib_nat]; exact Nat.le_add_right _ _
  have n1S : n1 ≤ N0 := by
    rw [← hN0, show J + S0 + n1 + t = n1 + (J + S0 + t) by lib_nat]; exact Nat.le_add_right _ _
  have hqP : O.le q0 P := by
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K 20) _ (B2Box.pos_succ K O h1 h10 19)
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ h19) (R2aAbs.leq K O _ _ ?_)
    rw [← eq0]
    lib_ring
  have hP := O.le_trans _ _ _ hq0.1 hqP
  have P1 := O.le_trans _ _ _ hPP hP1
  have yn : ∀ j, O.le K.zero (yy K (uu K P0 P (N0 + 1)) j) := fun j => O.mul_nonneg _ _ (c _) (uu_nn K O h1 P0 P (N0 + 1) hP hPP hP1 j)
  have yb : ∀ j, O.le (yy K (uu K P0 P (N0 + 1)) j) (K.mul (cN K (j + 1)) (pwR K P0 (2 * j))) := fun j =>
    N0CellC.mul_le_l K O _ _ _ (c _) (uu_bd K O h1 P0 P (N0 + 1) hP hPP hP1 j)
  have hr := HU P h19 hPP (N0 + 3) JS n
  have tl := dbl_tail K O h1 _ yn P0 hP0 hP1 yb (n + 1) (N0 + 3) (d + 1)
  have mn := dbl_mono K O h1 _ yn n (N0 + 3) (d + 1)
  have A0n := dbl_nn K O h1 _ yn n (N0 + 3 + (d + 1))
  have Hn := dbl_nn K O h1 _ yn n (N0 + 3)
  rw [head] at tl mn Hn
  rw [co_dbl, co_dbl, eN, rT_low K (K.mul P0 P0) P (N0 + 1) n (Nat.le_trans hn (Nat.le_trans n1S (Nat.le_succ _)))]
  unfold HeatUni.RowE at hr
  rw [← eμ] at hr ε2
  have pw := ThetaDup5.pw_nn K O P hP h1 (2 * n + 3)
  refine row_cert K O h1 μ e1 _ _ _ _ _ n hμ.1 pw ?_ ?_ hr mn ?_ A0n
  · refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ ε2) (O.mul_nonneg _ _ (c 2) hμ.1)) (R2aAbs.leq K O _ _ ?_)
    unfold cN
    ring_z
  · apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (d4 K P0) _ hd4
    have hs := HS (N0 + 3) SS0
    have w := O.mul_nonneg _ _ (c 2) (ThetaDup5.pw_nn K O P0 hP0 h1 (N0 + 3 + (d + 1)))
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ tl) (UVRec.to_sub K O _ _ hs)) w) (R2aAbs.leq K O _ _ ?_)
    generalize pwR K P0 (N0 + 3 + (d + 1)) = p1
    generalize pwR K P0 (N0 + 3) = p0
    generalize dbl K (yy K (uu K P0 P (N0 + 1))) (N0 + 3 + (d + 1)) (n + 1) = x
    generalize hc K P (N0 + 3) (n + 1) = z
    generalize d4 K P0 = δ
    generalize cN K 2 = t2
    lib_ring
  · -- 16 e1 = q0^(2 n1 + 3) e ≤ P^(2n+3) cc ≤ 16 P^(2n+3) hc
    have cl := E n hn P hqP (N0 + 3) (Nat.succ_le_succ (Nat.le_trans hn (Nat.le_trans n1S (Nat.le_add_right N0 2))))
    rw [cc_hc] at cl
    have qp : O.le (pwR K q0 (2 * n1 + 3)) (pwR K P (2 * n + 3)) :=
      O.le_trans _ _ _ (VTh3Lo.mono K O h1 q0 P hq0.1 hqP _) (ConeBound.pw_anti K O h1 P hP P1 _ _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 3))
    have kp1 : O.le (kp K P) (cN K 16) := by
      have pp := mul_le_one K O h1 _ _ hP P1 P1
      have p2 := Tail.pw_le_one K O h1 (K.mul P P) (O.mul_nonneg _ _ hP hP) pp 2
      have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 4) (c 4)) (UVRec.to_sub K O _ _ p2)
      refine UVRec.of_cert K O _ _ _ a ?_
      rw [show cN K 16 = K.mul (cN K 4) (cN K 4) from SU2CharExp.cN_mul K 4 4]
      unfold kp
      generalize cN K 4 = f
      lib_ring
    have m1 := mul_mono K O _ _ _ _ pq.1 (O.mul_nonneg _ _ (kp_pos K O h1 h10 P ⟨hP, fun z => hq0.2 (O.le_antisymm _ _ (by rw [← z]; exact hqP) hq0.1)⟩).1 Hn) qp cl
    have m2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pw Hn) (UVRec.to_sub K O _ _ kp1)
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K 16) _ p16
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ m1) m2) (R2aAbs.leq K O _ _ ?_)
    rw [← ee1]
    generalize pwR K P (2 * n + 3) = u
    generalize hc K P (N0 + 3) n = z
    generalize kp K P = κ
    generalize cN K 16 = f
    lib_ring

include F h1 h10 harch hP0 hd in
/-- **every row, for 19/20 ≤ P ≤ P0** -/
theorem mid_ex : ∃ μ L1, YMChain.Pos K O μ ∧ ∀ P L n N, O.le (cN K 19) (K.mul (cN K 20) P) → O.le P P0 → L1 ≤ L → L ≤ N →
      O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1)))
        (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul P0 P0) L P n)) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) n)) := by
  have hP1 : O.le P0 K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  obtain ⟨μ1, L1, n1, hμ1, H1⟩ := tail_ex K O F h1 h10 harch P0 hP0 hd
  obtain ⟨μ2, L2, hμ2, H2⟩ := low_ex K O F h1 h10 harch P0 hP0 hd n1
  obtain ⟨μ, hμ, a, b⟩ := pmin K O _ _ hμ1 hμ2
  refine ⟨μ, L1 + L2, hμ, fun P L n N h19 hPP hL hN => ?_⟩
  have p19 := B2Box.pos_succ K O h1 h10 18
  have p20 := B2Box.pos_succ K O h1 h10 19
  have hP : O.le K.zero P := B2Box.nn_cancel K O _ _ p20 (O.le_trans _ _ _ p19.1 h19)
  have hPn : P ≠ K.zero := fun z => p19.2 (O.le_antisymm _ _ (by
    rw [z] at h19
    exact O.le_trans _ _ _ h19 (R2aAbs.leq K O _ _ (by generalize cN K 20 = t; lib_ring))) p19.1)
  have yn : ∀ j, O.le K.zero (yy K (uu K P0 P L) j) := fun j => O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (uu_nn K O h1 P0 P L hP hPP hP1 j)
  have An : O.le K.zero (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1)) := by
    rw [co_dbl]
    exact dbl_nn K O h1 _ yn _ _
  have wk : ∀ ν, O.le μ ν → O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1)))
      (K.mul (K.mul (K.add K.one ν) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1))) := fun ν h =>
    UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (UVRec.to_sub K O _ _ h) (B2Box.cN_nn K O h1 (n + 1))) An) (by lib_ring)
  cases Nat.lt_or_ge n n1 with
  | inl h => exact O.le_trans _ _ _ (wk μ2 b) (H2 P L n N h19 hPP (Nat.le_trans (Nat.le_add_left _ _) hL) hN (Nat.le_of_lt h))
  | inr h => exact O.le_trans _ _ _ (wk μ1 a) (H1 P L n N ⟨hP, hPn⟩ hPP (Nat.le_trans (Nat.le_add_right _ _) hL) h)

end main

end TwoSlopeLow

#print axioms TwoSlopeLow.SS_succ
#print axioms TwoSlopeLow.tm_le
#print axioms TwoSlopeLow.dbl_mono
#print axioms TwoSlopeLow.dbl_nn
#print axioms TwoSlopeLow.dbl_step
#print axioms TwoSlopeLow.geo1
#print axioms TwoSlopeLow.y_tele
#print axioms TwoSlopeLow.y_sum
#print axioms TwoSlopeLow.dbl_tail
#print axioms TwoSlopeLow.small
#print axioms TwoSlopeLow.co_dbl
#print axioms TwoSlopeLow.us_low
#print axioms TwoSlopeLow.head
#print axioms TwoSlopeLow.rT_bd
#print axioms TwoSlopeLow.uu_nn
#print axioms TwoSlopeLow.uu_bd
#print axioms TwoSlopeLow.row_cert
#print axioms TwoSlopeLow.low_ex
#print axioms TwoSlopeLow.mid_ex
