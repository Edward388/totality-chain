/-
  lib/acc/AccPrgLink.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: the link from a hybrid gap
  to a next-bit predictor. Write each uniform word u as (bit i of u, tail from i+1); flipping bit i (xor with the unit
  word ei i m) permutes the cube, so the count with bit i equals the count with bit i negated (cnt_shift). With
  p = first i bits of G s, g = bit i of G s and a_b = D (p ++ b :: tail), the exact next-bit identity (AccPrgNextBit)
  summed over all (s, u) gives
    Cr + 2·H i = 2·H (i+1) + 2^r · 2^m,
  so H i + d < H (i+1) makes the predictor correct on more than 2^r·2^m + 2·d of the 2·2^r·2^m (pair, guess) cases.
    bt, dp_cons, tk_succ, app_one      bit i, dp i u = bt i u :: dp (i+1) u, tk (i+1) l = tk i l ++ [bt i l]
    ei, bt_flip, dp_flip               the unit word and its effect on bit i and the tail
    cnt_congr, flip_cnt                pointwise equality on the cube; count with bit i = count with bit i negated
    link_u, link_s, link_all           the identity per word, per seed, in total
    prg_pred                           H i + d < H (i+1) ⇒ 2^r·2^m + 2·d < Cr
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPrgNextBit

namespace LibAccPrgLink
open LibAccSmallBias LibAccUnionL LibAccEwSplit LibAccEwHit LibAccEwShift LibAccEwUnion LibAccEwProb
open LibAccPrgHybStr LibAccPrgNextBit

def bt : Nat → List Bool → Bool
  | _, [] => false
  | 0, b :: _ => b
  | i + 1, _ :: l => bt i l

theorem dp_cons : ∀ (i : Nat) (u : List Bool), i < u.length → dp i u = bt i u :: dp (i + 1) u
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | i + 1, _ :: l, h => dp_cons i l (Nat.lt_of_succ_lt_succ h)

theorem tk_succ : ∀ (i : Nat) (l : List Bool), i < l.length → tk (i + 1) l = tk i l ++ [bt i l]
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | i + 1, b :: l, h => congrArg (b :: ·) (tk_succ i l (Nat.lt_of_succ_lt_succ h))

theorem app_one : ∀ (a : List Bool) (g : Bool) (w : List Bool), (a ++ [g]) ++ w = a ++ g :: w
  | [], _, _ => rfl
  | x :: a, g, w => congrArg (x :: ·) (app_one a g w)

def falses : Nat → List Bool
  | 0 => []
  | m + 1 => false :: falses m

def ei : Nat → Nat → List Bool
  | _, 0 => []
  | 0, m + 1 => true :: falses m
  | i + 1, m + 1 => false :: ei i m

theorem len_falses : ∀ m, (falses m).length = m
  | 0 => rfl
  | m + 1 => congrArg (· + 1) (len_falses m)

theorem len_ei : ∀ i m, (ei i m).length = m
  | 0, 0 => rfl
  | _ + 1, 0 => rfl
  | 0, m + 1 => congrArg (· + 1) (len_falses m)
  | i + 1, m + 1 => congrArg (· + 1) (len_ei i m)

theorem xor_falses : ∀ (u : List Bool), xorW (falses u.length) u = u
  | [] => rfl
  | b :: u => by
    show xor false b :: xorW (falses u.length) u = b :: u
    rw [xor_falses u, xor_false]

theorem bt_flip : ∀ (i : Nat) (u : List Bool), i < u.length → bt i (xorW (ei i u.length) u) = !bt i u
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, b :: u, _ => by show xor true b = !b; cases b <;> rfl
  | i + 1, _ :: u, h => bt_flip i u (Nat.lt_of_succ_lt_succ h)

theorem dp_flip : ∀ (i : Nat) (u : List Bool), i < u.length → dp (i + 1) (xorW (ei i u.length) u) = dp (i + 1) u
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: u, _ => xor_falses u
  | i + 1, _ :: u, h => dp_flip i u (Nat.lt_of_succ_lt_succ h)

theorem cnt_congr (m : Nat) (E F : List Bool → Bool) (h : ∀ x : List Bool, x.length = m → E x = F x) :
    cntT E (cube m) = cntT F (cube m) := by
  rw [cnt_bridge, cnt_bridge]
  exact sum_congr_len m _ _ (fun x hx => congrArg bv (h x hx)) _ (LibAccEwAvg.all_cube m)

/-- **Flipping bit i does not change the count.** -/
theorem flip_cnt (m i : Nat) (hi : i < m) (f : Bool → List Bool → Bool) :
    cntT (fun u => f (!bt i u) (dp (i + 1) u)) (cube m) = cntT (fun u => f (bt i u) (dp (i + 1) u)) (cube m) := by
  rw [← cnt_shift m (ei i m) (fun u => f (bt i u) (dp (i + 1) u)) (len_ei i m)]
  refine cnt_congr m _ _ (fun x hx => ?_)
  show f (!bt i x) (dp (i + 1) x) = f (bt i (xorW (ei i m) x)) (dp (i + 1) (xorW (ei i m) x))
  rw [← hx, bt_flip i x (by rw [hx]; exact hi), dp_flip i x (by rw [hx]; exact hi)]

def fD (G : List Bool → List Bool) (D : List Bool → Bool) (i : Nat) (s : List Bool) (b : Bool) (w : List Bool) : Bool :=
  D (tk i (G s) ++ b :: w)

def crU (G : List Bool → List Bool) (D : List Bool → Bool) (i : Nat) (s u : List Bool) : Nat :=
  corr (bt i (G s), fD G D i s false (dp (i + 1) u), fD G D i s true (dp (i + 1) u))

def Cr (G : List Bool → List Bool) (D : List Bool → Bool) (r m i : Nat) : Nat :=
  sumS (fun s => sumS (fun u => crU G D i s u) (cube m)) (cube r)

theorem sel_f (G : List Bool → List Bool) (D : List Bool → Bool) (i : Nat) (s w : List Bool) :
    sel (bt i (G s)) (fD G D i s false w) (fD G D i s true w) = fD G D i s (bt i (G s)) w := by
  cases bt i (G s) <;> rfl

/-- **The identity per uniform word.** -/
theorem link_u (G : List Bool → List Bool) (D : List Bool → Bool) (i : Nat) (s u : List Bool)
    (hs : i < (G s).length) :
    crU G D i s u + (bv (fD G D i s false (dp (i + 1) u)) + bv (fD G D i s true (dp (i + 1) u))) =
      2 * bv (hyb G D (i + 1) s u) + 1 := by
  have e : hyb G D (i + 1) s u = fD G D i s (bt i (G s)) (dp (i + 1) u) := by
    show D (tk (i + 1) (G s) ++ dp (i + 1) u) = D (tk i (G s) ++ bt i (G s) :: dp (i + 1) u)
    rw [tk_succ i (G s) hs, app_one]
  rw [e, ← sel_f]
  exact nb_id _ _ _

theorem pair_sum (f : Bool → List Bool → Bool) (b : Bool) (w : List Bool) :
    bv (f false w) + bv (f true w) = bv (f b w) + bv (f (!b) w) := by
  cases b
  · rfl
  · exact Nat.add_comm _ _

theorem sum_dbl (m : Nat) (S T : List Bool → Nat) : sumS (fun u => 2 * S u + T u) (cube m) =
    2 * sumS S (cube m) + sumS T (cube m) := by
  rw [sumS_add', H_full.sumS_mul']

/-- **The identity per seed.** -/
theorem link_s (G : List Bool → List Bool) (D : List Bool → Bool) (i m : Nat) (s : List Bool)
    (hs : i < (G s).length) (hm : i < m) :
    sumS (fun u => crU G D i s u) (cube m) + 2 * sumS (fun u => bv (hyb G D i s u)) (cube m) =
      2 * sumS (fun u => bv (hyb G D (i + 1) s u)) (cube m) + 2 ^ m := by
  have hA : sumS (fun u => bv (fD G D i s false (dp (i + 1) u)) + bv (fD G D i s true (dp (i + 1) u))) (cube m) =
      2 * sumS (fun u => bv (hyb G D i s u)) (cube m) := by
    have e1 : sumS (fun u => bv (fD G D i s false (dp (i + 1) u)) + bv (fD G D i s true (dp (i + 1) u))) (cube m) =
        sumS (fun u => bv (fD G D i s (bt i u) (dp (i + 1) u)) + bv (fD G D i s (!bt i u) (dp (i + 1) u))) (cube m) :=
      sum_congr_len m _ _ (fun u _ => pair_sum (fD G D i s) (bt i u) (dp (i + 1) u)) _ (LibAccEwAvg.all_cube m)
    have e2 : sumS (fun u => bv (hyb G D i s u)) (cube m) =
        sumS (fun u => bv (fD G D i s (bt i u) (dp (i + 1) u))) (cube m) := by
      refine sum_congr_len m _ _ (fun u hu => ?_) _ (LibAccEwAvg.all_cube m)
      show bv (D (tk i (G s) ++ dp i u)) = bv (D (tk i (G s) ++ bt i u :: dp (i + 1) u))
      rw [dp_cons i u (by rw [hu]; exact hm)]
    have e3 := flip_cnt m i hm (fD G D i s)
    rw [cnt_bridge, cnt_bridge] at e3
    rw [e1, sumS_add', e2, e3]
    exact (Nat.two_mul _).symm
  rw [← hA, ← sumS_add']
  have e4 := sum_congr_len m _ _ (fun u _ => link_u G D i s u hs) _ (LibAccEwAvg.all_cube m)
  rw [e4, sum_dbl, sum_const_cube, Nat.mul_one]

/-- **The identity in total.** -/
theorem link_all (G : List Bool → List Bool) (D : List Bool → Bool) (r m i : Nat)
    (hG : ∀ s : List Bool, s.length = r → (G s).length = m) (hm : i < m) :
    Cr G D r m i + 2 * H G D r m i = 2 * H G D r m (i + 1) + 2 ^ r * 2 ^ m := by
  show sumS _ (cube r) + 2 * sumS _ (cube r) = 2 * sumS _ (cube r) + 2 ^ r * 2 ^ m
  rw [← H_full.sumS_mul', ← sumS_add', ← sum_const_cube, ← H_full.sumS_mul', ← sumS_add']
  exact sum_congr_len r _ _ (fun s hs => link_s G D i m s (by rw [hG s hs]; exact hm) hm) _ (LibAccEwAvg.all_cube r)

/-- **A hybrid gap gives a next-bit predictor.** -/
theorem prg_pred (G : List Bool → List Bool) (D : List Bool → Bool) (r m i d : Nat)
    (hG : ∀ s : List Bool, s.length = r → (G s).length = m) (hm : i < m)
    (hgap : H G D r m i + d < H G D r m (i + 1)) :
    2 ^ r * 2 ^ m + 2 * d < Cr G D r m i := by
  have e := link_all G D r m i hG hm
  generalize Cr G D r m i = C at e ⊢
  generalize H G D r m i = A at e hgap
  generalize H G D r m (i + 1) = B at e hgap
  generalize 2 ^ r * 2 ^ m = N at e ⊢
  have h1 : 2 * A + (N + 2 * d) < 2 * A + C := by
    refine Nat.lt_of_lt_of_le ?_ (Nat.le_of_eq (show 2 * B + N = 2 * A + C by rw [← e]; lib_nat))
    have h2 : 2 * (A + d) < 2 * B := Nat.mul_lt_mul_of_pos_left hgap (by decide)
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (show 2 * A + (N + 2 * d) = 2 * (A + d) + N by lib_nat)) (Nat.add_lt_add_right h2 N)
  exact Nat.lt_of_add_lt_add_left h1

end LibAccPrgLink

#print axioms LibAccPrgLink.dp_cons
#print axioms LibAccPrgLink.tk_succ
#print axioms LibAccPrgLink.app_one
#print axioms LibAccPrgLink.len_falses
#print axioms LibAccPrgLink.len_ei
#print axioms LibAccPrgLink.xor_falses
#print axioms LibAccPrgLink.bt_flip
#print axioms LibAccPrgLink.dp_flip
#print axioms LibAccPrgLink.cnt_congr
#print axioms LibAccPrgLink.flip_cnt
#print axioms LibAccPrgLink.sel_f
#print axioms LibAccPrgLink.link_u
#print axioms LibAccPrgLink.pair_sum
#print axioms LibAccPrgLink.sum_dbl
#print axioms LibAccPrgLink.link_s
#print axioms LibAccPrgLink.link_all
#print axioms LibAccPrgLink.prg_pred
