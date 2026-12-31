/-
  lib/acc/AccSurvGate.lean — T46 shared library, P vs NP cell 5' (round 929e, W65 route (f), part 5). **Reading the
  kill pattern of a MOD_6 gate from its weights.** nz3 w says w is not 0 mod 3. For Fourier index j in {1, 2} and
  weights below 6: an input other than x, y is killed by exactly one value of beta iff nz3 (half_tab); x and y are
  killed by both values iff not nz3 (forced_tab). Hence N3 = Hc + [nz3 a_x] + [nz3 a_y] (n3_split), and the number of
  beta keeping the gate alive satisfies sv * 2^N3 <= 2^n * 4 (N3 + 1) * ([nz3 a_x][a_y != 0] + [a_x != 0][nz3 a_y])
  (gate_pair); for j = 0 it is 0 (sv_j0). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSurvDP
namespace LibAccSurvGate
set_option autoImplicit false
open LibAccF4
open LibAccM6Lf (oddN)
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum)
open LibAccSurvDP

def nz3 : Nat → Bool
  | 0 => false
  | 1 => true
  | 2 => true
  | k + 3 => nz3 k

def N3 (a : Nat → Nat) (n : Nat) : Nat := gsum (fun i => ind (nz3 (a i))) n

theorem half_tab (j w : Nat) (hj : j = 1 ∨ j = 2) (hw : w < 6) :
    xor (beqF (pw 1) (pw (2 * j * w))) (beqF (pw 2) (pw (2 * j * w))) = nz3 w := by
  cases hj with
  | inl h =>
    subst h
    match w, hw with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | k + 6, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 k))
  | inr h =>
    subst h
    match w, hw with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | k + 6, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 k))

theorem forced_tab (j w : Nat) (hj : j = 1 ∨ j = 2) (hw : w < 6) : beqF (pw 0) (pw (2 * j * w)) = !nz3 w := by
  cases hj with
  | inl h =>
    subst h
    match w, hw with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | k + 6, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 k))
  | inr h =>
    subst h
    match w, hw with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | k + 6, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 k))

theorem kap_x (a : Nat → Nat) (j x y : Nat) (b : Bool) : kap a j x y x b = beqF (pw 0) (pw (2 * j * a x)) := by
  show beqF (pw (cond (Nat.beq x x || Nat.beq x y) 0 (cond b 2 1))) (pw (2 * j * a x)) = _
  rw [LibMod.beq_self]; rfl

theorem kap_y (a : Nat → Nat) (j x y : Nat) (b : Bool) : kap a j x y y b = beqF (pw 0) (pw (2 * j * a y)) := by
  show beqF (pw (cond (Nat.beq y x || Nat.beq y y) 0 (cond b 2 1))) (pw (2 * j * a y)) = _
  rw [LibMod.beq_self, Bool.or_true]; rfl

theorem kap_o (a : Nat → Nat) (j x y i : Nat) (b : Bool) (hix : Nat.beq i x = false) (hiy : Nat.beq i y = false) :
    kap a j x y i b = beqF (pw (cond b 2 1)) (pw (2 * j * a i)) := by
  show beqF (pw (cond (Nat.beq i x || Nat.beq i y) 0 (cond b 2 1))) (pw (2 * j * a i)) = _
  rw [hix, hiy]; rfl

theorem half_pt (a : Nat → Nat) (ha : ∀ i, a i < 6) (j x y : Nat) (hj : j = 1 ∨ j = 2) (hxy : x ≠ y) (i : Nat) :
    ind (nz3 (a i)) = ind (half a j x y i) + ind (Nat.beq i x && nz3 (a x)) + ind (Nat.beq i y && nz3 (a y)) := by
  cases hix : Nat.beq i x <;> cases hiy : Nat.beq i y
  · show ind (nz3 (a i)) = ind (xor (kap a j x y i false) (kap a j x y i true)) + 0 + 0
    rw [kap_o a j x y i false hix hiy, kap_o a j x y i true hix hiy]
    show ind (nz3 (a i)) = ind (xor (beqF (pw 1) (pw (2 * j * a i))) (beqF (pw 2) (pw (2 * j * a i)))) + 0 + 0
    rw [half_tab j (a i) hj (ha i)]
    rfl
  · have e : i = y := Nat.eq_of_beq_eq_true hiy
    subst e
    show ind (nz3 (a i)) = ind (xor (kap a j x i i false) (kap a j x i i true)) + 0 + ind (true && nz3 (a i))
    rw [kap_y, kap_y]
    cases beqF (pw 0) (pw (2 * j * a i)) <;> cases nz3 (a i) <;> rfl
  · have e : i = x := Nat.eq_of_beq_eq_true hix
    subst e
    show ind (nz3 (a i)) = ind (xor (kap a j i y i false) (kap a j i y i true)) + ind (true && nz3 (a i)) + 0
    rw [kap_x, kap_x]
    cases beqF (pw 0) (pw (2 * j * a i)) <;> cases nz3 (a i) <;> rfl
  · exact absurd ((Nat.eq_of_beq_eq_true hix).symm.trans (Nat.eq_of_beq_eq_true hiy)) hxy

theorem gs_add3 (f g k : Nat → Nat) : ∀ n, gsum (fun i => f i + g i + k i) n = gsum f n + gsum g n + gsum k n
  | 0 => rfl
  | n + 1 => by
    show gsum (fun i => f i + g i + k i) n + (f n + g n + k n) = gsum f n + f n + (gsum g n + g n) + (gsum k n + k n)
    rw [gs_add3 f g k n]
    generalize gsum f n = A
    generalize gsum g n = B
    generalize gsum k n = C
    generalize f n = p
    generalize g n = q
    generalize k n = r
    lib_nat

theorem gs_pt0 (x : Nat) (c : Bool) : ∀ n, n ≤ x → gsum (fun i => ind (Nat.beq i x && c)) n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show gsum (fun i => ind (Nat.beq i x && c)) n + ind (Nat.beq n x && c) = 0
    rw [gs_pt0 x c n (Nat.le_of_succ_le h), LibAccSubXor.bne n x (Nat.ne_of_lt h)]
    rfl

theorem gs_pt (x : Nat) (c : Bool) : ∀ n, x < n → gsum (fun i => ind (Nat.beq i x && c)) n = ind c
  | 0, h => absurd h (Nat.not_lt_zero x)
  | n + 1, h => by
    show gsum (fun i => ind (Nat.beq i x && c)) n + ind (Nat.beq n x && c) = ind c
    match Nat.lt_or_ge x n with
    | .inl hl =>
      rw [gs_pt x c n hl, LibAccSubXor.bne n x (fun e => absurd hl (by rw [e]; exact Nat.lt_irrefl x))]
      rfl
    | .inr hg =>
      have e : x = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst e
      rw [gs_pt0 x c x (Nat.le_refl x), LibMod.beq_self]
      exact Nat.zero_add _

theorem n3_split (a : Nat → Nat) (ha : ∀ i, a i < 6) (j x y n : Nat) (hj : j = 1 ∨ j = 2) (hxy : x ≠ y)
    (hx : x < n) (hy : y < n) : N3 a n = Hc a j x y n + ind (nz3 (a x)) + ind (nz3 (a y)) := by
  unfold N3 Hc
  rw [LibAccDep2Sep.gsum_congr _ (fun i => ind (half a j x y i) + ind (Nat.beq i x && nz3 (a x)) + ind (Nat.beq i y && nz3 (a y)))
    n (fun i _ => half_pt a ha j x y hj hxy i), gs_add3, gs_pt x _ n hx, gs_pt y _ n hy]

theorem pw2_add (d : Nat) : ∀ H, 2 ^ d * 2 ^ H = 2 ^ (d + H)
  | 0 => Nat.mul_one _
  | H + 1 => by
    show 2 ^ d * (2 ^ H * 2) = 2 ^ (d + H) * 2
    rw [← pw2_add d H]
    generalize 2 ^ d = p
    generalize 2 ^ H = q
    lib_nat

theorem svH (a : Nat → Nat) (j x y n : Nat) : sv a j x y n * 2 ^ (Hc a j x y n) ≤ 2 ^ n * (2 + Hc a j x y n) := by
  have s := surv_le a j x y n
  have b := EE_bd a j x y n
  have e12 : (EE a j x y n).2.1 + (EE a j x y n).2.2 ≤ 2 + Hc a j x y n :=
    Nat.le_trans (Nat.add_le_add b.1 b.2.1) (Nat.le_of_eq (by generalize Hc a j x y n = q; lib_nat))
  have s2 := Nat.mul_le_mul (Nat.le_trans s (Nat.mul_le_mul (Nat.le_refl _) e12)) (Nat.le_refl (2 ^ Hc a j x y n))
  have eq : 2 ^ (EE a j x y n).1 * (2 + Hc a j x y n) * 2 ^ Hc a j x y n = 2 ^ n * (2 + Hc a j x y n) := by
    have hp : 2 ^ n = 2 ^ (EE a j x y n).1 * 2 ^ Hc a j x y n := by rw [pw2_add, b.2.2]
    rw [hp]
    generalize 2 ^ (EE a j x y n).1 = p
    generalize 2 ^ Hc a j x y n = q
    generalize Hc a j x y n = h
    lib_nat
  rw [eq] at s2; exact s2

theorem nz3_ne (w : Nat) (h : nz3 w = true) : Nat.beq w 0 = false := by
  cases w with
  | zero => exact absurd h (by decide)
  | succ k => rfl

theorem sv_j0 (a : Nat → Nat) (x y n : Nat) (hxy : x < y) (hyn : y < n) : sv a 0 x y n = 0 := by
  have k : ∀ (p : Nat) (b : Bool), beqF (pw 0) (pw (2 * 0 * a p)) = true := fun p b => by
    rw [Nat.zero_mul]; rfl
  exact sv_zero a 0 x y n (dead_two a 0 x y x y n hxy hyn (by rw [kap_x]; exact k x false) (by rw [kap_x]; exact k x true)
    (by rw [kap_y]; exact k y false) (by rw [kap_y]; exact k y true))

theorem fin01 (P H s : Nat) (hs : s * 2 ^ H ≤ P * (2 + H)) :
    s * 2 ^ (H + 0 + 1) ≤ P * (4 * (H + 0 + 1 + 1)) * (0 + 1) := by
  have e1 : s * 2 ^ (H + 0 + 1) = s * 2 ^ H * 2 := by
    show s * (2 ^ H * 2) = s * 2 ^ H * 2
    generalize 2 ^ H = q; lib_nat
  rw [e1]
  refine Nat.le_trans (Nat.mul_le_mul_right 2 hs) ?_
  have e2 : P * (4 * (H + 0 + 1 + 1)) * (0 + 1) = P * (2 + H) * 2 + P * (2 + H) * 2 := by lib_nat
  rw [e2]; exact Nat.le_add_right _ _

theorem fin10 (P H s : Nat) (hs : s * 2 ^ H ≤ P * (2 + H)) :
    s * 2 ^ (H + 1 + 0) ≤ P * (4 * (H + 1 + 0 + 1)) * (1 + 0) := by
  have e1 : s * 2 ^ (H + 1 + 0) = s * 2 ^ H * 2 := by
    show s * (2 ^ H * 2) = s * 2 ^ H * 2
    generalize 2 ^ H = q; lib_nat
  rw [e1]
  refine Nat.le_trans (Nat.mul_le_mul_right 2 hs) ?_
  have e2 : P * (4 * (H + 1 + 0 + 1)) * (1 + 0) = P * (2 + H) * 2 + P * (2 + H) * 2 := by lib_nat
  rw [e2]; exact Nat.le_add_right _ _

theorem fin11 (P H s : Nat) (hs : s * 2 ^ H ≤ P * (2 + H)) :
    s * 2 ^ (H + 1 + 1) ≤ P * (4 * (H + 1 + 1 + 1)) * (1 + 1) := by
  have e1 : s * 2 ^ (H + 1 + 1) = s * 2 ^ H * 4 := by
    show s * (2 ^ H * 2 * 2) = s * 2 ^ H * 4
    generalize 2 ^ H = q; lib_nat
  rw [e1]
  refine Nat.le_trans (Nat.mul_le_mul_right 4 hs) ?_
  have e2 : P * (4 * (H + 1 + 1 + 1)) * (1 + 1) = P * (2 + H) * 4 + (P * (2 + H) * 4 + P * 8) := by lib_nat
  rw [e2]; exact Nat.le_add_right _ _

theorem gate_pair (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (x y n : Nat) (hxy : x < y)
    (hyn : y < n) : sv a j x y n * 2 ^ (N3 a n) ≤ 2 ^ n * (4 * (N3 a n + 1)) *
      (ind (nz3 (a x)) * ind (!Nat.beq (a y) 0) + ind (!Nat.beq (a x) 0) * ind (nz3 (a y))) := by
  have hx : x < n := Nat.lt_trans hxy hyn
  have sp := n3_split a ha j x y n hj (Nat.ne_of_lt hxy) hx hyn
  have hs := svH a j x y n
  have fx : ∀ b, kap a j x y x b = !nz3 (a x) := fun b => by rw [kap_x]; exact forced_tab j (a x) hj (ha x)
  have fy : ∀ b, kap a j x y y b = !nz3 (a y) := fun b => by rw [kap_y]; exact forced_tab j (a y) hj (ha y)
  have z0 : ∀ R, sv a j x y n = 0 → sv a j x y n * 2 ^ (N3 a n) ≤ R := fun R h0 => by
    rw [h0, Nat.zero_mul]; exact Nat.zero_le _
  cases hbx : nz3 (a x) <;> cases hby : nz3 (a y)
  · refine z0 _ (sv_zero a j x y n (dead_two a j x y x y n hxy hyn ?_ ?_ ?_ ?_))
    · rw [fx, hbx]; rfl
    · rw [fx, hbx]; rfl
    · rw [fy, hby]; rfl
    · rw [fy, hby]; rfl
  · cases hz : Nat.beq (a x) 0
    · rw [sp, hbx, hby, nz3_ne (a y) hby]
      exact fin01 (2 ^ n) (Hc a j x y n) (sv a j x y n) hs
    · refine z0 _ (sv_zero a j x y n (dead_even a j x y x n hx ?_ ?_ ?_))
      · rw [fx, hbx]; rfl
      · rw [fx, hbx]; rfl
      · rw [Nat.eq_of_beq_eq_true hz]; rfl
  · cases hz : Nat.beq (a y) 0
    · rw [sp, hbx, hby]
      exact fin10 (2 ^ n) (Hc a j x y n) (sv a j x y n) hs
    · refine z0 _ (sv_zero a j x y n (dead_even a j x y y n hyn ?_ ?_ ?_))
      · rw [fy, hby]; rfl
      · rw [fy, hby]; rfl
      · rw [Nat.eq_of_beq_eq_true hz]; rfl
  · rw [sp, hbx, hby, nz3_ne (a x) hbx, nz3_ne (a y) hby]
    exact fin11 (2 ^ n) (Hc a j x y n) (sv a j x y n) hs

end LibAccSurvGate

#print axioms LibAccSurvGate.nz3
#print axioms LibAccSurvGate.N3
#print axioms LibAccSurvGate.half_tab
#print axioms LibAccSurvGate.forced_tab
#print axioms LibAccSurvGate.kap_x
#print axioms LibAccSurvGate.kap_y
#print axioms LibAccSurvGate.kap_o
#print axioms LibAccSurvGate.half_pt
#print axioms LibAccSurvGate.gs_add3
#print axioms LibAccSurvGate.gs_pt0
#print axioms LibAccSurvGate.gs_pt
#print axioms LibAccSurvGate.n3_split
#print axioms LibAccSurvGate.pw2_add
#print axioms LibAccSurvGate.svH
#print axioms LibAccSurvGate.nz3_ne
#print axioms LibAccSurvGate.sv_j0
#print axioms LibAccSurvGate.fin01
#print axioms LibAccSurvGate.fin10
#print axioms LibAccSurvGate.fin11
#print axioms LibAccSurvGate.gate_pair
