/-
  ym/CBM2 — T45, G69b3: CB-M at N = 2 for every v-good list, by Cauchy–Binet (prototype of the general case).
    c_2^2 - c_1 c_3 - M_2^2 = 4 sum_{i<j} D(i,j) T(i+2,j+2)
                            = 4 ( <x,H><y,H^-> - <x,H^-><y,H> ),   H_i = x_{i+2}, H^-_i = x_{i+1}, y = chi_1 x,
  with c_0 = r_0, c_1 = 2 r_1, c_2 + s_0 = c_0 + 2 r_2, c_3 + s_1 = c_1 + 2 r_3 (RhoC, Corr), M_2 = r_0 - x_0^2;
  D >= 0 (VGoodTail.pair_all), T >= 0 (VGoodTail.tail_nn), CauchyBinet2.cb_nonneg.
  Lean 4 core only, no axioms.
-/
import ym.Corr
import ym.CauchyBinet2
import ym.ReduceCBM

namespace CBM2

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom

variable {R : Type} (K : DetChain.CRing R)

theorem sum_zero : ∀ N, sumN K (fun _ => K.zero) N = K.zero
  | 0 => rfl
  | N + 1 => by
    show K.add (sumN K (fun _ => K.zero) N) K.zero = K.zero
    rw [sum_zero N]; lib_ring

/-- the list correlation as a finite sum -/
theorem rr_sum (m : Nat) : ∀ (X : List R) (N : Nat), X.length ≤ N →
    Corr.rr K m X = sumN K (fun i => K.mul (co K X i) (co K X (i + m))) N
  | [], N, _ => by
    rw [sumN_ext K _ (fun _ => K.zero) (fun i => by show K.mul K.zero (co K [] (i + m)) = K.zero; lib_ring) N, sum_zero]
    rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x0 :: Y, N + 1, h => by
    have ih := rr_sum m Y N (Nat.le_of_succ_le_succ h)
    rw [sumN_shift K]
    have e : sumN K (fun k => K.mul (co K (x0 :: Y) (k + 1)) (co K (x0 :: Y) (k + 1 + m))) N
        = sumN K (fun i => K.mul (co K Y i) (co K Y (i + m))) N := by
      apply sumN_ext K
      intro k
      rw [show k + 1 + m = k + m + 1 by lib_nat]
      rfl
    have e0 : co K (x0 :: Y) (0 + m) = co K (x0 :: Y) m := by rw [Nat.zero_add]
    show K.add (Corr.rr K m Y) (K.mul x0 (co K (x0 :: Y) m))
      = K.add (K.mul x0 (co K (x0 :: Y) (0 + m))) (sumN K (fun k => K.mul (co K (x0 :: Y) (k + 1)) (co K (x0 :: Y) (k + 1 + m))) N)
    rw [e, e0, ← ih]
    lib_ring

theorem bil_ext (X : List R) (v w : Nat → Nat → Nat) (h : ∀ j k, v j k = w j k) :
    RhoC.bil K X v = RhoC.bil K X w := by
  unfold RhoC.bil
  apply dot_ext K; intro j
  apply dot_ext K; intro k
  rw [h j k]

theorem eq_of_add (a b c : R) (h : K.add a b = c) : a = K.add c (K.neg b) := by
  rw [← h]; lib_ring

/-- s_0(x0 :: Y) = x0^2 -/
theorem conv0 (x0 : R) (Y : List R) :
    RhoC.bil K (x0 :: Y) (fun j k => dl 0 (j + k)) = K.mul x0 x0 := by
  have ex := TailSq.expand K x0 Y (fun j s => cN K (dl 0 (j + s)))
  have z1 : dot K 0 Y (fun s => cN K (dl 0 (0 + (s + 1)))) = K.zero := dot_fzero K 0 Y
  have z2 : dot K 0 Y (fun j => K.add (K.mul x0 (cN K (dl 0 (j + 1 + 0))))
      (dot K 0 Y (fun s => cN K (dl 0 (j + 1 + (s + 1)))))) = K.zero := by
    have : dot K 0 Y (fun j => K.add (K.mul x0 (cN K (dl 0 (j + 1 + 0))))
        (dot K 0 Y (fun s => cN K (dl 0 (j + 1 + (s + 1)))))) = dot K 0 Y (fun _ => K.zero) := by
      apply dot_ext K; intro j
      show K.add (K.mul x0 K.zero) (dot K 0 Y (fun _ => K.zero)) = K.zero
      rw [dot_fzero K 0 Y]; lib_ring
    rw [this, dot_fzero K 0 Y]
  show dot K 0 (x0 :: Y) (fun j => dot K 0 (x0 :: Y) (fun s => cN K (dl 0 (j + s)))) = _
  rw [ex, z1, z2]
  show K.add (K.mul x0 (K.add (K.mul x0 (K.add K.one K.zero)) K.zero)) K.zero = K.mul x0 x0
  lib_ring

/-- s_1(x0 :: Y) = 2 x0 x1 -/
theorem conv1 (x0 : R) (Y : List R) :
    RhoC.bil K (x0 :: Y) (fun j k => dl 1 (j + k)) = K.add (K.mul x0 (co K Y 0)) (K.mul x0 (co K Y 0)) := by
  have ex := TailSq.expand K x0 Y (fun j s => cN K (dl 1 (j + s)))
  have z1 : dot K 0 Y (fun s => cN K (dl 1 (0 + (s + 1)))) = co K Y 0 := by
    rw [← HeatPair.dot_dl K Y 0]
    apply dot_ext K; intro s
    rw [Nat.zero_add]; rfl
  have z2 : dot K 0 Y (fun j => K.add (K.mul x0 (cN K (dl 1 (j + 1 + 0))))
      (dot K 0 Y (fun s => cN K (dl 1 (j + 1 + (s + 1)))))) = K.mul x0 (co K Y 0) := by
    have : dot K 0 Y (fun j => K.add (K.mul x0 (cN K (dl 1 (j + 1 + 0))))
        (dot K 0 Y (fun s => cN K (dl 1 (j + 1 + (s + 1)))))) = dot K 0 Y (fun j => K.mul x0 (cN K (dl 0 j))) := by
      apply dot_ext K; intro j
      have zz : dot K 0 Y (fun s => cN K (dl 1 (j + 1 + (s + 1)))) = K.zero := by
        rw [← dot_fzero K 0 Y]
        apply dot_ext K; intro s
        rw [show j + 1 + (s + 1) = j + s + 1 + 1 by lib_nat]; rfl
      rw [zz]
      show K.add (K.mul x0 (cN K (dl 0 j))) K.zero = K.mul x0 (cN K (dl 0 j))
      lib_ring
    rw [this, dot_fsmul K (fun j => cN K (dl 0 j)) x0 0 Y, HeatPair.dot_dl K Y 0]
  show dot K 0 (x0 :: Y) (fun j => dot K 0 (x0 :: Y) (fun s => cN K (dl 1 (j + s)))) = _
  rw [ex, z1, z2]
  show K.add (K.mul x0 (K.add (K.mul x0 K.zero) (co K Y 0))) (K.mul x0 (co K Y 0)) = _
  lib_ring

/-- M_2 + x0^2 = r_0 -/
theorem mt_r0 : ∀ (X : List R), K.add (ReduceCBM.Mt K 1 0 X) (K.mul (co K X 0) (co K X 0)) = Corr.rr K 0 X
  | [] => by show K.add K.zero (K.mul K.zero K.zero) = K.zero; lib_ring
  | x0 :: Y => by
    have ih := mt_r0 Y
    show K.add (K.add (ReduceCBM.Mt K 1 0 Y) (K.mul (co K Y 0) (co K Y 0))) (K.mul x0 x0)
      = K.add (Corr.rr K 0 Y) (K.mul x0 x0)
    rw [ih]

theorem lt_dest : ∀ (i j : Nat), i < j → ∃ k, j = i + k + 1
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, j + 1, _ => ⟨j, by lib_nat⟩
  | i + 1, j + 1, h => by
    obtain ⟨k, hk⟩ := lt_dest i j (Nat.lt_of_succ_lt_succ h)
    exact ⟨k, by rw [hk]; lib_nat⟩

variable (O : ORing K)

theorem atom_nn (X : List R) (hg : L1Full.Good K O X) (i k : Nat) :
    O.le K.zero (K.mul (Lagrange.minor K (co K X) (VGoodPair.yv K X) i (i + k + 1))
      (Lagrange.minor K (fun i => co K X (i + 2)) (fun i => co K X (i + 1)) i (i + k + 1))) := by
  have d := VGoodTail.pair_all K O X hg i k
  have t := VGoodTail.tail_nn K O X hg (i + 2) k
  have e1 : Lagrange.minor K (co K X) (VGoodPair.yv K X) i (i + k + 1) = VGoodPair.dp K X i (i + k + 1) := rfl
  have e2 : Lagrange.minor K (fun i => co K X (i + 2)) (fun i => co K X (i + 1)) i (i + k + 1)
      = VGoodTail.tt K X (i + 2) (i + 2 + k + 1) := by
    show K.add (K.mul (co K X (i + 2)) (co K X (i + k + 1 + 1))) (K.neg (K.mul (co K X (i + k + 1 + 2)) (co K X (i + 1))))
      = K.add (K.mul (co K X (i + 2)) (co K X (i + 2 + k))) (K.neg (K.mul (co K X (i + 1)) (co K X (i + 2 + k + 1))))
    rw [show i + k + 1 + 1 = i + 2 + k by lib_nat, show i + k + 1 + 2 = i + 2 + k + 1 by lib_nat]
    lib_ring
  rw [e1, e2]
  exact O.mul_nonneg _ _ d t

/-- **CB-M at N = 2**: M_2^2 <= c_2^2 - c_1 c_3 for v-good lists -/
theorem cbm2 (X : List R) (hg : L1Full.Good K O X) :
    O.le (K.mul (ReduceCBM.Mt K 1 0 X) (ReduceCBM.Mt K 1 0 X))
      (LibRing.sub K (K.mul (cgc K X X 2) (cgc K X X 2)) (K.mul (cgc K X X 1) (cgc K X X 3))) := by
  cases X with
  | nil =>
    show O.le (K.mul K.zero K.zero) (LibRing.sub K (K.mul K.zero K.zero) (K.mul K.zero K.zero))
    exact TripleE.le_of_eq' K O _ _ (by unfold LibRing.sub; lib_ring)
  | cons x0 Y =>
    have hcb := CauchyBinet2.cb_nonneg K O (co K (x0 :: Y)) (VGoodPair.yv K (x0 :: Y))
      (fun i => co K (x0 :: Y) (i + 2)) (fun i => co K (x0 :: Y) (i + 1)) (Y.length + 3 + 1) (fun i j hij => by
        obtain ⟨k, hk⟩ := lt_dest i j hij
        subst hk
        exact atom_nn K O (x0 :: Y) hg i k)
    have hl : (x0 :: Y).length ≤ Y.length + 3 := Nat.succ_le_succ (Nat.le_add_right _ 2)
    have hl4 : (x0 :: Y).length ≤ Y.length + 3 + 1 := Nat.le_succ_of_le hl
    have hY : Y.length ≤ Y.length + 3 + 1 := Nat.le_add_right _ 4
    -- the four inner products
    have hip1 : CauchyBinet2.ip K (co K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 2)) (Y.length + 3 + 1)
        = Corr.rr K 2 (x0 :: Y) := (rr_sum K 2 (x0 :: Y) _ hl4).symm
    have hip2 : CauchyBinet2.ip K (co K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 1)) (Y.length + 3 + 1)
        = Corr.rr K 1 (x0 :: Y) := (rr_sum K 1 (x0 :: Y) _ hl4).symm
    have hip3 : CauchyBinet2.ip K (VGoodPair.yv K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 1)) (Y.length + 3 + 1)
        = K.add (Corr.rr K 2 (x0 :: Y)) (Corr.rr K 0 Y) := by
      unfold CauchyBinet2.ip
      rw [sumN_ext K _ (fun i => K.add (K.mul (VGoodTail.cm K (x0 :: Y) i) (co K (x0 :: Y) (i + 1)))
          (K.mul (co K (x0 :: Y) (i + 1)) (co K (x0 :: Y) (i + 1))))
          (fun i => by
            show K.mul (VGoodPair.yv K (x0 :: Y) i) (co K (x0 :: Y) (i + 1)) = _
            rw [VGoodTail.yv_eq]; lib_ring), sumN_add K, sumN_shift K]
      have a : sumN K (fun k => K.mul (VGoodTail.cm K (x0 :: Y) (k + 1)) (co K (x0 :: Y) (k + 1 + 1))) (Y.length + 3)
          = Corr.rr K 2 (x0 :: Y) := (rr_sum K 2 (x0 :: Y) _ hl).symm
      have b : sumN K (fun i => K.mul (co K (x0 :: Y) (i + 1)) (co K (x0 :: Y) (i + 1))) (Y.length + 3 + 1)
          = Corr.rr K 0 Y := (rr_sum K 0 Y _ hY).symm
      rw [a, b]
      show K.add (K.add (K.mul K.zero (co K (x0 :: Y) (0 + 1))) (Corr.rr K 2 (x0 :: Y))) (Corr.rr K 0 Y) = _
      lib_ring
    have hip4 : CauchyBinet2.ip K (VGoodPair.yv K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 2)) (Y.length + 3 + 1)
        = K.add (Corr.rr K 3 (x0 :: Y)) (Corr.rr K 1 Y) := by
      unfold CauchyBinet2.ip
      rw [sumN_ext K _ (fun i => K.add (K.mul (VGoodTail.cm K (x0 :: Y) i) (co K (x0 :: Y) (i + 2)))
          (K.mul (co K (x0 :: Y) (i + 1)) (co K (x0 :: Y) (i + 2))))
          (fun i => by
            show K.mul (VGoodPair.yv K (x0 :: Y) i) (co K (x0 :: Y) (i + 2)) = _
            rw [VGoodTail.yv_eq]; lib_ring), sumN_add K, sumN_shift K]
      have a : sumN K (fun k => K.mul (VGoodTail.cm K (x0 :: Y) (k + 1)) (co K (x0 :: Y) (k + 1 + 2))) (Y.length + 3)
          = Corr.rr K 3 (x0 :: Y) := (rr_sum K 3 (x0 :: Y) _ hl).symm
      have b : sumN K (fun i => K.mul (co K (x0 :: Y) (i + 1)) (co K (x0 :: Y) (i + 2))) (Y.length + 3 + 1)
          = Corr.rr K 1 Y := (rr_sum K 1 Y _ hY).symm
      rw [a, b]
      show K.add (K.add (K.mul K.zero (co K (x0 :: Y) (0 + 2))) (Corr.rr K 3 (x0 :: Y))) (Corr.rr K 1 Y) = _
      lib_ring
    -- the CG sums through correlations
    have hc0 : cgc K (x0 :: Y) (x0 :: Y) 0 = Corr.rr K 0 (x0 :: Y) :=
      (bil_ext K (x0 :: Y) _ _ (fun j k => Corr.cg0 j k)).trans (Corr.dist0_bil K (x0 :: Y))
    have hc1 : cgc K (x0 :: Y) (x0 :: Y) 1 = K.add (Corr.rr K 1 (x0 :: Y)) (Corr.rr K 1 (x0 :: Y)) :=
      (bil_ext K (x0 :: Y) _ _ (fun j k => Corr.cg1 j k)).trans (Corr.dist_bil K 0 (x0 :: Y))
    have hd2 : RhoC.bil K (x0 :: Y) (fun j k => dl (0 + 2) (dist j k))
        = K.add (Corr.rr K 2 (x0 :: Y)) (Corr.rr K 2 (x0 :: Y)) := Corr.dist_bil K 1 (x0 :: Y)
    have hd3 : RhoC.bil K (x0 :: Y) (fun j k => dl (1 + 2) (dist j k))
        = K.add (Corr.rr K 3 (x0 :: Y)) (Corr.rr K 3 (x0 :: Y)) := Corr.dist_bil K 2 (x0 :: Y)
    have st0 : K.add (cgc K (x0 :: Y) (x0 :: Y) 2) (RhoC.bil K (x0 :: Y) (fun j k => dl 0 (j + k)))
        = K.add (cgc K (x0 :: Y) (x0 :: Y) 0) (RhoC.bil K (x0 :: Y) (fun j k => dl (0 + 2) (dist j k))) :=
      RhoC.cgc_step K (x0 :: Y) 0
    have st1 : K.add (cgc K (x0 :: Y) (x0 :: Y) 3) (RhoC.bil K (x0 :: Y) (fun j k => dl 1 (j + k)))
        = K.add (cgc K (x0 :: Y) (x0 :: Y) 1) (RhoC.bil K (x0 :: Y) (fun j k => dl (1 + 2) (dist j k))) :=
      RhoC.cgc_step K (x0 :: Y) 1
    rw [conv0, hd2, hc0] at st0
    rw [conv1, hd3, hc1] at st1
    have e2 := eq_of_add K _ _ _ st0
    have e3 := eq_of_add K _ _ _ st1
    have hm : K.add (ReduceCBM.Mt K 1 0 (x0 :: Y)) (K.mul x0 x0) = Corr.rr K 0 (x0 :: Y) := mt_r0 K (x0 :: Y)
    have eM := eq_of_add K _ _ _ hm
    have hr0 : Corr.rr K 0 (x0 :: Y) = K.add (Corr.rr K 0 Y) (K.mul x0 x0) := rfl
    have hr1 : Corr.rr K 1 (x0 :: Y) = K.add (Corr.rr K 1 Y) (K.mul x0 (co K Y 0)) := rfl
    have key : LibRing.sub K (K.mul (cgc K (x0 :: Y) (x0 :: Y) 2) (cgc K (x0 :: Y) (x0 :: Y) 2))
        (K.mul (cgc K (x0 :: Y) (x0 :: Y) 1) (cgc K (x0 :: Y) (x0 :: Y) 3))
        = K.add (K.mul (ReduceCBM.Mt K 1 0 (x0 :: Y)) (ReduceCBM.Mt K 1 0 (x0 :: Y)))
          (K.add (K.add (K.add (K.mul (CauchyBinet2.ip K (co K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 2)) (Y.length + 3 + 1))
              (CauchyBinet2.ip K (VGoodPair.yv K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 1)) (Y.length + 3 + 1)))
              (K.neg (K.mul (CauchyBinet2.ip K (co K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 1)) (Y.length + 3 + 1))
                (CauchyBinet2.ip K (VGoodPair.yv K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 2)) (Y.length + 3 + 1)))))
            (K.add (K.mul (CauchyBinet2.ip K (co K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 2)) (Y.length + 3 + 1))
              (CauchyBinet2.ip K (VGoodPair.yv K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 1)) (Y.length + 3 + 1)))
              (K.neg (K.mul (CauchyBinet2.ip K (co K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 1)) (Y.length + 3 + 1))
                (CauchyBinet2.ip K (VGoodPair.yv K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 2)) (Y.length + 3 + 1))))))
          (K.add (K.add (K.mul (CauchyBinet2.ip K (co K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 2)) (Y.length + 3 + 1))
              (CauchyBinet2.ip K (VGoodPair.yv K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 1)) (Y.length + 3 + 1)))
              (K.neg (K.mul (CauchyBinet2.ip K (co K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 1)) (Y.length + 3 + 1))
                (CauchyBinet2.ip K (VGoodPair.yv K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 2)) (Y.length + 3 + 1)))))
            (K.add (K.mul (CauchyBinet2.ip K (co K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 2)) (Y.length + 3 + 1))
              (CauchyBinet2.ip K (VGoodPair.yv K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 1)) (Y.length + 3 + 1)))
              (K.neg (K.mul (CauchyBinet2.ip K (co K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 1)) (Y.length + 3 + 1))
                (CauchyBinet2.ip K (VGoodPair.yv K (x0 :: Y)) (fun i => co K (x0 :: Y) (i + 2)) (Y.length + 3 + 1))))))) := by
      rw [e2, e3, hc1, eM, hip1, hip2, hip3, hip4, hr0, hr1]
      unfold LibRing.sub
      show _ = _
      lib_ring
    rw [key]
    have c2 := TopLC.add_nn K O _ _ hcb hcb
    have c4 := TopLC.add_nn K O _ _ c2 c2
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.add_le_add _ _ _ _ (O.le_refl _) c4)
    lib_ring

end CBM2

#print axioms CBM2.sum_zero
#print axioms CBM2.rr_sum
#print axioms CBM2.conv0
#print axioms CBM2.conv1
#print axioms CBM2.mt_r0
#print axioms CBM2.lt_dest
#print axioms CBM2.atom_nn
#print axioms CBM2.cbm2
