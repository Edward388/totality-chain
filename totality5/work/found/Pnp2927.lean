/-
  T330 piece 2927. found/Pnp2927 -- cell 3, step C2e-5c: one level of the satF arithmetic as one run.
  lv4v reads the top bit of the comparison (Pnp2924 cmp_msb) and so gives z' with val z' = e + M when 2 e <= M and
  val z' = e otherwise. level_run joins the four phases of LV (Pnp2925-2926): from z on 30 (width W + 1, val z < 2 ^ W)
  and the five constant words of the level on the list 31, the program LV ends at 231 with z' on 30,
  val z' = lvl (val M) P (val z) (Pnp2923), val z' < 2 ^ W, all its scratch registers empty again and every other register
  unchanged (frame for every register outside its scratch set), in at most (W + 1)(25 W + 98) + 24 steps.
    * beq_lt, beq_gt, ble_false, half, bnd, lv4v, level_run.
  CIC dependence: none.
-/
import found.Pnp2926
import found.Pnp2924
import found.Pnp2923
import lib.Semi
namespace Found.Pnp2927
set_option autoImplicit false
open Found.Pnp20 (revApp)
open Found.Pnp2879 (RunsI runsI_seq)
open Found.Pnp2869 (rep)
open Found.Pnp2872 (addBits)
open Found.Pnp2873 (bv val)
open Found.Pnp2876 (encW)
open Found.Pnp2917 (notL len_notL len_add)
open Found.Pnp2919 (revApp_snoc val_snoc)
open Found.Pnp2920 (lenR len_snoc)
open Found.Pnp2922 (modM_rev)
open Found.Pnp2924 (cmp_msb add_fit)
open Found.Pnp2925 (LV lv1 lv2 rep_last)
open Found.Pnp2926 (lv3 lv4k lv4a)
open Found.Pnp2923 (lvl)

theorem beq_lt : forall (i k : Nat), i < k -> Nat.beq i k = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | i + 1, k + 1, h => beq_lt i k (Nat.lt_of_succ_lt_succ h)

theorem beq_gt : forall (i k : Nat), k < i -> Nat.beq i k = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | i + 1, k + 1, h => beq_gt i k (Nat.lt_of_succ_lt_succ h)

theorem ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true hb) h) (Nat.lt_irrefl _)

/-- **the comparison with H + 1 is the test 2 e <= m.** -/
theorem half (H m e : Nat) (h1 : 2 * H <= m) (h2 : m < 2 * H + 2) : (!(Nat.ble (H + 1) e)) = Nat.ble (2 * e) m := by
  cases hb : Nat.ble (H + 1) e with
  | true =>
    have hle := Nat.le_of_ble_eq_true hb
    have h3 : 2 * (H + 1) <= 2 * e := Nat.mul_le_mul_left 2 hle
    have e2 : 2 * (H + 1) = 2 * H + 2 := Nat.mul_succ 2 H
    rw [e2] at h3
    exact (ble_false (Nat.lt_of_lt_of_le h2 h3)).symm
  | false =>
    have hn : Not (H + 1 <= e) := fun h => by
      have := (Nat.ble_eq_true_of_le h).symm.trans hb
      cases this
    have hlt : e < H + 1 := Nat.gt_of_not_le hn
    have hle : e <= H := Nat.le_of_lt_succ hlt
    exact (Nat.ble_eq_true_of_le (Nat.le_trans (Nat.mul_le_mul_left 2 hle) h1)).symm

theorem bnd (W a1 n2 a3 a4 : Nat) (h1 : a1 = 19 * (W + 1) + 8) (h2 : n2 <= (W + 1) * (25 * W + 42) + 1 + ((W + 1) + 1))
    (h3 : a3 = 18 * (W + 1) + 7) (h4 : a4 <= 18 * (W + 1) + 7) :
    a1 + n2 + a3 + a4 <= (W + 1) * (25 * W + 98) + 24 := by
  rw [h1, h3]
  have e : 19 * (W + 1) + 8 + ((W + 1) * (25 * W + 42) + 1 + ((W + 1) + 1)) + (18 * (W + 1) + 7) + (18 * (W + 1) + 7)
      = (W + 1) * (25 * W + 98) + 24 := by lib_nat
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left h2 _) _) h4) (Nat.le_of_eq e)

/-- **Phase 4 with its value: val z' = e + M when 2 e <= M, else e.** -/
theorem lv4v (W H e : Nat) (M G R rest : List Bool) (hR : R.length = W + 1) (hRv : val R = e) (he : e < val M)
    (hM : M.length = W + 1) (hmm : val M + val M <= 2 ^ W) (hG : G.length = W + 1) (hGv : val G = H + 1)
    (hGlt : val G < 2 ^ W) (hH1 : 2 * H <= val M) (hH2 : val M < 2 * H + 2) (x : Nat -> List Bool)
    (h41 : x 41 = revApp (addBits true R (notL G)) []) (h31 : x 31 = encW M ++ rest) (h42 : x 42 = [])
    (h43 : x 43 = []) (h44 : x 44 = []) (h45 : x 45 = []) (h35 : x 35 = revApp R []) (h30 : x 30 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool => Exists fun z' : List Bool =>
      n <= 18 * (W + 1) + 7 /\ RunsI LV n 170 x 231 y /\ y 30 = z' /\ z'.length = W + 1 /\
      val z' = cond (Nat.ble (2 * e) (val M)) (e + val M) e /\ val z' < 2 ^ W /\ y 31 = rest /\
      y 35 = [] /\ y 41 = [] /\ y 42 = [] /\ y 43 = [] /\ y 44 = [] /\ y 45 = [] /\
      (forall i, Nat.beq i 30 = false -> Nat.beq i 31 = false -> Nat.beq i 35 = false -> Nat.beq i 41 = false ->
        Nat.beq i 42 = false -> Nat.beq i 43 = false -> Nat.beq i 44 = false -> Nat.beq i 45 = false ->
        y i = x i) := by
  have hRlt : val R < 2 ^ W := by
    rw [hRv]; exact Nat.lt_of_lt_of_le he (Nat.le_trans (Nat.le_add_right _ _) hmm)
  have ⟨L0, c, ec, h0, hc⟩ := cmp_msb W R G hR hG hRlt hGlt
  rw [ec, revApp_snoc] at h41
  have hcm : c = Nat.ble (2 * e) (val M) := by rw [hc, hRv, hGv]; exact half H (val M) e hH1 hH2
  have hm2 : e + val M < 2 ^ W := Nat.lt_of_lt_of_le (Nat.add_lt_add_right he _) hmm
  cases c with
  | false =>
    have ⟨y, q, a30, a31, a35, a41, a42, aO⟩ := lv4k R (revApp L0 []) M rest x h41 h31 h42 h35 h30
    refine ⟨_, y, R, ?_, q, a30, hR, ?_, ?_, a31, a35, a41, a42, ?_, ?_, ?_, ?_⟩
    · rw [lenR, h0, hM, hR]; exact Nat.le.intro (k := 9 * W + 10) (by lib_nat)
    · rw [← hcm]; exact hRv
    · exact hRlt
    · rw [aO 43 rfl rfl rfl rfl rfl]; exact h43
    · rw [aO 44 rfl rfl rfl rfl rfl]; exact h44
    · rw [aO 45 rfl rfl rfl rfl rfl]; exact h45
    · intro i i30 i31 i35 i41 i42 _ _ _; exact aO i i30 i31 i35 i41 i42
  | true =>
    have hlM : R.length = M.length := hR.trans hM.symm
    have ⟨y, q, a30, a31, a35, a41, a42, a43, a44, a45, aO⟩ :=
      lv4a R (revApp L0 []) M rest hlM x h41 h31 h42 h43 h44 h45 h35 h30
    have hfit : val R + val M < 2 ^ R.length := by
      rw [hR, hRv, Nat.pow_succ, Nat.mul_two]; exact Nat.lt_of_lt_of_le hm2 (Nat.le_add_right _ _)
    have hv := add_fit R M hlM hfit
    refine ⟨_, y, addBits false R M, ?_, q, a30, (len_add false R M hlM).trans hR, ?_, ?_, a31, a35, a41, a42,
      a43, a44, a45, aO⟩
    · rw [lenR, h0, hM, hR]; exact Nat.le_of_eq (by lib_nat)
    · rw [hv, hRv, ← hcm]; rfl
    · rw [hv, hRv]; exact hm2

/-- **One level of the satF arithmetic as one run of LV.** -/
theorem level_run (W P H : Nat) (M d G z rest : List Bool) (hM : M.length = W + 1) (hm0 : 0 < val M)
    (hmm : val M + val M <= 2 ^ W) (hd : d.length = W + 1) (hdv : val d = P * (val M - 1)) (hdlt : val d < 2 ^ W)
    (hG : G.length = W + 1) (hGv : val G = H + 1) (hGlt : val G < 2 ^ W) (hH1 : 2 * H <= val M)
    (hH2 : val M < 2 * H + 2) (hz : z.length = W + 1) (hzlt : val z < 2 ^ W) (x : Nat -> List Bool)
    (h31 : x 31 = encW (notL M) ++ (encW d ++ (encW (rep (W + 1) false) ++ (encW (notL G) ++ (encW M ++ rest)))))
    (h30 : x 30 = z) (h21 : x 21 = []) (h22 : x 22 = []) (h23 : x 23 = []) (h24 : x 24 = []) (h25 : x 25 = [])
    (h26 : x 26 = []) (h27 : x 27 = []) (h29 : x 29 = []) (h32 : x 32 = []) (h33 : x 33 = []) (h34 : x 34 = [])
    (h35 : x 35 = []) (h36 : x 36 = []) (h38 : x 38 = []) (h39 : x 39 = []) (h40 : x 40 = []) (h41 : x 41 = [])
    (h42 : x 42 = []) (h43 : x 43 = []) (h44 : x 44 = []) (h45 : x 45 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool => Exists fun z' : List Bool =>
      n <= (W + 1) * (25 * W + 98) + 24 /\ RunsI LV n 0 x 231 y /\ y 30 = z' /\ z'.length = W + 1 /\
      val z' = lvl (val M) P (val z) /\ val z' < 2 ^ W /\ y 31 = rest /\
      y 21 = [] /\ y 22 = [] /\ y 23 = [] /\ y 24 = [] /\ y 25 = [] /\ y 26 = [] /\ y 27 = [] /\ y 29 = [] /\
      y 32 = [] /\ y 33 = [] /\ y 34 = [] /\ y 35 = [] /\ y 36 = [] /\ y 38 = [] /\ y 39 = [] /\ y 40 = [] /\
      y 41 = [] /\ y 42 = [] /\ y 43 = [] /\ y 44 = [] /\ y 45 = [] /\
      (forall i, Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 23 = false -> Nat.beq i 24 = false -> Nat.beq i 25 = false -> Nat.beq i 26 = false -> Nat.beq i 27 = false -> Nat.beq i 29 = false -> Nat.beq i 30 = false -> Nat.beq i 31 = false -> Nat.beq i 32 = false -> Nat.beq i 33 = false -> Nat.beq i 34 = false -> Nat.beq i 35 = false -> Nat.beq i 36 = false -> Nat.beq i 38 = false -> Nat.beq i 39 = false -> Nat.beq i 40 = false -> Nat.beq i 41 = false -> Nat.beq i 42 = false -> Nat.beq i 43 = false -> Nat.beq i 44 = false -> Nat.beq i 45 = false -> y i = x i) := by
  have hm : val M < 2 ^ W := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm0 (val M)) hmm
  have hl : z.length = d.length := hz.trans hd.symm
  have ⟨y1, q1, a31, a40, a29, a21, a30, a32, a33, aO⟩ :=
    lv1 (notL M) d (rep (W + 1) false) z _ hl x h31 h40 h32 h33 h29 h21 h30
  have ⟨n2, y2, r1, hn2, q2, b21, b1l, bv1, b29, b40, b22, b23, b24, b25, b26, b27, bO⟩ :=
    lv2 W M hM hm hm0 _ y1 a29 (a21.trans (rep_last W))
      ((aO 22 rfl rfl rfl rfl rfl rfl rfl).trans h22) ((aO 23 rfl rfl rfl rfl rfl rfl rfl).trans h23) ((aO 24 rfl rfl rfl rfl rfl rfl rfl).trans h24)
      ((aO 25 rfl rfl rfl rfl rfl rfl rfl).trans h25) ((aO 26 rfl rfl rfl rfl rfl rfl rfl).trans h26) ((aO 27 rfl rfl rfl rfl rfl rfl rfl).trans h27) a40
  have hR : (r1 ++ [false]).length = W + 1 := by rw [len_snoc, b1l]
  have hRg : (r1 ++ [false]).length = (notL G).length := hR.trans ((len_notL G).trans hG).symm
  have ⟨y3, q3, c35, c41, c31, c21, c34, c36, c38, c39, cO⟩ :=
    lv3 (r1 ++ [false]) (notL G) (encW M ++ rest) hRg y2 b21 ((bO 34 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((aO 34 rfl rfl rfl rfl rfl rfl rfl).trans h34)) ((bO 35 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((aO 35 rfl rfl rfl rfl rfl rfl rfl).trans h35)) ((bO 36 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((aO 36 rfl rfl rfl rfl rfl rfl rfl).trans h36))
      ((bO 31 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans a31) ((bO 38 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((aO 38 rfl rfl rfl rfl rfl rfl rfl).trans h38)) ((bO 39 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((aO 39 rfl rfl rfl rfl rfl rfl rfl).trans h39)) ((bO 41 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((aO 41 rfl rfl rfl rfl rfl rfl rfl).trans h41))
  have hs : val z + val d < 2 ^ z.length := by
    rw [hz, Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add hzlt hdlt
  have eR : val (r1 ++ [false]) = LibMod.md (val M) (val z + P * (val M - 1)) := by
    rw [val_snoc]
    show val r1 + 2 ^ r1.length * 0 = _
    rw [Nat.mul_zero, Nat.add_zero, bv1, modM_rev, Found.Pnp2916.modL_md _ hm0, add_fit z d hl hs, hdv]
  have he : LibMod.md (val M) (val z + P * (val M - 1)) < val M := LibMod.md_lt hm0 _
  have ⟨n4, y4, z', hn4, q4, d30, dl, dv, dlt, d31, d35, d41, d42, d43, d44, d45, dO⟩ :=
    lv4v W H _ M G (r1 ++ [false]) rest hR eR he hM hmm hG hGv hGlt hH1 hH2 y3 c41 c31
      ((cO 42 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((bO 42 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((aO 42 rfl rfl rfl rfl rfl rfl rfl).trans h42))) ((cO 43 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((bO 43 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((aO 43 rfl rfl rfl rfl rfl rfl rfl).trans h43))) ((cO 44 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((bO 44 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((aO 44 rfl rfl rfl rfl rfl rfl rfl).trans h44))) ((cO 45 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((bO 45 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((aO 45 rfl rfl rfl rfl rfl rfl rfl).trans h45))) c35
      ((cO 30 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((bO 30 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans a30))
  have s := runsI_seq _ _ _ 0 170 231 x y3 y4
    (runsI_seq _ _ _ 0 123 170 x y2 y3 (runsI_seq _ _ _ 0 48 123 x y1 y2 q1 q2) q3) q4
  have h1 : (4 * (notL M).length + 2) + (4 * d.length + 2) + (3 * d.length + 1) + (4 * z.length + 1) +
      (4 * (rep (W + 1) false).length + 2) = 19 * (W + 1) + 8 := by
    rw [len_notL, hM, hd, hz, Found.Pnp2903.len_rep]; lib_nat
  have hn2' : n2 <= (W + 1) * (25 * W + 42) + 1 + ((W + 1) + 1) := by
    rw [lenR, len_add false z d hl, hz, lenR, len_notL, hM] at hn2; exact hn2
  have h3 : (4 * (r1 ++ [false]).length + 1) + (3 * (r1 ++ [false]).length + 1) + (4 * (notL G).length + 2) +
      (3 * (notL G).length + 1) + 1 + (4 * (r1 ++ [false]).length + 1) = 18 * (W + 1) + 7 := by
    rw [hR, len_notL, hG]; lib_nat
  refine ⟨_, y4, z', bnd W _ n2 _ n4 h1 hn2' h3 hn4, s, d30, dl, dv, dlt, d31,
    (dO 21 rfl rfl rfl rfl rfl rfl rfl rfl).trans c21,
    (dO 22 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((cO 22 rfl rfl rfl rfl rfl rfl rfl rfl).trans b22),
    (dO 23 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((cO 23 rfl rfl rfl rfl rfl rfl rfl rfl).trans b23),
    (dO 24 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((cO 24 rfl rfl rfl rfl rfl rfl rfl rfl).trans b24),
    (dO 25 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((cO 25 rfl rfl rfl rfl rfl rfl rfl rfl).trans b25),
    (dO 26 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((cO 26 rfl rfl rfl rfl rfl rfl rfl rfl).trans b26),
    (dO 27 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((cO 27 rfl rfl rfl rfl rfl rfl rfl rfl).trans b27),
    (dO 29 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((cO 29 rfl rfl rfl rfl rfl rfl rfl rfl).trans b29),
    (dO 32 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((cO 32 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((bO 32 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans a32)),
    (dO 33 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((cO 33 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((bO 33 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans a33)),
    (dO 34 rfl rfl rfl rfl rfl rfl rfl rfl).trans c34,
    d35,
    (dO 36 rfl rfl rfl rfl rfl rfl rfl rfl).trans c36,
    (dO 38 rfl rfl rfl rfl rfl rfl rfl rfl).trans c38,
    (dO 39 rfl rfl rfl rfl rfl rfl rfl rfl).trans c39,
    (dO 40 rfl rfl rfl rfl rfl rfl rfl rfl).trans ((cO 40 rfl rfl rfl rfl rfl rfl rfl rfl).trans b40),
    d41,
    d42,
    d43,
    d44,
    d45, ?_⟩
  intro i i21 i22 i23 i24 i25 i26 i27 i29 i30 i31 i32 i33 i34 i35 i36 i38 i39 i40 i41 i42 i43 i44 i45
  rw [dO i i30 i31 i35 i41 i42 i43 i44 i45, cO i i21 i31 i34 i35 i36 i38 i39 i41,
    bO i i21 i22 i23 i24 i25 i26 i27 i29 i40, aO i i21 i29 i30 i31 i32 i33 i40]

end Found.Pnp2927

#print axioms Found.Pnp2927.beq_lt
#print axioms Found.Pnp2927.beq_gt
#print axioms Found.Pnp2927.ble_false
#print axioms Found.Pnp2927.half
#print axioms Found.Pnp2927.bnd
#print axioms Found.Pnp2927.lv4v
#print axioms Found.Pnp2927.level_run
