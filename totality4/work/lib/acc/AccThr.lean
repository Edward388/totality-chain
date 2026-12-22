import lib.acc.AccACLinQ
/-
  lib/acc/AccThr.lean — T46 shared library, P vs NP cell 5' (round 364, walls W53/W58: threshold targets).
  The cube pair of AccACLinQ as a reusable statement (pair_fix): for a fixed-literal list K and s forms with
  6^L · 6^(|K| + s) < 7^L there are counts P ≠ N (≤ L) and B0 ≤ |K| such that for every number c of spare ones
  (c ≤ free positions after the segment) there are two inputs agreeing with K, with equal forms mod 6, of sizes
  P + B0 + c and N + B0 + c. For threshold targets Thr_k(x) = [|x| ≥ k] choosing c puts exactly one of the two at k
  (lin_thr), so a circuit of S MOD_6 and AND/OR gates (any depth, any fan-in) computing Thr_k on n bits needs
  k < 12 (2 S + 1) + S or n < k + 12 (2 S + 1) + S (ac_thr); for MAJORITY (k = n − k or k = n − k + 1) this gives
  n < 2 (12 (2 S + 1) + S) + 1.
    cnt_le, pair_fix, lin_thr, ac_thr
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccThr
open LibMod
open LibAccMod2Affine (sw sw_congr)
open LibAccSumMask (sumM cntM)
open LibAccSegSum (sw_coef vl len_vl nthB sumM_sw cntM_sw sw4id bal6)
open LibAccGenBlocks (add6)
open LibAccSignFix (memK cK ext ext_hi ext_lo sw_ind ind6)
open LibAccSpare (cntF spare spare_cnt free_ge sw_mono hitK)
open LibAccACLinQ (nthB_ge sw_trunc E2 base pt E2_symm E2_hi pt_agr pt_form base_split cntF_mono)
open LibAccACLin (AG vecA kl len_kl vecA_eq formG)
open LibAccSignLinN (key12 pw_le_exp)

theorem cnt_le (y : Nat → Bool) (L : Nat) : sw (fun _ => 1) y L ≤ L :=
  Nat.le_trans (sw_mono y (fun _ => true) L (fun _ _ _ => rfl)) (Nat.le_of_eq (LibAccMod2Affine.sw_ones L))

/-- **The cube pair with a free number of spare ones.** -/
theorem pair_fix (K : List (Prod Nat Bool)) (s : Nat) (A : Nat → Nat → Nat) (L n : Nat)
    (hL : 6 ^ L * 6 ^ (K.length + s) < 7 ^ L) (hLn : L ≤ n) :
    ∃ P N B0 : Nat, P ≠ N ∧ P ≤ L ∧ N ≤ L ∧ B0 ≤ K.length ∧ ∀ c, c ≤ cntF K L n →
      ∃ x0 x1 : Nat → Bool, (∀ j, memK K j = true → x0 j = cK K j) ∧ (∀ j, memK K j = true → x1 j = cK K j) ∧
        (∀ i, i < s → md 6 (sw (A i) x0 n) = md 6 (sw (A i) x1 n)) ∧
        sw (fun _ => 1) x0 n = P + (B0 + c) ∧ sw (fun _ => 1) x1 n = N + (B0 + c) := by
  have hL' : 6 ^ (vl (K.length + s) (ext K A) 0 L).length * 6 ^ (K.length + s)
      < 7 ^ (vl (K.length + s) (ext K A) 0 L).length := by rw [len_vl]; exact hL
  match LibAccSumQ.two_masks 4 (by decide) (K.length + s) (vl (K.length + s) (ext K A) 0 L) hL' with
  | ⟨m1, m2, l1', l2', hs, hc⟩ =>
    have l1 : m1.length = L := l1'.trans (len_vl _ _ L 0)
    have l2 : m2.length = L := l2'.trans (len_vl _ _ L 0)
    have killE : ∀ j, memK K j = true → E2 m1 m2 j = false := by
      intro j hm
      match Nat.lt_or_ge j L with
      | .inr l => exact E2_hi m1 m2 L l1 l2 j l
      | .inl l =>
        match ext_lo A j K hm with
        | ⟨k, hk, hext⟩ =>
          have hk' : k < K.length + s := Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
          have s6 := hs k hk'
          rw [sumM_sw _ (ext K A) k hk' L 0 m1 l1, sumM_sw _ (ext K A) k hk' L 0 m2 l2] at s6
          have co : ∀ t, t < L → ext K A k (0 + t) = cond (Nat.beq t j) 1 0 := by
            intro t _; rw [hext, Nat.zero_add]
          rw [sw_coef _ _ _ L co, sw_coef _ _ _ L co, sw_ind _ _ L l, sw_ind _ _ L l] at s6
          have bb := ind6 _ _ s6
          show xor (nthB m1 j) (nthB m2 j) = false
          rw [bb]; cases nthB m2 j <;> rfl
    have hc' := hc
    rw [cntM_sw L m1 l1, cntM_sw L m2 l2] at hc'
    have e4 := sw4id (fun _ => 1) (fun t => nthB m1 t) (fun t => nthB m2 t) L
    have tP : sw (fun _ => 1) (fun j => nthB m2 j && !nthB m1 j) n = sw (fun _ => 1) (fun j => nthB m2 j && !nthB m1 j) L :=
      sw_trunc _ _ L n hLn (fun t ht => by rw [nthB_ge m2 t (l2 ▸ ht)]; rfl)
    have tN : sw (fun _ => 1) (fun j => nthB m1 j && !nthB m2 j) n = sw (fun _ => 1) (fun j => nthB m1 j && !nthB m2 j) L :=
      sw_trunc _ _ L n hLn (fun t ht => by rw [nthB_ge m1 t (l1 ▸ ht)]; rfl)
    have pL := cnt_le (fun j => nthB m2 j && !nthB m1 j) L
    have nL := cnt_le (fun j => nthB m1 j && !nthB m2 j) L
    have bK : sw (fun _ => 1) (fun j => memK K j && (!E2 m1 m2 j && cK K j)) n ≤ K.length :=
      Nat.le_trans (sw_mono _ (fun j => memK K j) n (fun j _ h => by
        cases q : memK K j
        · have z : (false && (!E2 m1 m2 j && cK K j)) = false := rfl
          rw [q, z] at h; exact absurd h (by decide)
        · rfl)) (hitK K n)
    generalize hP : sw (fun _ => 1) (fun t => nthB m2 t && !nthB m1 t) L = P at e4 tP pL
    generalize hN : sw (fun _ => 1) (fun t => nthB m1 t && !nthB m2 t) L = N at e4 tN nL
    generalize hB : sw (fun _ => 1) (fun j => memK K j && (!E2 m1 m2 j && cK K j)) n = B0 at bK
    have PN : P ≠ N := by
      intro e
      apply hc'
      rw [e] at e4
      have e5 : sw (fun _ => 1) (fun t => nthB m1 t) L = sw (fun _ => 1) (fun t => nthB m2 t) L :=
        LibAccKillJunta.add_cancel _ _ N (by rw [e4, Nat.add_comm])
      rw [e5]
    refine ⟨P, N, B0, PN, pL, nL, bK, fun c hcf => ⟨pt m1 m2 K L c, pt m2 m1 K L c, fun j hm => pt_agr m1 m2 K L c j hm (killE j hm),
      fun j hm => pt_agr m2 m1 K L c j hm ((E2_symm m1 m2 j).trans (killE j hm)), fun i hi => ?_, ?_, ?_⟩⟩
    · rw [pt_form, pt_form]
      have t2 : sw (A i) (fun j => !E2 m2 m1 j && base K L c j) n = sw (A i) (fun j => !E2 m1 m2 j && base K L c j) n := by
        apply sw_congr; intro t _; rw [E2_symm]
      rw [t2]
      apply add6 _ _ _ _ _ rfl
      have s6 := hs (K.length + i) (Nat.add_lt_add_left hi _)
      rw [sumM_sw _ (ext K A) _ (Nat.add_lt_add_left hi _) L 0 m1 l1,
        sumM_sw _ (ext K A) _ (Nat.add_lt_add_left hi _) L 0 m2 l2] at s6
      have b := bal6 _ _ _ L s6
      rw [sw_coef (fun t => ext K A (K.length + i) (0 + t)) (A i) _ L (fun t _ => by rw [Nat.zero_add, ext_hi]),
        sw_coef (fun t => ext K A (K.length + i) (0 + t)) (A i) _ L (fun t _ => by rw [Nat.zero_add, ext_hi])] at b
      rw [sw_trunc _ _ L n hLn (fun t ht => by rw [nthB_ge m2 t (l2 ▸ ht)]; rfl),
        sw_trunc _ _ L n hLn (fun t ht => by rw [nthB_ge m1 t (l1 ▸ ht)]; rfl)]
      exact b
    · rw [pt_form, base_split m1 m2 K L c n l1 l2, hB, spare_cnt K L c n hcf, tP]
    · have B21 : sw (fun _ => 1) (fun j => memK K j && (!E2 m2 m1 j && cK K j)) n = B0 := by
        rw [← hB]; apply sw_congr; intro t _; rw [E2_symm]
      rw [pt_form, base_split m2 m1 K L c n l2 l1, B21, spare_cnt K L c n hcf, tN]

theorem le_cl (L a b : Nat) (h : L + a ≤ L + b) : a ≤ b := by
  match Nat.lt_or_ge b a with
  | .inr g => exact g
  | .inl g => exact absurd (Nat.lt_of_le_of_lt h (Nat.add_lt_add_left g L)) (Nat.lt_irrefl _)

theorem le_cr (a b K : Nat) (h : a + K ≤ b + K) : a ≤ b :=
  le_cl K a b (by rw [Nat.add_comm K a, Nat.add_comm K b]; exact h)

theorem ble_false {k a : Nat} (h : a < k) : Nat.ble k a = false := by
  cases q : Nat.ble k a
  · rfl
  · exact absurd (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true q) h) (Nat.lt_irrefl _)

/-- **Threshold targets: no output determined by s forms mod 6 on inputs agreeing with K computes
  Thr_k(x) = [|x| ≥ k] when L + |K| ≤ k, k + L + |K| ≤ n and 6^L · 6^(|K| + s) < 7^L.** -/
theorem lin_thr (K : List (Prod Nat Bool)) (s : Nat) (A : Nat → Nat → Nat) (L n k : Nat)
    (hL : 6 ^ L * 6 ^ (K.length + s) < 7 ^ L) (hk1 : L + K.length ≤ k) (hk2 : k + (L + K.length) ≤ n)
    (Out : (Nat → Bool) → Bool) (hcomp : ∀ x, Out x = Nat.ble k (sw (fun _ => 1) x n))
    (hinv : ∀ x y, (∀ j, memK K j = true → x j = cK K j) → (∀ j, memK K j = true → y j = cK K j) →
      (∀ i, i < s → md 6 (sw (A i) x n) = md 6 (sw (A i) y n)) → Out x = Out y) : False := by
  have hLn : L ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_add_right L _) hk1) (Nat.le_trans (Nat.le_add_right k _) hk2)
  match pair_fix K s A L n hL hLn, Nat.le.dest hLn with
  | ⟨P, N, B0, PN, pL, nL, bK, hpair⟩, ⟨e, he⟩ =>
    -- capacity: k ≤ free positions after the segment
    have cap : k ≤ cntF K L n := by
      have f := free_ge K L e
      have ke : k + K.length ≤ e := by
        apply le_cl L
        rw [he, show L + (k + K.length) = k + (L + K.length) by lib_nat]; exact hk2
      rw [← he]
      exact le_cr _ _ K.length (Nat.le_trans ke f)
    have hNB : ∀ M, M ≤ L → M + B0 ≤ k := fun M hM =>
      Nat.le_trans (Nat.add_le_add hM bK) hk1
    match Nat.lt_or_ge P N with
    | .inl lt =>
      match Nat.le.dest (hNB N nL) with
      | ⟨c, hc⟩ =>
        match hpair c (Nat.le_trans (Nat.le_trans (Nat.le_add_left c _) (Nat.le_of_eq hc)) cap) with
        | ⟨x0, x1, a0, a1, hf, s0, s1⟩ =>
          have h01 := hinv x0 x1 a0 a1 hf
          rw [hcomp, hcomp, s0, s1, show N + (B0 + c) = k by rw [← hc]; lib_nat, Nat.ble_eq_true_of_le (Nat.le_refl k),
            ble_false (show P + (B0 + c) < k by rw [← hc, show N + B0 + c = N + (B0 + c) by lib_nat]; exact Nat.add_lt_add_right lt _)] at h01
          exact absurd h01 (by decide)
    | .inr ge =>
      have lt : N < P := Nat.lt_of_le_of_ne ge (fun e => PN e.symm)
      match Nat.le.dest (hNB P pL) with
      | ⟨c, hc⟩ =>
        match hpair c (Nat.le_trans (Nat.le_trans (Nat.le_add_left c _) (Nat.le_of_eq hc)) cap) with
        | ⟨x0, x1, a0, a1, hf, s0, s1⟩ =>
          have h01 := hinv x0 x1 a0 a1 hf
          rw [hcomp, hcomp, s0, s1, show P + (B0 + c) = k by rw [← hc]; lib_nat, Nat.ble_eq_true_of_le (Nat.le_refl k),
            ble_false (show N + (B0 + c) < k by rw [← hc, show P + B0 + c = P + (B0 + c) by lib_nat]; exact Nat.add_lt_add_right lt _)] at h01
          exact absurd h01 (by decide)

/-- Thr_k computed by a circuit of MOD_6 and AND/OR gates. -/
def ComputesThr (k n : Nat) (C : Nat → AG) (S o : Nat) : Prop :=
  ∀ x : Nat → Bool, vecA n x C S o = cond (Nat.ble k (sw (fun _ => 1) x n)) 1 0

/-- **A circuit of S MOD_6 and AND/OR gates (any depth, any fan-in) does not compute Thr_k on n bits when
  12 (2 S + 1) + S ≤ k and k + 12 (2 S + 1) + S ≤ n (so MAJORITY needs S = Omega(n)).** -/
theorem ac_thr (k n : Nat) (C : Nat → AG) (S o : Nat) (hk1 : 12 * (2 * S + 1) + S ≤ k)
    (hk2 : k + (12 * (2 * S + 1) + S) ≤ n) (hc : ComputesThr k n C S o) : False := by
  have hle : (kl C S).length + S ≤ 2 * S := by
    rw [show 2 * S = S + S by lib_nat]; exact Nat.add_le_add_right (len_kl C S) S
  have hp : 6 ^ ((kl C S).length + S) ≤ 6 ^ (2 * S) := by
    match Nat.le.dest hle with
    | ⟨c, hc'⟩ => rw [← hc']; exact pw_le_exp _ c
  have hK : 12 * (2 * S + 1) + (kl C S).length ≤ 12 * (2 * S + 1) + S := Nat.add_le_add_left (len_kl C S) _
  apply lin_thr (kl C S) S (fun i => formG (C i)) (12 * (2 * S + 1)) n k
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hp) (key12 (2 * S)))
    (Nat.le_trans hK hk1) (Nat.le_trans (Nat.add_le_add_left hK k) hk2)
    (fun x => Nat.beq (vecA n x C S o) 1)
  · intro x
    show Nat.beq (vecA n x C S o) 1 = _
    rw [hc x]
    cases Nat.ble k (sw (fun _ => 1) x n) <;> rfl
  · intro x y hx hy hz
    show Nat.beq (vecA n x C S o) 1 = Nat.beq (vecA n y C S o) 1
    rw [vecA_eq n x y C S hx hy hz S (Nat.le_refl S) o]

end LibAccThr

#print axioms LibAccThr.cnt_le
#print axioms LibAccThr.pair_fix
#print axioms LibAccThr.le_cl
#print axioms LibAccThr.le_cr
#print axioms LibAccThr.ble_false
#print axioms LibAccThr.lin_thr
#print axioms LibAccThr.ac_thr
