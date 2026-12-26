/-
  ym/TwoSlopeTail — T45, MK-dec step M8 (a): the rows of large index of the product of a two-slope list, with a fixed gain.
  For 0 < P ≤ P0 < 1 let X = T(P0⁴; L; P²) (cut at any length), A = X·X, and t_n the ratio of the target list T(P0²; L; P). Then there
  are μ > 0, L1 and n1, depending on P0 only, such that for all L ≥ L1, all n ≥ n1, all lengths and all P ≤ P0
      (1 + μ)(n+1) A_{n+1} ≤ (n+2) t_n A_n.
  The ratio of X at n is t_n², and three facts about t feed ym/TwoParent: t_i t_A ≤ t_0 t_{i+A} (the ratio-of-ratios does not drop),
  P² ≤ t_{n+1}/t_n ≤ 1, and t_m = P^{2m+3} for m ≤ L.
  This replaces the hypothesis Extra of ym/MKSplit on the rows n ≥ n1.  Lean 4 core only, no axioms.
-/
import ym.TwoParent
import ym.HeatLowPf

namespace TwoSlopeTail

open YMChain LinkIntegral SU2Char HeatPair MKDecFlow MKHalf MKSplit

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## ratios whose ratio does not drop -/

section mono
variable (h1 : O.le K.zero K.one) (r0 : R) (ρ : Nat → R) (h0 : O.le K.zero r0) (hρ : ∀ k, O.le K.zero (ρ k))
  (hρ1 : ∀ k, O.le (ρ k) K.one) (hm : ∀ k, O.le (ρ k) (ρ (k + 1)))

include hm in
theorem rho_mono (i : Nat) : ∀ d, O.le (ρ i) (ρ (i + d))
  | 0 => O.le_refl _
  | d + 1 => O.le_trans _ _ _ (rho_mono i d) (hm (i + d))

include h0 hρ hρ1 in
theorem anti (i : Nat) : ∀ d, O.le (MonoRef.rs K r0 ρ (i + d)) (MonoRef.rs K r0 ρ i)
  | 0 => O.le_refl _
  | d + 1 => by
    have ih := anti i d
    have a := O.mul_nonneg _ _ (UVRec.to_sub K O _ _ (hρ1 (i + d))) (MonoRef.rs_nn K O r0 ρ h0 hρ (i + d))
    refine O.le_trans _ _ _ ?_ ih
    show O.le (K.mul (ρ (i + d)) (MonoRef.rs K r0 ρ (i + d))) (MonoRef.rs K r0 ρ (i + d))
    exact UVRec.of_cert K O _ _ _ a (by lib_ring)

include h0 hρ hm in
/-- t_i t_A ≤ t_0 t_{i+A} -/
theorem super (A : Nat) : ∀ i, O.le (K.mul (MonoRef.rs K r0 ρ i) (MonoRef.rs K r0 ρ A)) (K.mul r0 (MonoRef.rs K r0 ρ (i + A)))
  | 0 => by
    rw [Nat.zero_add]
    exact O.le_refl _
  | i + 1 => by
    have ih := super A i
    have nn := MonoRef.rs_nn K O r0 ρ h0 hρ
    have a := O.mul_nonneg _ _ (hρ i) (UVRec.to_sub K O _ _ ih)
    have b := O.mul_nonneg _ _ (UVRec.to_sub K O _ _ (rho_mono K O ρ hm i A)) (O.mul_nonneg _ _ h0 (nn (i + A)))
    rw [show i + 1 + A = i + A + 1 by lib_nat]
    show O.le (K.mul (K.mul (ρ i) (MonoRef.rs K r0 ρ i)) (MonoRef.rs K r0 ρ A)) (K.mul r0 (K.mul (ρ (i + A)) (MonoRef.rs K r0 ρ (i + A))))
    exact UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ a b) (by lib_ring)

include h1 h0 hρ in
/-- a^D t_A ≤ t_{A+D} -/
theorem lower (a : R) (ha : O.le K.zero a) (hA : ∀ k, O.le a (ρ k)) (A : Nat) : ∀ D,
    O.le (K.mul (pwR K a D) (MonoRef.rs K r0 ρ A)) (MonoRef.rs K r0 ρ (A + D))
  | 0 => R2aAbs.leq K O _ _ (by
    show K.mul K.one (MonoRef.rs K r0 ρ A) = MonoRef.rs K r0 ρ A
    lib_ring)
  | D + 1 => by
    have ih := lower a ha hA A D
    have x := O.mul_nonneg _ _ ha (UVRec.to_sub K O _ _ ih)
    have y := O.mul_nonneg _ _ (UVRec.to_sub K O _ _ (hA (A + D))) (MonoRef.rs_nn K O r0 ρ h0 hρ (A + D))
    show O.le (K.mul (K.mul (pwR K a D) a) (MonoRef.rs K r0 ρ A)) (K.mul (ρ (A + D)) (MonoRef.rs K r0 ρ (A + D)))
    exact UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ x y) (by lib_ring)

end mono

/-! ## the two-slope ratios -/

theorem le_canc (a b : Nat) : ∀ c, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => le_canc a b c (Nat.le_of_succ_le_succ h)

theorem step_sq (a b : R) : ∀ L k, MonoRef.step (K.mul a a) (K.mul b b) L k = K.mul (MonoRef.step a b L k) (MonoRef.step a b L k)
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | L + 1, k + 1 => step_sq a b L k

theorem step_lo (a b : R) : ∀ L k, k < L → MonoRef.step a b L k = a
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | L + 1, k + 1, h => step_lo a b L k (Nat.lt_of_succ_lt_succ h)

/-- the ratio of T(P0⁴; L; P²) is the square of the ratio of T(P0²; L; P) -/
theorem rT_sq (P0 P : R) (L : Nat) : ∀ k,
    rT K (f4 K P0) L (K.mul P P) k = K.mul (rT K (K.mul P0 P0) L P k) (rT K (K.mul P0 P0) L P k)
  | 0 => by
    show K.mul (K.mul (K.mul P P) (K.mul P P)) (K.mul P P) = K.mul (K.mul (K.mul P P) P) (K.mul (K.mul P P) P)
    lib_ring
  | k + 1 => by
    show K.mul (MonoRef.step (K.mul (K.mul P P) (K.mul P P)) (K.mul (K.mul P0 P0) (K.mul P0 P0)) L k) (rT K (f4 K P0) L (K.mul P P) k)
      = K.mul (K.mul (MonoRef.step (K.mul P P) (K.mul P0 P0) L k) (rT K (K.mul P0 P0) L P k))
        (K.mul (MonoRef.step (K.mul P P) (K.mul P0 P0) L k) (rT K (K.mul P0 P0) L P k))
    rw [step_sq, rT_sq P0 P L k]
    lib_ring

theorem rT_low (b P : R) (L : Nat) : ∀ m, m ≤ L → rT K b L P m = pwR K P (2 * m + 3)
  | 0, _ => by
    show K.mul (K.mul P P) P = K.mul (K.mul (K.mul K.one P) P) P
    lib_ring
  | m + 1, h => by
    have ih := rT_low b P L m (Nat.le_of_succ_le h)
    show K.mul (MonoRef.step (K.mul P P) b L m) (rT K b L P m) = _
    rw [step_lo (K.mul P P) b L m h, ih, show 2 * (m + 1) + 3 = 2 * m + 3 + 2 by lib_nat]
    show _ = K.mul (K.mul (pwR K P (2 * m + 3)) P) P
    lib_ring

theorem pw_sq (P : R) : ∀ B, pwR K (K.mul P P) B = pwR K P (2 * B)
  | 0 => rfl
  | B + 1 => by
    rw [show 2 * (B + 1) = 2 * B + 2 by lib_nat]
    show K.mul (pwR K (K.mul P P) B) (K.mul P P) = K.mul (K.mul (pwR K P (2 * B)) P) P
    rw [pw_sq P B]
    lib_ring

section tail
variable (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P0 P μ : R) (B M L n : Nat)
  (hP : YMChain.Pos K O P) (hPP : O.le P P0) (hP1 : O.le P0 K.one) (hμ : O.le K.zero μ)
  (hB : O.le (K.mul (cN K (B + 1)) (K.mul (K.add K.one μ) P0)) (cN K B))
  (hM : O.le (K.mul (K.mul (cN K 4) (K.add K.one μ)) (pwR K P0 (2 * M + 3))) K.one) (hL : M + B ≤ L) (hn : M + B + B ≤ n)

include F h1 h10 hP hPP hP1 hμ hB hM hL hn in
/-- **the row n for the sequences cut at any length** -/
theorem tail_row (N : Nat) :
    O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (TwoParent.dbl K (TwoParent.yy K (MonoRef.us K (rT K (f4 K P0) L (K.mul P P)))) N (n + 1)))
      (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul P0 P0) L P n)) (TwoParent.dbl K (TwoParent.yy K (MonoRef.us K (rT K (f4 K P0) L (K.mul P P)))) N n)) := by
  have hP0 := O.le_trans _ _ _ hP.1 hPP
  have P1 := O.le_trans _ _ _ hPP hP1
  have a0 := O.mul_nonneg _ _ hP.1 hP.1
  have b0 := O.mul_nonneg _ _ hP0 hP0
  have ab := mul_mono K O P P0 P P0 hP.1 hP0 hPP hPP
  have b1 := mul_le_one K O h1 _ _ hP0 hP1 hP1
  have a1 := O.le_trans _ _ _ ab b1
  have r00 : O.le K.zero (K.mul (K.mul P P) P) := O.mul_nonneg _ _ a0 hP.1
  have s0 : ∀ k, O.le K.zero (MonoRef.step (K.mul P P) (K.mul P0 P0) L k) := fun k => by
    cases MonoRef.step_or (K.mul P P) (K.mul P0 P0) L k with
    | inl e => rw [e]; exact a0
    | inr e => rw [e]; exact b0
  have s1 : ∀ k, O.le (MonoRef.step (K.mul P P) (K.mul P0 P0) L k) K.one := fun k => by
    cases MonoRef.step_or (K.mul P P) (K.mul P0 P0) L k with
    | inl e => rw [e]; exact a1
    | inr e => rw [e]; exact b1
  have sa : ∀ k, O.le (K.mul P P) (MonoRef.step (K.mul P P) (K.mul P0 P0) L k) := fun k => by
    cases MonoRef.step_or (K.mul P P) (K.mul P0 P0) L k with
    | inl e => rw [e]; exact O.le_refl _
    | inr e => rw [e]; exact ab
  have sm := MonoRef.step_mono K O (K.mul P P) (K.mul P0 P0) ab L
  have an : ∀ i d, O.le (rT K (K.mul P0 P0) L P (i + d)) (rT K (K.mul P0 P0) L P i) := anti K O _ _ r00 s0 s1
  have sp : ∀ i A, O.le (K.mul (rT K (K.mul P0 P0) L P i) (rT K (K.mul P0 P0) L P A)) (K.mul (K.mul (K.mul P P) P) (rT K (K.mul P0 P0) L P (i + A))) :=
    fun i A => super K O _ _ r00 s0 sm A i
  have lo : ∀ A D, O.le (K.mul (pwR K (K.mul P P) D) (rT K (K.mul P0 P0) L P A)) (rT K (K.mul P0 P0) L P (A + D)) :=
    lower K O h1 _ _ r00 s0 (K.mul P P) a0 sa
  have t0 : ∀ k, O.le K.zero (rT K (K.mul P0 P0) L P k) := MonoRef.rs_nn K O _ _ r00 s0
  have sne : ∀ k, MonoRef.step (K.mul P P) (K.mul P0 P0) L k ≠ K.zero := fun k e => by
    have t := sa k
    rw [e] at t
    exact FlowStep.mul_ne K O F h10 _ _ hP.2 hP.2 (O.le_antisymm _ _ t a0)
  have tne : ∀ k, rT K (K.mul P0 P0) L P k ≠ K.zero :=
    MonoRef.rs_ne K O F h10 _ _ (FlowStep.mul_ne K O F h10 _ _ (FlowStep.mul_ne K O F h10 _ _ hP.2 hP.2) hP.2) sne
  have q0 : ∀ k, O.le K.zero (rT K (f4 K P0) L (K.mul P P) k) := fun k => by
    rw [rT_sq]
    exact O.mul_nonneg _ _ (t0 k) (t0 k)
  have mu1 := UVRec.nn_add K O _ _ h1 hμ
  -- (1 + μ) P0 ≤ 1
  have c1 : O.le (K.mul (K.add K.one μ) P0) K.one := by
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K (B + 1)) _ (B2Box.pos_succ K O h1 h10 B)
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ hB) h1) (R2aAbs.leq K O _ _ ?_)
    rw [show cN K (B + 1) = K.add K.one (cN K B) from rfl]
    lib_ring
  refine TwoParent.row_gain K O h1 (MonoRef.us K (rT K (f4 K P0) L (K.mul P P))) (rT K (f4 K P0) L (K.mul P P))
    (MonoRef.us_nn K O h1 _ q0) q0 (fun k => rfl) n B μ (rT K (K.mul P0 P0) L P n) P hμ ⟨t0 n, tne n⟩ hP ?_ ?_ ?_ h10 N
  · -- (i)
    intro i A hiA
    have key : O.le (K.mul (rT K (K.mul P0 P0) L P i) (rT K (K.mul P0 P0) L P A)) (K.mul (rT K (K.mul P0 P0) L P n) P) := by
      refine O.le_trans _ _ _ (sp i A) ?_
      cases n with
      | zero =>
        have e := an 0 (i + A)
        rw [Nat.zero_add] at e
        have p2 := O.mul_nonneg _ _ hP.1 (UVRec.to_sub K O _ _ a1)
        have x := O.mul_nonneg _ _ r00 (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ e) p2)
        refine UVRec.of_cert K O _ _ _ x ?_
        rw [show rT K (K.mul P0 P0) L P 0 = K.mul (K.mul P P) P from rfl]
        lib_ring
      | succ m =>
        obtain ⟨d, hd⟩ := VQChunk.le_ex (Nat.le_of_succ_le_succ hiA)
        have e := an m d
        rw [← hd] at e
        have x := O.mul_nonneg _ _ r00 (UVRec.to_sub K O _ _ e)
        have y := O.mul_nonneg _ _ (O.mul_nonneg _ _ (UVRec.to_sub K O _ _ (sa m)) (t0 m)) hP.1
        refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ x y) ?_
        rw [show rT K (K.mul P0 P0) L P (m + 1) = K.mul (MonoRef.step (K.mul P P) (K.mul P0 P0) L m) (rT K (K.mul P0 P0) L P m) from rfl]
        lib_ring
    rw [rT_sq, rT_sq]
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (mul_mono K O _ _ _ _ (O.mul_nonneg _ _ (t0 i) (t0 A))
      (O.mul_nonneg _ _ (t0 n) hP.1) key key)
    lib_ring
  · -- (ii)
    intro A hA
    have hA2 : M + B ≤ A := le_canc _ _ B (Nat.le_trans hn hA)
    obtain ⟨d, hd⟩ := VQChunk.le_ex hA2
    obtain ⟨e, he⟩ := VQChunk.le_ex hA
    have z1 : O.le (rT K (K.mul P0 P0) L P A) (K.mul (pwR K P (2 * M + 3)) (pwR K (K.mul P P) B)) := by
      have x := an (M + B) d
      rw [← hd, rT_low K (K.mul P0 P0) P L (M + B) hL, show 2 * (M + B) + 3 = 2 * M + 3 + 2 * B by lib_nat, GKS.pwR_add, ← pw_sq K P B] at x
      exact x
    have z2 := lo A B
    have z3 := an n e
    rw [← he] at z3
    have z4 := O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) mu1)
      (TuranAll.pw_mono K O h1 P P0 hP.1 hPP (2 * M + 3))) hM
    have w0 := ThetaDup5.pw_nn K O (K.mul P P) a0 h1 B
    have c := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) mu1) (O.mul_nonneg _ _ (t0 A) (UVRec.to_sub K O _ _ z1))
    have d2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (t0 A) w0) (UVRec.to_sub K O _ _ z4)
    have s := UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ c d2) (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ z2) (UVRec.to_sub K O _ _ z3))
    rw [rT_sq]
    refine UVRec.of_cert K O _ _ _ s ?_
    generalize rT K (K.mul P0 P0) L P A = x
    generalize rT K (K.mul P0 P0) L P (A + B) = y
    generalize rT K (K.mul P0 P0) L P n = z
    generalize pwR K (K.mul P P) B = v
    generalize pwR K P (2 * M + 3) = u
    generalize cN K 4 = q
    lib_ring
  · -- (iii)
    intro i hi
    obtain ⟨d, hd⟩ := VQChunk.le_ex hi
    have x := UVRec.to_sub K O _ _ hB
    have y := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 d) (UVRec.to_sub K O _ _ c1)
    have z := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (i + 2)) mu1) (UVRec.to_sub K O _ _ hPP)
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ x y) z) ?_
    rw [show cN K (i + 2) = K.add K.one (cN K (i + 1)) from rfl, hd, SU2Char.cN_add K B d, show cN K (B + 1) = K.add K.one (cN K B) from rfl]
    lib_ring

include F h1 h10 hP hPP hP1 hμ hB hM hL hn in
/-- **the row n for the product of the two-slope list** -/
theorem tail_list (N : Nat) :
    O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1)))
      (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul P0 P0) L P n)) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) n)) := by
  have len : (T K (f4 K P0) L (K.mul P P) N).length = N + 1 + 2 := len_T K _ _ _ _
  have e : ∀ m, co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) m
      = TwoParent.dbl K (TwoParent.yy K (MonoRef.us K (rT K (f4 K P0) L (K.mul P P)))) (N + 2 + 1) m := fun m => by
    rw [L1Full.co_prodL K _ (N + 1) len, TwoParent.cgc_dbl K _ (N + 2) m len]
    exact TwoParent.dbl_ext K _ _ (N + 2 + 1) m (fun j hj => co_in K _ L _ N j hj)
  rw [e, e]
  exact tail_row K O F h1 h10 P0 P μ B M L n hP hPP hP1 hμ hB hM hL hn (N + 2 + 1)

end tail

/-- **constants from P0 alone** -/
theorem tail_ex (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (P0 : R) (hP0 : O.le K.zero P0)
    (hd : YMChain.Pos K O (K.add K.one (K.neg P0))) :
    ∃ μ L1 n1, YMChain.Pos K O μ ∧ ∀ P L n N, YMChain.Pos K O P → O.le P P0 → L1 ≤ L → n1 ≤ n →
      O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1)))
        (K.mul (K.mul (cN K (n + 2)) (rT K (K.mul P0 P0) L P n)) (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) n)) := by
  have hP1 : O.le P0 K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  obtain ⟨μ, hμ, eμ⟩ := HeatLowPf.pdiv K O h10 F _ (cN K 2) hd (B2Box.pos_succ K O h1 h10 1)
  have big : ∀ (x C : R), YMChain.Pos K O x → ∃ m : Nat, O.le C (K.mul (cN K m) x) := fun x C hx => by
    obtain ⟨m, hm⟩ := harch x C hx.1 hx.2
    refine ⟨m, ?_⟩
    cases O.le_total C (K.mul (cN K m) x) with
    | inl a => exact a
    | inr a => exact absurd a hm
  obtain ⟨B, hB⟩ := big μ K.one hμ
  obtain ⟨M, hM⟩ := big _ (cN K 8) hd
  have e2 : K.add μ μ = K.add K.one (K.neg P0) := by
    rw [← eμ]
    unfold cN
    ring_z
  have eP : P0 = K.add K.one (K.neg (K.add μ μ)) := by
    rw [e2]
    lib_ring
  have m1 : O.le μ K.one := by
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ hP0 hμ.1) ?_
    rw [eP]
    lib_ring
  refine ⟨μ, M + B, M + B + B, hμ, fun P L n N hP hPP hL hn => ?_⟩
  refine tail_list K O F h1 h10 P0 P μ B M L n hP hPP hP1 hμ.1 ?_ ?_ hL hn N
  · have a := UVRec.to_sub K O _ _ hB
    have b := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (B + 1)) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (O.mul_nonneg _ _ hμ.1 hμ.1))
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ a b) hμ.1) ?_
    rw [eP, show cN K (B + 1) = K.add K.one (cN K B) from rfl]
    generalize cN K B = q
    unfold cN
    ring_z
  · have i := N0Box.pw_inv K O h1 P0 hP0 hP1 (2 * M + 3)
    have w := ThetaDup5.pw_nn K O P0 hP0 h1 (2 * M + 3)
    have c := O.mul_nonneg _ _ w (UVRec.to_sub K O _ _ hM)
    have d := O.mul_nonneg _ _ w (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (M + 3)) hd.1)
    have e := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) w) (UVRec.to_sub K O _ _ m1)
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ i) c) (UVRec.nn_add K O _ _ d e)) w) ?_
    rw [show 2 * M + 3 = M + (M + 3) by lib_nat, SU2Char.cN_add K M (M + 3)]
    generalize pwR K P0 (M + (M + 3)) = v
    generalize cN K M = a
    generalize cN K (M + 3) = b
    unfold cN
    ring_z

end TwoSlopeTail

#print axioms TwoSlopeTail.rho_mono
#print axioms TwoSlopeTail.anti
#print axioms TwoSlopeTail.super
#print axioms TwoSlopeTail.lower
#print axioms TwoSlopeTail.step_sq
#print axioms TwoSlopeTail.step_lo
#print axioms TwoSlopeTail.rT_sq
#print axioms TwoSlopeTail.rT_low
#print axioms TwoSlopeTail.pw_sq
#print axioms TwoSlopeTail.tail_row
#print axioms TwoSlopeTail.tail_list
#print axioms TwoSlopeTail.tail_ex
