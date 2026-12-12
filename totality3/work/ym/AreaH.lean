/-
  ym/AreaH — T45, cycle 60 (Lad3 step 4, any compact gauge group with a Haar structure, any dimension): the area law.

  Same hypotheses as AreaG.area_G with the normalised Haar integral I in place of finite sums (plaquette fluctuations
  and χ admissible). Conclusion: −B Z₀(M) ≤ Z_W(M) ≤ B Z₀(M), B = Kχ κ^s (1+y)^s u^m, uniform in the volume.
  For SU(2) this is the strong-coupling area law, given the cited Haar integral and a weight with the stated bounds.
    aWH_bnd, Z0H_ratio    the two bounds over a Haar structure (I_bnd, I_mono)
    area_H                the area law

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.HaarPoly
import ym.AreaG

namespace AreaH

open YMChain LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Ratio Expand Approx Poly Signed
  PolyBound AreaG HaarStr HaarPoly

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : Haar K O G L)

theorem aWH_bnd (f : Nat → List G → R) (χ : List G → R) (ε Kχ : R)
    (he : O.le K.zero ε) (hK : O.le K.zero Kχ) (h1 : O.le K.zero K.one)
    (hf : ∀ i x, O.le (K.neg ε) (f i x) ∧ O.le (f i x) ε) (hχ : ∀ x, O.le (K.neg Kχ) (χ x) ∧ O.le (χ x) Kχ)
    (hfa : ∀ i, H.adm (f i)) (hχa : H.adm χ) (A : List Bool) :
    O.le (K.neg (K.mul K.one (K.mul Kχ (pwR K ε (cnt A))))) (aWH K O H f χ A) ∧
      O.le (aWH K O H f χ A) (K.mul K.one (K.mul Kχ (pwR K ε (cnt A)))) := by
  rw [K.one_mul]
  exact I_bnd K O H _ _ (H.adm_mul χ _ hχa (adm_prodW K O H f hfa 0 A))
    (fun x => bnd_mul K O _ _ _ _ hK (AreaLower.pw_nn K O ε he h1 _) (hχ x) (prodW_bnd K O f ε he h1 hf x 0 A))

theorem Z0H_ratio (f : Nat → List G → R) (c0 m κ : R) (h1 : O.le K.zero K.one)
    (hm : O.le K.zero m) (hm1 : O.le m K.one) (hκ : O.le K.zero κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i x, O.le m (K.add c0 (f i x))) (hw1 : ∀ i x, O.le (K.add c0 (f i x)) K.one)
    (hfa : ∀ i, H.adm (f i)) (M X : List Bool) (hl : M.length = X.length) :
    O.le (Z0H K O H f c0 (andB M (notB X))) (K.mul (pwR K κ (cnt (andB M X))) (Z0H K O H f c0 M)) := by
  let w : Nat → List G → R := fun i x => K.add c0 (f i x)
  have hwa : ∀ i, H.adm (w i) := fun i => H.adm_add _ _ (H.adm_const c0) (hfa i)
  have hw0 : ∀ k x, O.le K.zero (w k x) := fun k x => O.le_trans _ _ _ hm (hw k x)
  have hr := I_mono K O H (prodW K w 0 (andB M (notB X))) (fun x => K.mul (pwR K κ (cnt (andB M X))) (prodW K w 0 M x))
    (adm_prodW K O H w hwa 0 _) (H.adm_mul (fun _ => _) _ (H.adm_const _) (adm_prodW K O H w hwa 0 M)) (fun x => by
      rw [prodW_split K w x 0 M X hl]
      let P1 := prodW K w 0 (andB M (notB X)) x
      let P2 := prodW K w 0 (andB M X) x
      let k := cnt (andB M X)
      have g := prodW_ge K O w m hm h1 hm1 hw x 0 (andB M X)
      have e1 : K.mul (pwR K m k) (pwR K κ k) = K.one := by
        rw [← GKS2.pwR_mul, K.mul_comm m κ, hκm]; exact pw_one' K _
      have t := O.mul_le_mul_right _ _ _ g (O.mul_nonneg _ _ (AreaLower.pw_nn K O κ hκ h1 k)
        (prodW_nn K O w h1 hw0 x 0 (andB M (notB X))))
      -- t : m^k (κ^k P1) ≤ P2 (κ^k P1)
      rw [← K.mul_assoc, e1, K.one_mul] at t
      show O.le P1 (K.mul (pwR K κ k) (K.mul P1 P2))
      have e2 : K.mul P2 (K.mul (pwR K κ k) P1) = K.mul (pwR K κ k) (K.mul P1 P2) := by
        rw [K.mul_comm P2, K.mul_assoc]
      rw [e2] at t
      exact t)
  rw [H.I_smul _ _ (adm_prodW K O H w hwa 0 M)] at hr
  exact hr

theorem area_H (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (P : List (List Nat)) (n : List Nat)
    (f : Nat → List G → R) (χ : List G → R) (c0 m κ ε Kχ u x y : R) (Dg mA : Nat)
    (hP : ∀ i, i < P.length → (nthL P i).length = L) (hn : n.length = L)
    (hχd : depOn (n.map nzb) χ) (hfd : ∀ i, depOn (spP L P i) (f i)) (hfa : ∀ i, H.adm (f i)) (hχa : H.adm χ)
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i x, O.le m (K.add c0 (f i x))) (hw1 : ∀ i x, O.le (K.add c0 (f i x)) K.one)
    (he : O.le K.zero ε) (hf : ∀ i x, O.le (K.neg ε) (f i x) ∧ O.le (f i x) ε)
    (hK : O.le K.zero Kχ) (hχ : ∀ x, O.le (K.neg Kχ) (χ x) ∧ O.le (χ x) Kχ)
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (hdeg : ∀ p, memL p P → cnt (P.map (fun q => touch q p)) ≤ Dg)
    (hsmall : O.le (K.mul ε (pwR K κ (Dg + 1))) (K.mul u x))
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) Dg)) y)
    (hvan : ∀ A : List Bool, A.length = P.length → clS (fun q => touch q n) P A = A → cnt A < mA →
      aWH K O H f χ A = K.zero)
    (M : List Bool) (hM : M.length = P.length) :
    let B := K.mul (K.mul Kχ (pwR K κ (cnt (P.map (fun q => touch q n)))))
      (K.mul (pwR K (K.add K.one y) (cnt (P.map (fun q => touch q n)))) (pwR K u mA))
    O.le (K.neg (K.mul B (Z0H K O H f c0 M))) (ZWH K O H f χ c0 M) ∧
      O.le (ZWH K O H f χ c0 M) (K.mul B (Z0H K O H f c0 M)) := by
  intro B
  let σ : List Nat → Bool := fun q => touch q n
  let N := P.length
  let s := cnt (P.map σ)
  have hmem := ChangeVar2D.mem_bools_len N
  let gL := K.one
  have hg1 : O.le K.one gL := O.le_refl _
  have hg0 : O.le K.zero gL := h1
  have hgne : gL ≠ K.zero := h10
  have hκ : O.le K.zero κ := O.le_trans _ _ _ h1 hκ1
  have Z0nn : ∀ Q : List Bool, O.le K.zero (Z0H K O H f c0 Q) := fun Q =>
    H.I_pos _ (adm_prodW K O H _ (fun i => H.adm_add _ _ (H.adm_const c0) (hfa i)) 0 Q)
      (fun x' => prodW_nn K O (fun i x => K.add c0 (f i x)) h1 (fun i x => O.le_trans _ _ _ hm (hw i x)) x' 0 Q)
  let Z := Z0H K O H f c0 M
  -- per-polymer bound
  let bA : List Bool → R := fun A => if clS σ P A = A then
    K.mul (K.mul gL (K.mul Kχ (pwR K κ s))) (K.mul (pwR K u mA) (K.mul (pwR K x (cnt A)) Z)) else K.zero
  have term_b : ∀ A, A.length = N →
      O.le (K.neg (bA A)) (if clS σ P A = A ∧ andB A M = A then
          K.mul (K.mul (pwR K c0 (cnt (andB (andB M (Xm n P A)) (notB A)))) (aWH K O H f χ A))
            (Z0H K O H f c0 (andB M (notB (Xm n P A)))) else K.zero) ∧
        O.le (if clS σ P A = A ∧ andB A M = A then
          K.mul (K.mul (pwR K c0 (cnt (andB (andB M (Xm n P A)) (notB A)))) (aWH K O H f χ A))
            (Z0H K O H f c0 (andB M (notB (Xm n P A)))) else K.zero) (bA A) := by
    intro A hA
    have bnn : O.le K.zero (bA A) := by
      show O.le K.zero (if _ then _ else _)
      by_cases c : clS σ P A = A
      · rw [ip c]
        exact O.mul_nonneg _ _ (O.mul_nonneg _ _ hg0 (O.mul_nonneg _ _ hK (AreaLower.pw_nn K O κ hκ h1 _)))
          (O.mul_nonneg _ _ (AreaLower.pw_nn K O u hu0 h1 _) (O.mul_nonneg _ _ (AreaLower.pw_nn K O x hx h1 _) (Z0nn M)))
      · rw [ineg c]; exact O.le_refl _
    have zero_ok : O.le (K.neg (bA A)) K.zero ∧ O.le K.zero (bA A) := ⟨by
      have := neg_le_neg K O _ _ bnn
      have e : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
      rw [e] at this; exact this, bnn⟩
    by_cases cA : clS σ P A = A ∧ andB A M = A
    · rw [ip cA]
      by_cases small : cnt A < mA
      · rw [hvan A hA cA.1 small, DetChain.mul_zero, DetChain.zero_mul']; exact zero_ok
      · have hmA : mA ≤ cnt A := Nat.le_of_not_lt small
        -- factors
        let k := cnt A
        let p := cnt (andB (andB M (Xm n P A)) (notB A))
        have cp : O.le (K.neg K.one) (pwR K c0 p) ∧ O.le (pwR K c0 p) K.one := ⟨O.le_trans _ _ _ (by
            have := neg_le_neg K O _ _ h1
            have e : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
            rw [e] at this; exact this) (AreaLower.pw_nn K O c0 hc0 h1 p), Tail.pw_le_one K O h1 c0 hc0 hc1 p⟩
        have aB := aWH_bnd K O H f χ ε Kχ he hK h1 hf hχ hfa hχa A
        have hXl : M.length = (Xm n P A).length := hM.trans (len_Xm n P A hA).symm
        have zr := Z0H_ratio K O H f c0 m κ h1 hm hm1 hκ hκm hw hw1 hfa M (Xm n P A) hXl
        -- κ^{|M∩X|} ≤ κ^{s + (Dg+1) k}
        have hcX : cnt (andB M (Xm n P A)) ≤ s + (Dg + 1) * k := by
          refine Nat.le_trans (leB_cnt _ _ (andB_le_r M _ hXl)) (Nat.le_trans (cnt_Xm n P A Dg hdeg) (Nat.le_of_eq ?_))
          show cnt A + s + Dg * cnt A = s + (Dg + 1) * cnt A
          rw [Nat.succ_mul, Nat.add_comm (cnt A) s, Nat.add_assoc, Nat.add_comm (cnt A)]
        obtain ⟨j, hj⟩ := Nat.le.dest hcX
        have kp : O.le (pwR K κ (cnt (andB M (Xm n P A)))) (pwR K κ (s + (Dg + 1) * k)) := by
          rw [← hj]; exact pw_mono K O h1 κ hκ1 _ j
        have z' : O.le (Z0H K O H f c0 (andB M (notB (Xm n P A)))) (K.mul (pwR K κ (s + (Dg + 1) * k)) Z) :=
          O.le_trans _ _ _ zr (O.mul_le_mul_right _ _ _ kp (Z0nn M))
        have zb : O.le (K.neg (K.mul (pwR K κ (s + (Dg + 1) * k)) Z)) (Z0H K O H f c0 (andB M (notB (Xm n P A)))) ∧
            O.le (Z0H K O H f c0 (andB M (notB (Xm n P A)))) (K.mul (pwR K κ (s + (Dg + 1) * k)) Z) :=
          ⟨O.le_trans _ _ _ (by
            have := neg_le_neg K O _ _ (O.mul_nonneg _ _ (AreaLower.pw_nn K O κ hκ h1 (s + (Dg + 1) * k)) (Z0nn M))
            have e : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
            rw [e] at this; exact this) (Z0nn _), z'⟩
        have b1 := bnd_mul K O _ _ _ _ h1 (O.mul_nonneg _ _ hg0 (O.mul_nonneg _ _ hK (AreaLower.pw_nn K O ε he h1 _))) cp aB
        rw [K.one_mul] at b1
        have b2 := bnd_mul K O _ _ _ _ (O.mul_nonneg _ _ hg0 (O.mul_nonneg _ _ hK (AreaLower.pw_nn K O ε he h1 _)))
          (O.mul_nonneg _ _ (AreaLower.pw_nn K O κ hκ h1 _) (Z0nn M)) b1 zb
        -- compare the bound with bA A
        have hb : O.le (K.mul (K.mul gL (K.mul Kχ (pwR K ε k))) (K.mul (pwR K κ (s + (Dg + 1) * k)) Z)) (bA A) := by
          show O.le _ (if clS σ P A = A then _ else _)
          rw [ip cA.1]
          -- ε^k κ^{s+(Dg+1)k} = κ^s (ε κ^{Dg+1})^k ≤ κ^s (u x)^k ≤ κ^s u^m x^k
          have e1 : K.mul (pwR K ε k) (pwR K κ (s + (Dg + 1) * k))
              = K.mul (pwR K κ s) (pwR K (K.mul ε (pwR K κ (Dg + 1))) k) := by
            rw [GKS.pwR_add, pw_exp_mul K κ (Dg + 1) k, GKS2.pwR_mul, ← K.mul_assoc, K.mul_comm (pwR K ε k) (pwR K κ s),
              K.mul_assoc]
          have t1 : O.le (pwR K (K.mul ε (pwR K κ (Dg + 1))) k) (K.mul (pwR K u mA) (pwR K x k)) :=
            O.le_trans _ _ _ (pw_base_mono K O h1 _ _ (O.mul_nonneg _ _ he (AreaLower.pw_nn K O κ hκ h1 _)) hsmall k)
              (Tail.pw_tail K O h1 u x hu0 hu1 hx mA k hmA)
          have lc : ∀ q e W : R, K.mul q (K.mul e W) = K.mul e (K.mul q W) := fun q e W => by
            rw [← K.mul_assoc, K.mul_comm q e, K.mul_assoc]
          have lhs : K.mul (K.mul gL (K.mul Kχ (pwR K ε k))) (K.mul (pwR K κ (s + (Dg + 1) * k)) Z)
              = K.mul (K.mul gL (K.mul Kχ (pwR K κ s))) (K.mul (pwR K (K.mul ε (pwR K κ (Dg + 1))) k) Z) := by
            rw [GKS.pwR_add, pw_exp_mul K κ (Dg + 1) k, GKS2.pwR_mul]
            rw [K.mul_assoc gL, K.mul_assoc Kχ, K.mul_assoc (pwR K κ s), K.mul_assoc gL, K.mul_assoc Kχ,
              K.mul_assoc (pwR K ε k), lc (pwR K κ s) (pwR K ε k)]
          rw [lhs, K.mul_comm (K.mul gL (K.mul Kχ (pwR K κ s))) (K.mul (pwR K (K.mul ε (pwR K κ (Dg + 1))) k) Z),
            K.mul_comm (K.mul gL (K.mul Kχ (pwR K κ s))) (K.mul (pwR K u mA) (K.mul (pwR K x k) Z))]
          refine O.mul_le_mul_right _ _ _ ?_ (O.mul_nonneg _ _ hg0 (O.mul_nonneg _ _ hK (AreaLower.pw_nn K O κ hκ h1 _)))
          rw [← K.mul_assoc]
          exact O.mul_le_mul_right _ _ _ t1 (Z0nn M)
        exact ⟨O.le_trans _ _ _ (neg_le_neg K O _ _ hb) b2.1, O.le_trans _ _ _ b2.2 hb⟩
    · rw [ineg cA]; exact zero_ok
  -- sum
  have cid : K.mul gL (ZWH K O H f χ c0 M) = _ := (K.one_mul _).trans (cluster_id_H K O H f χ c0 P n hP hn hχd hfd hfa hχa M hM)
  have bs := bnd_sum K O _ bA (bools N) (fun A hA => term_b A (hmem A hA))
  rw [← cid] at bs
  -- Σ bA = gL Kχ κ^s u^m Z · D(x) ≤ gL · B · Z
  have sb : O.le (sumK K bA (bools N)) (K.mul gL (K.mul B Z)) := by
    have d := D_bound K O h1 x y hx hy P Dg (fun v hv => hdeg _ (GPerm.memL_nthL P v hv)) hxy N σ (AreaUpper.tr N)
      (AreaUpper.len_tr _) (by rw [AreaUpper.cnt_tr]; exact Nat.le_refl _)
    have etr' : andB (AreaUpper.tr N) (P.map σ) = P.map σ := by
      have := AreaUpper.andB_tr' (P.map σ); rw [len_map] at this; exact this
    rw [etr'] at d
    have eD : sumK K bA (bools N) = K.mul (K.mul (K.mul gL (K.mul Kχ (pwR K κ s))) (K.mul (pwR K u mA) Z)) (D K x σ P (AreaUpper.tr N)) := by
      show _ = K.mul _ (sumK K _ (bools N))
      rw [mul_sumK]
      refine sumK_ext_mem K _ _ (bools N) (fun A hA => ?_)
      have hAl := hmem A hA
      have etr : andB A (AreaUpper.tr N) = A := by rw [← hAl]; exact AreaUpper.andB_tr A
      show (if clS σ P A = A then _ else _) = K.mul _ (if andB A (AreaUpper.tr N) = A ∧ clS σ P A = A then _ else _)
      by_cases c : clS σ P A = A
      · rw [ip c, ip ⟨etr, c⟩]
        rw [K.mul_assoc (K.mul gL (K.mul Kχ (pwR K κ s))) (K.mul (pwR K u mA) Z), K.mul_assoc (pwR K u mA) Z,
          K.mul_comm Z (pwR K x (cnt A))]
      · rw [ineg c, ineg (fun h => c h.2), DetChain.mul_zero]
    rw [eD]
    have hC : O.le K.zero (K.mul (K.mul gL (K.mul Kχ (pwR K κ s))) (K.mul (pwR K u mA) Z)) :=
      O.mul_nonneg _ _ (O.mul_nonneg _ _ hg0 (O.mul_nonneg _ _ hK (AreaLower.pw_nn K O κ hκ h1 s)))
        (O.mul_nonneg _ _ (AreaLower.pw_nn K O u hu0 h1 mA) (Z0nn M))
    have := O.mul_le_mul_right _ _ _ d hC
    rw [K.mul_comm (D K x σ P (AreaUpper.tr N)), K.mul_comm (pwR K (K.add K.one y) s)] at this
    have r5 : ∀ a b c z e : R, K.mul (K.mul (K.mul a b) (K.mul c z)) e = K.mul a (K.mul (K.mul b (K.mul e c)) z) :=
      fun a b c z e => by
        rw [K.mul_assoc (K.mul a b), K.mul_assoc a, K.mul_assoc b (K.mul e c) z, K.mul_assoc e c z, K.mul_comm e (K.mul c z)]
    refine O.le_trans _ _ _ this ?_
    rw [r5]
    exact O.le_refl _
  -- cancel |G|^L
  have up : O.le (K.mul (ZWH K O H f χ c0 M) gL) (K.mul (K.mul B Z) gL) := by
    rw [K.mul_comm _ gL, K.mul_comm _ gL]; exact O.le_trans _ _ _ bs.2 sb
  have lo : O.le (K.mul (K.neg (K.mul B Z)) gL) (K.mul (ZWH K O H f χ c0 M) gL) := by
    rw [K.mul_comm _ gL, K.mul_comm _ gL, K.mul_comm gL (K.neg _), neg_mul', K.mul_comm (K.mul B Z)]
    exact O.le_trans _ _ _ (neg_le_neg K O _ _ sb) bs.1
  exact ⟨O.pos_cancel _ _ _ hg0 hgne lo, O.pos_cancel _ _ _ hg0 hgne up⟩



end AreaH

#print axioms AreaH.aWH_bnd
#print axioms AreaH.Z0H_ratio
#print axioms AreaH.area_H
