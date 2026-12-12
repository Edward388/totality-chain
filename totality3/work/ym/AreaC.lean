/-
  ym/AreaC — T45C-g1 step 4: the strong-coupling area law of ym/AreaH over a certified Haar structure (ym/HaarSOS),
  so that it applies to the Haar integral of every gauge group of T45C (positivity on sums of squares modulo the ideal).
  The pointwise bounds of AreaH are replaced by certified ones:
    cert_prodW_bnd   |f_i| ≤ ε certified  ⇒  ε^{|A|} ∓ Π_A f certified
    aWC_bnd          −Kχ ε^{|A|} ≤ aW(A) ≤ Kχ ε^{|A|}
    Z0C_nn, Z0C_ratio   Z₀ ≥ 0 and Z₀(M ∖ X) ≤ κ^{|M ∩ X|} Z₀(M)   (from certified w_i − m, κ m = 1)
    area_C           the area law −B Z₀(M) ≤ Z_W(M) ≤ B Z₀(M), uniform in the volume
  Lean 4 core only, no axioms.
-/
import ym.HaarPolyC
import ym.ProdSOS
import ym.AreaH

namespace AreaC

open YMChain LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Ratio Expand Approx Poly Signed
  PolyBound AreaG HaarSOS HaarPolyC ProdSOS

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarC K O G L)

theorem two_nn : O.le K.zero (K.add K.one K.one) := by
  have := O.add_le_add _ _ _ _ (zero_le_one K O) (zero_le_one K O)
  rw [K.zero_add] at this; exact this

/-- **certified bounds of a product of fluctuations** -/
theorem cert_prodW_bnd (f : Nat → List G → R) (ε : R) (he : O.le K.zero ε)
    (hf1 : ∀ i, H.Cert (fun c => K.add ε (K.neg (f i c)))) (hf2 : ∀ i, H.Cert (fun c => K.add ε (f i c))) :
    ∀ (k : Nat) (A : List Bool),
      H.Cert (fun c => K.add (pwR K ε (cnt A)) (K.neg (prodW K f k A c))) ∧
        H.Cert (fun c => K.add (pwR K ε (cnt A)) (prodW K f k A c))
  | _, [] => ⟨H.cert_ext (fun _ => K.zero) _ (fun _ => by
        show K.zero = K.add K.one (K.neg K.one)
        lib_ring) (H.cert_const K.zero (O.le_refl _)),
      H.cert_const (K.add K.one K.one) (two_nn K O)⟩
  | k, true :: A => by
    obtain ⟨i1, i2⟩ := cert_prodW_bnd f ε he hf1 hf2 (k + 1) A
    have m := cert_bnd_mul K O H (fun _ => ε) (f k) (fun c => pwR K ε (cnt A)) (prodW K f (k + 1) A) (hf1 k) (hf2 k) i1 i2
    constructor
    · refine H.cert_ext _ _ (fun c => ?_) m.1
      show K.add (K.mul ε (pwR K ε (cnt A))) (K.neg (K.mul (f k c) (prodW K f (k + 1) A c))) =
        K.add (K.mul (pwR K ε (cnt A)) ε) (K.neg (K.mul (f k c) (prodW K f (k + 1) A c)))
      rw [K.mul_comm ε]
    · refine H.cert_ext _ _ (fun c => ?_) m.2
      show K.add (K.mul ε (pwR K ε (cnt A))) (K.mul (f k c) (prodW K f (k + 1) A c)) =
        K.add (K.mul (pwR K ε (cnt A)) ε) (K.mul (f k c) (prodW K f (k + 1) A c))
      rw [K.mul_comm ε]
  | k, false :: A => by
    obtain ⟨i1, i2⟩ := cert_prodW_bnd f ε he hf1 hf2 (k + 1) A
    constructor
    · refine H.cert_ext _ _ (fun c => ?_) i1
      show K.add (pwR K ε (cnt A)) (K.neg (prodW K f (k + 1) A c)) =
        K.add (pwR K ε (cnt A)) (K.neg (K.mul K.one (prodW K f (k + 1) A c)))
      rw [K.one_mul]
    · refine H.cert_ext _ _ (fun c => ?_) i2
      show K.add (pwR K ε (cnt A)) (prodW K f (k + 1) A c) =
        K.add (pwR K ε (cnt A)) (K.mul K.one (prodW K f (k + 1) A c))
      rw [K.one_mul]

/-- **the polymer activity bound** over a certified Haar structure -/
theorem aWC_bnd (f : Nat → List G → R) (χ : List G → R) (ε Kχ : R) (he : O.le K.zero ε)
    (hf1 : ∀ i, H.Cert (fun c => K.add ε (K.neg (f i c)))) (hf2 : ∀ i, H.Cert (fun c => K.add ε (f i c)))
    (hχ1 : H.Cert (fun c => K.add Kχ (K.neg (χ c)))) (hχ2 : H.Cert (fun c => K.add Kχ (χ c)))
    (hfa : ∀ i, H.adm (f i)) (hχa : H.adm χ) (A : List Bool) :
    O.le (K.neg (K.mul Kχ (pwR K ε (cnt A)))) (aWH K O H f χ A) ∧
      O.le (aWH K O H f χ A) (K.mul Kχ (pwR K ε (cnt A))) := by
  obtain ⟨p1, p2⟩ := cert_prodW_bnd K O H f ε he hf1 hf2 0 A
  have m := cert_bnd_mul K O H (fun _ => Kχ) χ (fun _ => pwR K ε (cnt A)) (prodW K f 0 A) hχ1 hχ2 p1 p2
  refine I_bndC K O H _ _ (H.adm_mul χ _ hχa (adm_prodW K O H f hfa 0 A)) (H.cert_ext _ _ (fun c => ?_) m.2) m.1
  show K.add (K.mul Kχ (pwR K ε (cnt A))) (K.mul (χ c) (prodW K f 0 A c)) =
    K.add (K.mul (χ c) (prodW K f 0 A c)) (K.neg (K.neg (K.mul Kχ (pwR K ε (cnt A)))))
  generalize K.mul Kχ (pwR K ε (cnt A)) = a; generalize K.mul (χ c) (prodW K f 0 A c) = b
  lib_ring

/-- Z₀ ≥ 0 -/
theorem Z0C_nn (f : Nat → List G → R) (c0 m : R) (hm : O.le K.zero m)
    (hw : ∀ i, H.Cert (fun c => K.add (K.add c0 (f i c)) (K.neg m))) (hfa : ∀ i, H.adm (f i)) (Q : List Bool) :
    O.le K.zero (Z0H K O H f c0 Q) :=
  H.I_pos _ (adm_prodW K O H _ (fun i => H.adm_add _ _ (H.adm_const c0) (hfa i)) 0 Q)
    (cert_prodW K O H _ (fun i => cert_of_sub K O H _ m hm (hw i)) 0 Q)

/-- **the volume ratio** over a certified Haar structure -/
theorem Z0C_ratio (f : Nat → List G → R) (c0 m κ : R) (hm : O.le K.zero m) (hκ : O.le K.zero κ)
    (hκm : K.mul κ m = K.one)
    (hw : ∀ i, H.Cert (fun c => K.add (K.add c0 (f i c)) (K.neg m))) (hfa : ∀ i, H.adm (f i))
    (M X : List Bool) (hl : M.length = X.length) :
    O.le (Z0H K O H f c0 (andB M (notB X))) (K.mul (pwR K κ (cnt (andB M X))) (Z0H K O H f c0 M)) := by
  let w : Nat → List G → R := fun i x => K.add c0 (f i x)
  have hwa : ∀ i, H.adm (w i) := fun i => H.adm_add _ _ (H.adm_const c0) (hfa i)
  have hwc : ∀ i, H.Cert (w i) := fun i => cert_of_sub K O H _ m hm (hw i)
  let k := cnt (andB M X)
  have e1 : K.mul (pwR K m k) (pwR K κ k) = K.one := by
    rw [← GKS2.pwR_mul, K.mul_comm m κ, hκm]; exact pw_one' K _
  have C := H.cert_mul _ _ (H.cert_const (pwR K κ k) (AreaLower.pw_nn K O κ hκ (zero_le_one K O) k))
    (H.cert_mul _ _ (cert_prodW K O H w hwc 0 (andB M (notB X))) (cert_prodW_ge K O H w m hm hw 0 (andB M X)))
  have hC : H.Cert (fun c => K.add (K.mul (pwR K κ k) (prodW K w 0 M c)) (K.neg (prodW K w 0 (andB M (notB X)) c))) :=
    H.cert_ext _ _ (fun c => by
      show K.mul (pwR K κ k) (K.mul (prodW K w 0 (andB M (notB X)) c)
          (K.add (prodW K w 0 (andB M X) c) (K.neg (pwR K m k)))) =
        K.add (K.mul (pwR K κ k) (prodW K w 0 M c)) (K.neg (prodW K w 0 (andB M (notB X)) c))
      rw [prodW_split K w c 0 M X hl]
      generalize prodW K w 0 (andB M (notB X)) c = P1; generalize prodW K w 0 (andB M X) c = P2
      have t : K.mul (pwR K κ k) (K.mul P1 (K.add P2 (K.neg (pwR K m k)))) =
          K.add (K.mul (pwR K κ k) (K.mul P1 P2)) (K.neg (K.mul (K.mul (pwR K m k) (pwR K κ k)) P1)) := by
        generalize pwR K κ k = a; generalize pwR K m k = b
        lib_ring
      rw [t, e1, K.one_mul]) C
  have hr := I_monoC K O H (prodW K w 0 (andB M (notB X))) (fun x => K.mul (pwR K κ k) (prodW K w 0 M x))
    (adm_prodW K O H w hwa 0 _) (H.adm_mul (fun _ => _) _ (H.adm_const _) (adm_prodW K O H w hwa 0 M)) hC
  rw [H.I_smul _ _ (adm_prodW K O H w hwa 0 M)] at hr
  exact hr

/-- **the strong-coupling area law over a certified Haar structure** (AreaH.area_H with certified bounds) -/
theorem area_C (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (P : List (List Nat)) (n : List Nat)
    (f : Nat → List G → R) (χ : List G → R) (c0 m κ ε Kχ u x y : R) (Dg mA : Nat)
    (hP : ∀ i, i < P.length → (nthL P i).length = L) (hn : n.length = L)
    (hχd : depOn (n.map nzb) χ) (hfd : ∀ i, depOn (spP L P i) (f i)) (hfa : ∀ i, H.adm (f i)) (hχa : H.adm χ)
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i, H.Cert (fun c => K.add (K.add c0 (f i c)) (K.neg m)))
    (he : O.le K.zero ε) (hf1 : ∀ i, H.Cert (fun c => K.add ε (K.neg (f i c)))) (hf2 : ∀ i, H.Cert (fun c => K.add ε (f i c)))
    (hK : O.le K.zero Kχ) (hχ1 : H.Cert (fun c => K.add Kχ (K.neg (χ c)))) (hχ2 : H.Cert (fun c => K.add Kχ (χ c)))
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
  have Z0nn : ∀ Q : List Bool, O.le K.zero (Z0H K O H f c0 Q) := fun Q => Z0C_nn K O H f c0 m hm hw hfa Q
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
        have aB := aWC_bnd K O H f χ ε Kχ he hf1 hf2 hχ1 hχ2 hfa hχa A
        rw [← K.one_mul (K.mul Kχ (pwR K ε (cnt A)))] at aB
        have hXl : M.length = (Xm n P A).length := hM.trans (len_Xm n P A hA).symm
        have zr := Z0C_ratio K O H f c0 m κ hm hκ hκm hw hfa M (Xm n P A) hXl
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

end AreaC

#print axioms AreaC.two_nn
#print axioms AreaC.cert_prodW_bnd
#print axioms AreaC.aWC_bnd
#print axioms AreaC.Z0C_nn
#print axioms AreaC.Z0C_ratio
#print axioms AreaC.area_C
