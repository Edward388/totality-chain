/-
  ym/AreaG — T45, cycle 51 (Lad2, any finite gauge group, any dimension): the area law, uniform in the volume,
  given that small polymers have zero weight.

  Hypotheses (all local):
    weights     m ≤ c₀ + f_i ≤ 1, 0 ≤ c₀ ≤ 1, κ m = 1, 1 ≤ κ;  −ε ≤ f_i ≤ ε;  −Kχ ≤ χ ≤ Kχ
    degree      every plaquette touches at most Dg plaquettes (itself included)
    smallness   ε κ^{Dg+1} ≤ u x,  x (1 + y)^Dg ≤ y,  0 ≤ u ≤ 1
    vanishing   aW(A) = 0 for every loop-connected A with |A| < m    (next cycle: from the single-cover rule)
  Then, with s = number of plaquettes touching the loop,
    area_G      −B · Z0(M) ≤ Z_W(M) ≤ B · Z0(M),   B = Kχ κ^s (1 + y)^s u^m,
  i.e. |⟨W⟩| ≤ Kχ (κ(1+y))^s u^Area — the area law (confinement) for any finite gauge group at small β.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.PolyBound
import ym.Reach

namespace AreaG

open YMChain LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Ratio Expand Approx Poly Signed
  PolyBound

variable {R : Type} (K : DetChain.CRing R) {G : Type}

theorem andB_le_r : ∀ (M X : List Bool), M.length = X.length → leB (andB M X) X
  | [], [], _ => trivial
  | [], _ :: _, h => absurd h Nat.noConfusion
  | _ :: _, [], h => absurd h Nat.noConfusion
  | m :: M, x :: X, h => ⟨fun e => by cases m <;> cases x <;> first | rfl | exact absurd e (by decide),
      andB_le_r M X (Nat.succ.inj h)⟩

theorem pw_exp_mul (z : R) (a : Nat) : ∀ k, pwR K z (a * k) = pwR K (pwR K z a) k
  | 0 => rfl
  | k + 1 => by
    show pwR K z (a * k + a) = K.mul (pwR K (pwR K z a) k) (pwR K z a)
    rw [GKS.pwR_add, pw_exp_mul z a k]

theorem natR_ge_one (O : ORing K) (h1 : O.le K.zero K.one) : ∀ n, 1 ≤ n → O.le K.one (natR K n)
  | 0, h => absurd h (by decide)
  | 1, _ => by show O.le K.one (K.add K.zero K.one); rw [K.zero_add]; exact O.le_refl _
  | n + 2, _ => by
    have ih := natR_ge_one O h1 (n + 1) (Nat.succ_le_succ (Nat.zero_le _))
    have := O.add_le_add _ _ _ _ ih h1
    rw [DetChain.add_zero'] at this
    exact this

theorem pwN_ge_one (O : ORing K) (h1 : O.le K.zero K.one) (z : R) (hz : O.le K.one z) : ∀ L, O.le K.one (pwN K z L)
  | 0 => O.le_refl _
  | L + 1 => GPerm.one_le_mul K O z _ hz (pwN_ge_one O h1 z hz L) h1

variable (O : ORing K)

theorem pw_base_mono (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (hab : O.le a b) :
    ∀ k, O.le (pwR K a k) (pwR K b k)
  | 0 => O.le_refl _
  | k + 1 => Gap.mul_le_mul4 K O _ _ _ _ (AreaLower.pw_nn K O a ha h1 k) ha (O.le_trans _ _ _ ha hab)
      (pw_base_mono h1 a b ha hab k) hab

/-- **Area law for a finite gauge group** (two-sided, uniform in the volume). -/
theorem area_G (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (els : List G) (hels : 1 ≤ els.length) (L : Nat) (P : List (List Nat)) (n : List Nat)
    (f : Nat → List G → R) (χ : List G → R) (c0 m κ ε Kχ u x y : R) (Dg mA : Nat)
    (hP : ∀ i, i < P.length → (nthL P i).length = L) (hn : n.length = L)
    (hχd : depOn (n.map nzb) χ) (hfd : ∀ i, depOn (spP L P i) (f i))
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
      aW K els L f χ A = K.zero)
    (M : List Bool) (hM : M.length = P.length) :
    let B := K.mul (K.mul Kχ (pwR K κ (cnt (P.map (fun q => touch q n)))))
      (K.mul (pwR K (K.add K.one y) (cnt (P.map (fun q => touch q n)))) (pwR K u mA))
    O.le (K.neg (K.mul B (Z0 K els L f c0 M))) (ZW K els L f χ c0 M) ∧
      O.le (ZW K els L f χ c0 M) (K.mul B (Z0 K els L f c0 M)) := by
  intro B
  let σ : List Nat → Bool := fun q => touch q n
  let N := P.length
  let s := cnt (P.map σ)
  have hmem := ChangeVar2D.mem_bools_len N
  let gL := pwN K (natR K els.length) L
  have hg1 : O.le K.one gL := pwN_ge_one K O h1 _ (natR_ge_one K O h1 _ hels) L
  have hg0 : O.le K.zero gL := O.le_trans _ _ _ h1 hg1
  have hgne : gL ≠ K.zero := fun hz => by rw [hz] at hg1; exact h10 (O.le_antisymm _ _ hg1 h1)
  have hκ : O.le K.zero κ := O.le_trans _ _ _ h1 hκ1
  have Z0nn : ∀ Q : List Bool, O.le K.zero (Z0 K els L f c0 Q) := fun Q => by
    have h := MaskSum.sumK_le K O (fun _ => K.zero) (fun x' => prodW K (fun i x => K.add c0 (f i x)) 0 Q x') (cfgs els L)
      (fun x' _ => prodW_nn K O (fun i x => K.add c0 (f i x)) h1 (fun i x => O.le_trans _ _ _ hm (hw i x)) x' 0 Q)
    rw [sum_zero] at h
    exact h
  let Z := Z0 K els L f c0 M
  -- per-polymer bound
  let bA : List Bool → R := fun A => if clS σ P A = A then
    K.mul (K.mul gL (K.mul Kχ (pwR K κ s))) (K.mul (pwR K u mA) (K.mul (pwR K x (cnt A)) Z)) else K.zero
  have term_b : ∀ A, A.length = N →
      O.le (K.neg (bA A)) (if clS σ P A = A ∧ andB A M = A then
          K.mul (K.mul (pwR K c0 (cnt (andB (andB M (Xm n P A)) (notB A)))) (aW K els L f χ A))
            (Z0 K els L f c0 (andB M (notB (Xm n P A)))) else K.zero) ∧
        O.le (if clS σ P A = A ∧ andB A M = A then
          K.mul (K.mul (pwR K c0 (cnt (andB (andB M (Xm n P A)) (notB A)))) (aW K els L f χ A))
            (Z0 K els L f c0 (andB M (notB (Xm n P A)))) else K.zero) (bA A) := by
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
        have aB := aW_bnd K O els L f χ ε Kχ he hK h1 hf hχ A
        have hXl : M.length = (Xm n P A).length := hM.trans (len_Xm n P A hA).symm
        have zr := Z0_ratio K O els L f c0 m κ h1 hm hm1 hκ hκm hw hw1 M (Xm n P A) hXl
        -- κ^{|M∩X|} ≤ κ^{s + (Dg+1) k}
        have hcX : cnt (andB M (Xm n P A)) ≤ s + (Dg + 1) * k := by
          refine Nat.le_trans (leB_cnt _ _ (andB_le_r M _ hXl)) (Nat.le_trans (cnt_Xm n P A Dg hdeg) (Nat.le_of_eq ?_))
          show cnt A + s + Dg * cnt A = s + (Dg + 1) * cnt A
          rw [Nat.succ_mul, Nat.add_comm (cnt A) s, Nat.add_assoc, Nat.add_comm (cnt A)]
        obtain ⟨j, hj⟩ := Nat.le.dest hcX
        have kp : O.le (pwR K κ (cnt (andB M (Xm n P A)))) (pwR K κ (s + (Dg + 1) * k)) := by
          rw [← hj]; exact pw_mono K O h1 κ hκ1 _ j
        have z' : O.le (Z0 K els L f c0 (andB M (notB (Xm n P A)))) (K.mul (pwR K κ (s + (Dg + 1) * k)) Z) :=
          O.le_trans _ _ _ zr (O.mul_le_mul_right _ _ _ kp (Z0nn M))
        have zb : O.le (K.neg (K.mul (pwR K κ (s + (Dg + 1) * k)) Z)) (Z0 K els L f c0 (andB M (notB (Xm n P A)))) ∧
            O.le (Z0 K els L f c0 (andB M (notB (Xm n P A)))) (K.mul (pwR K κ (s + (Dg + 1) * k)) Z) :=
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
  have cid := cluster_id K els L P n f χ c0 hP hn hχd hfd M hM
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
  have up : O.le (K.mul (ZW K els L f χ c0 M) gL) (K.mul (K.mul B Z) gL) := by
    rw [K.mul_comm _ gL, K.mul_comm _ gL]; exact O.le_trans _ _ _ bs.2 sb
  have lo : O.le (K.mul (K.neg (K.mul B Z)) gL) (K.mul (ZW K els L f χ c0 M) gL) := by
    rw [K.mul_comm _ gL, K.mul_comm _ gL, K.mul_comm gL (K.neg _), neg_mul', K.mul_comm (K.mul B Z)]
    exact O.le_trans _ _ _ (neg_le_neg K O _ _ sb) bs.1
  exact ⟨O.pos_cancel _ _ _ hg0 hgne lo, O.pos_cancel _ _ _ hg0 hgne up⟩

end AreaG

#print axioms AreaG.area_G
