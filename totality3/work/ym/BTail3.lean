/-
  ym/BTail3 — T45, G56e-4b4c (4)(5): generic tools for the far tail of the telescoping sum.
      binLow : 1 + nτ + C(n,2)τ² + C(n,3)τ³ ≤ (1 + τ)ⁿ                         (τ ≥ 0)
      b3_six : 6·C(n+2,3) = (n+2)(n+1)n
      geoQ   : (1−ρ)³·Σ_{k<m} (k² + 3k + 2)ρᵏ + ρᵐ·R(m) = 2,  R(m) ≥ 0       (so (1−ρ)³Σ ≤ 2 for 0 ≤ ρ ≤ 1)
      final  : 3510·u·ω·Σ ≤ 81  from  D³Σ ≤ 2,  τ ≤ D(1+τ),  1 + τ ≤ 3uτ,  ω·(105u³)⁴ ≤ 768⁴,  15 ≤ 2u.
  Lean 4 core only, no axioms.
-/
import ym.GTail
import ym.BDom
import ym.SU2CharExp

namespace BTail3

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## small order lemmas -/

theorem le_add_nn (a b c : R) (h : K.add a b = c) (hb : O.le K.zero b) : O.le a c := by
  have s := O.add_le_add _ _ _ _ (O.le_refl a) hb
  rw [h, DetChain.add_zero'] at s
  exact s

theorem mulMono (a b c d : R) (hc : O.le K.zero c) (hab : O.le a b) (hb : O.le K.zero b) (hcd : O.le c d) :
    O.le (K.mul a c) (K.mul b d) :=
  O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ hab hc) (N0CellC.mul_le_l K O _ _ b hb hcd)

theorem negLe (a b : R) (h : O.le a b) : O.le (K.neg b) (K.neg a) := by
  apply DiagCIg.le_of_sub K O
  refine BDom.nn_of_eq K O _ _ ?_ (BDom.subNN K O _ _ h)
  lib_ring

theorem pwMono (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (hab : O.le a b) :
    ∀ n, O.le (pwR K a n) (pwR K b n)
  | 0 => O.le_refl _
  | n + 1 => mulMono K O _ _ _ _ ha (pwMono h1 a b ha hab n) (BDom.pwN K O h1 b (O.le_trans _ _ _ ha hab) n) hab

theorem posPw (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a : R) (ha : YMChain.Pos K O a) :
    ∀ n, YMChain.Pos K O (pwR K a n)
  | 0 => ⟨h1, h10⟩
  | n + 1 => BDom.posM K O _ _ (posPw h1 h10 a ha n) ha

/-! ## sums -/

theorem sumNN (f : Nat → R) (h : ∀ k, O.le K.zero (f k)) : ∀ n, O.le K.zero (QBinom.sumN K f n)
  | 0 => O.le_refl _
  | n + 1 => HeatGoodL.add_nn K O _ _ (sumNN f h n) (h n)

theorem sumMono (f g : Nat → R) (h : ∀ k, O.le (f k) (g k)) : ∀ n, O.le (QBinom.sumN K f n) (QBinom.sumN K g n)
  | 0 => O.le_refl _
  | n + 1 => O.add_le_add _ _ _ _ (sumMono f g h n) (h n)

theorem sumNegMul (c : R) (f : Nat → R) : ∀ n,
    QBinom.sumN K (fun k => K.neg (K.mul c (f k))) n = K.neg (K.mul c (QBinom.sumN K f n))
  | 0 => by show K.zero = K.neg (K.mul c K.zero); lib_ring
  | n + 1 => by
    show K.add (QBinom.sumN K (fun k => K.neg (K.mul c (f k))) n) (K.neg (K.mul c (f n))) =
      K.neg (K.mul c (K.add (QBinom.sumN K f n) (f n)))
    rw [sumNegMul c f n]; lib_ring

theorem sumPeel (f : Nat → R) (k : Nat) : ∀ n,
    QBinom.sumN K f (n + k) = K.add (QBinom.sumN K f k) (QBinom.sumN K (fun i => f (i + k)) n)
  | 0 => by
    rw [Nat.zero_add]
    show QBinom.sumN K f k = K.add (QBinom.sumN K f k) K.zero
    lib_ring
  | n + 1 => by
    rw [show n + 1 + k = n + k + 1 by lib_nat]
    show K.add (QBinom.sumN K f (n + k)) (f (n + k)) =
      K.add (QBinom.sumN K f k) (K.add (QBinom.sumN K (fun i => f (i + k)) n) (f (n + k)))
    rw [sumPeel f k n]; lib_ring

/-! ## binomial numbers -/

def b3 : Nat → Nat
  | 0 => 0
  | n + 1 => b3 n + Bonf3.b2 n

theorem b2_two : ∀ n, 2 * Bonf3.b2 (n + 1) = (n + 1) * n
  | 0 => rfl
  | n + 1 => by
    have ih := b2_two n
    show 2 * (Bonf3.b2 (n + 1) + (n + 1)) = (n + 1 + 1) * (n + 1)
    generalize Bonf3.b2 (n + 1) = B at ih ⊢
    rw [show 2 * (B + (n + 1)) = 2 * B + 2 * (n + 1) by lib_nat, ih]
    lib_nat

theorem b3_six : ∀ n, 6 * b3 (n + 2) = (n + 2) * (n + 1) * n
  | 0 => rfl
  | n + 1 => by
    have ih : 6 * b3 (n + 2) = (n + 2) * (n + 1) * n := b3_six n
    have h2 : 2 * Bonf3.b2 (n + 2) = (n + 2) * (n + 1) := b2_two (n + 1)
    show 6 * (b3 (n + 2) + Bonf3.b2 (n + 2)) = (n + 1 + 2) * (n + 1 + 1) * (n + 1)
    generalize b3 (n + 2) = A at ih ⊢
    generalize Bonf3.b2 (n + 2) = B at h2 ⊢
    rw [show 6 * (A + B) = 6 * A + 3 * (2 * B) by lib_nat, ih, h2]
    lib_nat

/-- 768·C(g+16, 3) = 105·(g+16)³ + (g+16)(352g + 23g²), in R (large coefficients stay out of Nat). -/
theorem b3R (g : Nat) :
    K.mul (cN K 768) (cN K (b3 (g + 16))) =
      K.add (K.mul (cN K 105) (K.mul (cN K (g + 16)) (K.mul (cN K (g + 16)) (cN K (g + 16)))))
        (K.mul (cN K (g + 16)) (K.add (K.mul (cN K 352) (cN K g)) (K.mul (cN K 23) (K.mul (cN K g) (cN K g))))) := by
  have h : 6 * b3 (g + 14 + 2) = (g + 14 + 2) * (g + 14 + 1) * (g + 14) := b3_six (g + 14)
  have e : g + 14 + 2 = g + 16 := by lib_nat
  rw [e] at h
  have hc := congrArg (cN K) h
  rw [SU2CharExp.cN_mul K 6 (b3 (g + 16))] at hc
  have e2 : K.mul (cN K 768) (cN K (b3 (g + 16))) = K.mul (cN K 128) (K.mul (cN K 6) (cN K (b3 (g + 16)))) := by
    generalize cN K (b3 (g + 16)) = B; unfold SU2Char.cN; ring_z
  rw [e2, hc]
  repeat (first | rw [SU2CharExp.cN_mul] | rw [cN_add])
  generalize cN K g = c
  unfold SU2Char.cN; ring_z

/-! ## binomial lower bound -/

def P3 (n : Nat) (t : R) : R :=
  K.add (K.add (K.add K.one (K.mul (cN K n) t)) (K.mul (cN K (Bonf3.b2 n)) (K.mul t t)))
    (K.mul (cN K (b3 n)) (K.mul t (K.mul t t)))

theorem binLow (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) :
    ∀ n, O.le (P3 K n t) (pwR K (K.add K.one t) n)
  | 0 => by
    refine N0Close.le_eq K O _ _ ?_
    show K.add (K.add (K.add K.one (K.mul K.zero t)) (K.mul K.zero (K.mul t t))) (K.mul K.zero (K.mul t (K.mul t t))) = K.one
    lib_ring
  | n + 1 => by
    have ih := binLow h1 t ht n
    have t1 : O.le K.zero (K.add K.one t) := HeatGoodL.add_nn K O _ _ h1 ht
    have s : O.le (K.mul (P3 K n t) (K.add K.one t)) (pwR K (K.add K.one t) (n + 1)) :=
      O.mul_le_mul_right _ _ _ ih t1
    refine O.le_trans _ _ _ ?_ s
    apply DiagCIg.le_of_sub K O
    have hb : O.le K.zero (K.mul (cN K (b3 n)) (K.mul t (K.mul t (K.mul t t)))) :=
      O.mul_nonneg _ _ (BDom.cnn K O h1 _) (O.mul_nonneg _ _ ht (O.mul_nonneg _ _ ht (O.mul_nonneg _ _ ht ht)))
    refine BDom.nn_of_eq K O _ _ ?_ hb
    unfold P3
    rw [show Bonf3.b2 (n + 1) = Bonf3.b2 n + n from rfl, show b3 (n + 1) = b3 n + Bonf3.b2 n from rfl,
      cN_add K n 1, cN_add K (Bonf3.b2 n) n, cN_add K (b3 n) (Bonf3.b2 n)]
    generalize cN K n = c; generalize cN K (Bonf3.b2 n) = B; generalize cN K (b3 n) = C
    unfold SU2Char.cN; ring_z

/-! ## the weighted geometric sum Σ (k² + 3k + 2) ρᵏ -/

def q (k : Nat) : R := K.add (K.add (K.mul (cN K k) (cN K k)) (K.mul (cN K 3) (cN K k))) (cN K 2)

def Sg (r : R) (m : Nat) : R := QBinom.sumN K (fun k => K.mul (q K k) (pwR K r k)) m

def Rm (r : R) (m : Nat) : R :=
  K.add (K.add (K.mul (cN K 2) (K.mul (BDom.om K r) (BDom.om K r)))
      (K.mul (cN K 3) (K.mul (BDom.om K r) (K.add (K.mul (cN K m) (BDom.om K r)) r))))
    (K.add (K.add (K.mul (K.mul (cN K m) (cN K m)) (K.mul (BDom.om K r) (BDom.om K r)))
      (K.mul (K.mul (cN K 2) (cN K m)) (K.mul r (BDom.om K r)))) (K.mul r (K.add K.one r)))

theorem geoQ (r : R) : ∀ m,
    K.add (K.mul (K.mul (K.mul (BDom.om K r) (BDom.om K r)) (BDom.om K r)) (Sg K r m)) (K.mul (pwR K r m) (Rm K r m)) = cN K 2
  | 0 => by
    show K.add (K.mul (K.mul (K.mul (BDom.om K r) (BDom.om K r)) (BDom.om K r)) K.zero) (K.mul K.one (Rm K r 0)) = cN K 2
    unfold Rm BDom.om
    unfold SU2Char.cN; ring_z
  | m + 1 => by
    refine Eq.trans ?_ (geoQ r m)
    show K.add (K.mul (K.mul (K.mul (BDom.om K r) (BDom.om K r)) (BDom.om K r))
        (K.add (Sg K r m) (K.mul (q K m) (pwR K r m)))) (K.mul (K.mul (pwR K r m) r) (Rm K r (m + 1))) =
      K.add (K.mul (K.mul (K.mul (BDom.om K r) (BDom.om K r)) (BDom.om K r)) (Sg K r m)) (K.mul (pwR K r m) (Rm K r m))
    unfold Rm q BDom.om
    rw [cN_add K m 1]
    generalize Sg K r m = S; generalize pwR K r m = P; generalize cN K m = c
    unfold SU2Char.cN; ring_z

theorem Rm_nn (h1 : O.le K.zero K.one) (r : R) (hr : O.le K.zero r) (hD : O.le K.zero (BDom.om K r)) (m : Nat) :
    O.le K.zero (Rm K r m) := by
  have c2 := BDom.cnn K O h1 2
  have c3 := BDom.cnn K O h1 3
  have cm := BDom.cnn K O h1 m
  have DD := O.mul_nonneg _ _ hD hD
  unfold Rm
  refine HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ c2 DD)
    (O.mul_nonneg _ _ c3 (O.mul_nonneg _ _ hD (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ cm hD) hr))))
    (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ cm cm) DD)
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ c2 cm) (O.mul_nonneg _ _ hr hD)))
      (O.mul_nonneg _ _ hr (HeatGoodL.add_nn K O _ _ h1 hr)))

theorem q_nn (h1 : O.le K.zero K.one) (k : Nat) : O.le K.zero (q K k) := by
  have ck := BDom.cnn K O h1 k
  unfold q
  exact HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ ck ck)
    (O.mul_nonneg _ _ (BDom.cnn K O h1 3) ck)) (BDom.cnn K O h1 2)

theorem Sg_nn (h1 : O.le K.zero K.one) (r : R) (hr : O.le K.zero r) (m : Nat) : O.le K.zero (Sg K r m) :=
  sumNN K O _ (fun k => O.mul_nonneg _ _ (q_nn K O h1 k) (BDom.pwN K O h1 r hr k)) m

theorem geo_le (h1 : O.le K.zero K.one) (r : R) (hr : O.le K.zero r) (hD : O.le K.zero (BDom.om K r)) (m : Nat) :
    O.le (K.mul (K.mul (K.mul (BDom.om K r) (BDom.om K r)) (BDom.om K r)) (Sg K r m)) (cN K 2) :=
  le_add_nn K O _ _ _ (geoQ K r m) (O.mul_nonneg _ _ (BDom.pwN K O h1 r hr m) (Rm_nn K O h1 r hr hD m))

/-! ## the final numeric inequality -/

theorem key (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u w : R) (hu : O.le K.zero u) (hw : O.le K.zero w)
    (hW : O.le (K.mul w (K.mul (K.mul (K.mul (cN K 105) (K.mul u (K.mul u u))) (K.mul (cN K 105) (K.mul u (K.mul u u))))
        (K.mul (K.mul (cN K 105) (K.mul u (K.mul u u))) (K.mul (cN K 105) (K.mul u (K.mul u u))))))
      (K.mul (K.mul (cN K 768) (cN K 768)) (K.mul (cN K 768) (cN K 768))))
    (h15 : O.le (cN K 15) (K.mul (cN K 2) u)) :
    O.le (K.mul (cN K 189540) (K.mul (K.mul (K.mul u u) (K.mul u u)) w)) (cN K 81) := by
  have hc : YMChain.Pos K O (cN K 311520957275390625) := BDom.posS K O h1 h10 311520957275390624
  apply O.pos_cancel _ _ _ hc.1 hc.2
  have c15 := BDom.cnn K O h1 15
  have v0 : O.le K.zero (K.mul (cN K 2) u) := O.mul_nonneg _ _ (BDom.cnn K O h1 2) hu
  -- 15⁸ ≤ (2u)⁸
  have s2 := mulMono K O _ _ _ _ c15 h15 v0 h15
  have s2n := O.mul_nonneg _ _ c15 c15
  have v2 := O.mul_nonneg _ _ v0 v0
  have s4 := mulMono K O _ _ _ _ s2n s2 v2 s2
  have s4n := O.mul_nonneg _ _ s2n s2n
  have v4 := O.mul_nonneg _ _ v2 v2
  have s8 := mulMono K O _ _ _ _ s4n s4 v4 s4
  have u4 : O.le K.zero (K.mul (K.mul u u) (K.mul u u)) := O.mul_nonneg _ _ (O.mul_nonneg _ _ hu hu) (O.mul_nonneg _ _ hu hu)
  have A0 : O.le K.zero (K.mul (K.mul (cN K 189540) (cN K 121550625)) (K.mul (K.mul (K.mul u u) (K.mul u u)) w)) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 _) (BDom.cnn K O h1 _)) (O.mul_nonneg _ _ u4 hw)
  have a1 := N0CellC.mul_le_l K O _ _ _ A0 s8
  have a2 := N0CellC.mul_le_l K O _ _ (K.mul (cN K 189540) (cN K 256)) (O.mul_nonneg _ _ (BDom.cnn K O h1 _) (BDom.cnn K O h1 _)) hW
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
    (O.le_trans _ _ _ a2 (le_add_nn K O _ (cN K 8352681391084934385) _ ?_ (BDom.cnn K O h1 _)))))
  · unfold SU2Char.cN; ring_z
  · unfold SU2Char.cN; ring_z
  · unfold SU2Char.cN; ring_z

theorem final (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u t w S D : R) (hu : O.le K.zero u)
    (ht : YMChain.Pos K O t) (hw : O.le K.zero w) (hS : O.le K.zero S) (hD : O.le K.zero D)
    (hDS : O.le (K.mul (K.mul (K.mul D D) D) S) (cN K 2))
    (hDt : O.le t (K.mul D (K.add K.one t)))
    (h3 : O.le (K.add K.one t) (K.mul (K.mul (cN K 3) u) t))
    (hW : O.le (K.mul w (K.mul (K.mul (K.mul (cN K 105) (K.mul u (K.mul u u))) (K.mul (cN K 105) (K.mul u (K.mul u u))))
        (K.mul (K.mul (cN K 105) (K.mul u (K.mul u u))) (K.mul (cN K 105) (K.mul u (K.mul u u))))))
      (K.mul (K.mul (cN K 768) (cN K 768)) (K.mul (cN K 768) (cN K 768))))
    (h15 : O.le (cN K 15) (K.mul (cN K 2) u)) :
    O.le (K.mul (K.mul (K.mul (cN K 3510) u) w) S) (cN K 81) := by
  have t0 := ht.1
  have tc : YMChain.Pos K O (K.mul (K.mul t t) t) := BDom.posM K O _ _ (BDom.posM K O _ _ ht ht) ht
  apply O.pos_cancel _ _ _ tc.1 tc.2
  have kk := key K O h1 h10 u w hu hw hW h15
  have t1 : O.le K.zero (K.add K.one t) := HeatGoodL.add_nn K O _ _ h1 t0
  have Dt : O.le K.zero (K.mul D (K.add K.one t)) := O.mul_nonneg _ _ hD t1
  -- t³ ≤ (D(1+t))³ and (1+t)³ ≤ (3ut)³
  have p1 := mulMono K O _ _ _ _ t0 (mulMono K O _ _ _ _ t0 hDt Dt hDt) (O.mul_nonneg _ _ Dt Dt) hDt
  have v3 : O.le K.zero (K.mul (K.mul (cN K 3) u) t) := O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 3) hu) t0
  have p2 := mulMono K O _ _ _ _ t1 (mulMono K O _ _ _ _ t1 h3 v3 h3) (O.mul_nonneg _ _ v3 v3) h3
  have L0 : O.le K.zero (K.mul (K.mul (K.mul (cN K 3510) u) w) S) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 _) hu) hw) hS
  have s1 := N0CellC.mul_le_l K O _ _ _ L0 p1
  have M0 : O.le K.zero (K.mul (K.mul (K.mul (cN K 3510) u) w)
      (K.mul (K.mul (K.add K.one t) (K.add K.one t)) (K.add K.one t))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 _) hu) hw)
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ t1 t1) t1)
  have s3 := N0CellC.mul_le_l K O _ _ _ M0 hDS
  have N0 : O.le K.zero (K.mul (K.mul (cN K 7020) u) w) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 _) hu) hw
  have s5 := N0CellC.mul_le_l K O _ _ _ N0 p2
  have s7 := O.mul_le_mul_right _ _ _ kk (O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 t0) t0)
  refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s3
    (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s5 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) s7)))))
  · unfold SU2Char.cN; ring_z
  · unfold SU2Char.cN; ring_z
  · unfold SU2Char.cN; ring_z

end BTail3

#print axioms BTail3.le_add_nn
#print axioms BTail3.mulMono
#print axioms BTail3.negLe
#print axioms BTail3.pwMono
#print axioms BTail3.posPw
#print axioms BTail3.sumNN
#print axioms BTail3.sumMono
#print axioms BTail3.sumNegMul
#print axioms BTail3.sumPeel
#print axioms BTail3.b2_two
#print axioms BTail3.b3_six
#print axioms BTail3.b3R
#print axioms BTail3.binLow
#print axioms BTail3.geoQ
#print axioms BTail3.Rm_nn
#print axioms BTail3.q_nn
#print axioms BTail3.Sg_nn
#print axioms BTail3.geo_le
#print axioms BTail3.key
#print axioms BTail3.final
