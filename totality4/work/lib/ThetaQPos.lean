/-
  lib/ThetaQPos.lean — T46 shared library (G1538, agent3 T45 6f-A′-1): the pointwise polynomials of
  lib/ThetaOddTel are nonnegative, hence the odd Gaussian sum is nonnegative.

    Q_k(x) = (k − 1) − 2(k² − 1)x^{2k−1} + 2k²x^{2k+1} − (k + 1)x^{4k}        (k = 2i + 1, `LibThetaOddTel.qpoly`)
    D6 M x v       6x³ + 6N x²v + 3N(N−1) x v² + N(N−1)(N−2) v³,  N = M + 3   (tr3 = x^M · D6)
    core           0 ≤ x ≤ 1, α, γ ≥ 0, and αD6² − β·6x³·D6 − γ(6x³)² ≥ 0 (v = 1 − x)
                   ⇒ 0 ≤ x³ (α − βw − γw²),  w = x^{M+3}
                   (w·D6 ≤ 6x³ by the truncated binomial, then the concave transfer, then D6 ≥ 6)
    cert5          k = 2m + 5: 4C·(αD6² − βXD6 − γX²) = x⁵v[(2Cv − Bx)² + Ex²] + 4C Σ_{j=4}^{8} h_j x^{8−j}v^j,
                   B, C, E, h_j polynomials in m with nonnegative integer coefficients
    cert3          k = 3: 64·(…) = x⁴v[1152x(2x − 13v)² + 72v(8x − 49v)² + 956088v³] + 64 Σ_{j≥5} h_j x^{8−j}v^j
    q_nonneg       0 ≤ x ≤ 1 ⇒ 0 ≤ x^{(2i)²} Q_{2i+1}(x) for every i
    oddsum_lower   0 ≤ x ≤ 1 ⇒ 2M x^{(2M)²} ≤ Σ_{i<M} 2x^{k²}(1 − k²(1 − x²))   (k = 2i + 1; in particular E_M(x) ≥ 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ThetaOddTel
import lib.BinomTrunc3
import lib.RingZ

namespace LibThetaQPos
open DetChain LibRing YMChain LibBinomTrunc3 LibThetaOddTel

variable {R : Type} (K : CRing R)

def D6 (M : Nat) (x v : R) : R :=
  K.add (K.add (K.add (K.mul (six K) (K.mul x (K.mul x x)))
    (K.mul (K.mul (six K) (castN K (M + 3))) (K.mul (K.mul x x) v)))
    (K.mul (K.mul (three K) (K.mul (castN K (M + 3)) (castN K (M + 2)))) (K.mul x (K.mul v v))))
    (K.mul (K.mul (castN K (M + 3)) (K.mul (castN K (M + 2)) (castN K (M + 1)))) (K.mul v (K.mul v v)))

/-- the hypothesis of `core`: αD² − β X D − γ X², X = 6x³, D = D6 M x (1 − x). -/
def hqE (M : Nat) (α β γ x : R) : R :=
  sub K (sub K (K.mul α (K.mul (D6 K M x (sub K K.one x)) (D6 K M x (sub K K.one x))))
      (K.mul β (K.mul (K.mul (six K) (K.mul x (K.mul x x))) (D6 K M x (sub K K.one x)))))
    (K.mul γ (K.mul (K.mul (six K) (K.mul x (K.mul x x))) (K.mul (six K) (K.mul x (K.mul x x)))))

theorem tr3_D6 (x v : R) (M : Nat) : tr3 K x v M = K.mul (pw K x M) (D6 K M x v) := by
  unfold tr3 D6
  try rw [show pw K x (M + 3) = K.mul (K.mul (K.mul (pw K x M) x) x) x from rfl]
  try rw [show pw K x (M + 2) = K.mul (K.mul (pw K x M) x) x from rfl]
  try rw [show pw K x (M + 1) = K.mul (pw K x M) x from rfl]
  lib_ring

theorem D6_eq (M : Nat) (x : R) : D6 K M x (sub K K.one x)
    = K.add (six K) (K.add (K.add (K.mul (K.mul (six K) (castN K M)) (K.mul (K.mul x x) (sub K K.one x)))
        (K.mul (K.mul (three K) (K.add (K.mul (castN K M) (castN K M)) (K.mul (castN K 5) (castN K M)))) (K.mul x (K.mul (sub K K.one x) (sub K K.one x)))))
        (K.mul (K.add (K.add (K.mul (castN K M) (K.mul (castN K M) (castN K M))) (K.mul (castN K 6) (K.mul (castN K M) (castN K M))))
          (K.mul (castN K 11) (castN K M))) (K.mul (sub K K.one x) (K.mul (sub K K.one x) (sub K K.one x))))) := by
  unfold D6 six three
  rw [show castN K (M + 3) = K.add K.one (K.add K.one (K.add K.one (castN K M))) from rfl,
    show castN K (M + 2) = K.add K.one (K.add K.one (castN K M)) from rfl,
    show castN K (M + 1) = K.add K.one (castN K M) from rfl]
  unfold sub
  lib_ringz

theorem pw_one' : ∀ n, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by show K.mul (pw K K.one n) K.one = K.one; rw [pw_one' n]; lib_ring

section Ord
variable (O : ORing K)

theorem add_nn {a b : R} (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) := by
  have h := O.add_le_add _ _ _ _ ha hb
  have e : K.add K.zero K.zero = K.zero := by lib_ring
  rw [e] at h; exact h

theorem mul_nn {a b : R} (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.mul a b) := O.mul_nonneg _ _ ha hb

theorem cast_nn (n : Nat) : O.le K.zero (castN K n) := LibLCHeat.castN_nonneg K O n

theorem one_le_add (a : R) (ha : O.le K.zero a) : O.le K.one (K.add K.one a) := by
  have h := O.add_le_add _ _ _ _ (O.le_refl K.one) ha
  have e : K.add K.one K.zero = K.one := by lib_ring
  rw [e] at h; exact h

theorem ne_zero_of_one_le (h10 : K.one ≠ K.zero) (c : R) (h : O.le K.one c) : c ≠ K.zero := by
  intro h0
  rw [h0] at h
  exact h10 (O.le_antisymm _ _ h (LibLCHeat.zero_le_one K O))

theorem one_le_six : O.le K.one (six K) := by
  have e : six K = K.add K.one (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) := by unfold six; lib_ring
  rw [e]
  exact one_le_add K O _ (add_nn K O (add_nn K O (add_nn K O (LibLCHeat.zero_le_one K O) (LibLCHeat.zero_le_one K O))
    (add_nn K O (LibLCHeat.zero_le_one K O) (LibLCHeat.zero_le_one K O))) (LibLCHeat.zero_le_one K O))

theorem sub_nn (x : R) (hx1 : O.le x K.one) : O.le K.zero (sub K K.one x) := by
  have h := O.add_le_add _ _ _ _ hx1 (O.le_refl (K.neg x))
  have e : K.add x (K.neg x) = K.zero := by lib_ring
  rw [e] at h; exact h

/-- cancel a factor c ≥ 1 on the right: 0 ≤ a·c ⇒ 0 ≤ a. -/
theorem cancel_r (h10 : K.one ≠ K.zero) (a c : R) (hc : O.le K.one c) (h : O.le K.zero (K.mul a c)) : O.le K.zero a := by
  have hc0 : O.le K.zero c := O.le_trans _ _ _ (LibLCHeat.zero_le_one K O) hc
  apply O.pos_cancel _ _ c hc0 (ne_zero_of_one_le K O h10 c hc)
  have e : K.mul K.zero c = K.zero := by lib_ring
  rw [e]; exact h

theorem D6_ge (M : Nat) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) : O.le (six K) (D6 K M x (sub K K.one x)) := by
  rw [D6_eq K M x]
  have hv := sub_nn K O x hx1
  have hs : O.le K.zero (six K) := O.le_trans _ _ _ (LibLCHeat.zero_le_one K O) (one_le_six K O)
  have hr : O.le K.zero (K.add (K.add (K.mul (K.mul (six K) (castN K M)) (K.mul (K.mul x x) (sub K K.one x)))
        (K.mul (K.mul (three K) (K.add (K.mul (castN K M) (castN K M)) (K.mul (castN K 5) (castN K M)))) (K.mul x (K.mul (sub K K.one x) (sub K K.one x)))))
        (K.mul (K.add (K.add (K.mul (castN K M) (K.mul (castN K M) (castN K M))) (K.mul (castN K 6) (K.mul (castN K M) (castN K M))))
          (K.mul (castN K 11) (castN K M))) (K.mul (sub K K.one x) (K.mul (sub K K.one x) (sub K K.one x))))) := by
    have h3 : O.le K.zero (three K) := by
      unfold three; exact add_nn K O (add_nn K O (LibLCHeat.zero_le_one K O) (LibLCHeat.zero_le_one K O)) (LibLCHeat.zero_le_one K O)
    repeat' (first | exact hx0 | exact hv | exact hs | exact h3 | exact cast_nn K O _ | apply add_nn K O | apply mul_nn K O)
  have h := O.add_le_add _ _ _ _ (O.le_refl (six K)) hr
  have e : K.add (six K) K.zero = six K := by lib_ring
  rw [e] at h; exact h

/-- **Core transfer.** -/
theorem core (h10 : K.one ≠ K.zero) (M : Nat) (α β γ x : R) (hα : O.le K.zero α) (hγ : O.le K.zero γ)
    (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (hq : O.le K.zero (hqE K M α β γ x)) :
    O.le K.zero (K.mul (K.mul x (K.mul x x))
      (sub K (sub K α (K.mul β (pw K x (M + 3)))) (K.mul γ (K.mul (pw K x (M + 3)) (pw K x (M + 3)))))) := by
  have hv := sub_nn K O x hx1
  have ht := tr3_le K O x (sub K K.one x) hx0 hv M
  have e1 : K.add x (sub K K.one x) = K.one := by unfold sub; lib_ring
  rw [e1, pw_one', tr3_D6] at ht
  have hx3 : O.le K.zero (K.mul x (K.mul x x)) := mul_nn K O hx0 (mul_nn K O hx0 hx0)
  have h1 := O.mul_le_mul_right _ _ _ ht hx3
  have e2 : K.mul (K.mul (pw K x M) (D6 K M x (sub K K.one x))) (K.mul x (K.mul x x))
      = K.mul (pw K x (M + 3)) (D6 K M x (sub K K.one x)) := by
    show _ = K.mul (K.mul (K.mul (K.mul (pw K x M) x) x) x) (D6 K M x (sub K K.one x)); lib_ring
  have e3 : K.mul (K.mul (six K) K.one) (K.mul x (K.mul x x)) = K.mul (six K) (K.mul x (K.mul x x)) := by lib_ring
  rw [e2, e3] at h1
  have hD6 := D6_ge K O M x hx0 hx1
  have hs : O.le K.zero (six K) := O.le_trans _ _ _ (LibLCHeat.zero_le_one K O) (one_le_six K O)
  have c := conc_nonneg K O α β γ (pw K x (M + 3)) (D6 K M x (sub K K.one x)) (K.mul (six K) (K.mul x (K.mul x x)))
    hα hγ (LibChebPow.pw_nonneg K O x hx0 _) (O.le_trans _ _ _ hs hD6) (mul_nn K O hs hx3) h1 hq
  have e4 : K.mul (K.mul (D6 K M x (sub K K.one x)) (K.mul (six K) (K.mul x (K.mul x x))))
        (sub K (sub K α (K.mul β (pw K x (M + 3)))) (K.mul γ (K.mul (pw K x (M + 3)) (pw K x (M + 3)))))
      = K.mul (K.mul (K.mul (K.mul x (K.mul x x))
          (sub K (sub K α (K.mul β (pw K x (M + 3)))) (K.mul γ (K.mul (pw K x (M + 3)) (pw K x (M + 3)))))) (six K))
          (D6 K M x (sub K K.one x)) := by lib_ring
  rw [e4] at c
  have c1 := cancel_r K O h10 _ _ (O.le_trans _ _ _ (one_le_six K O) hD6) c
  exact cancel_r K O h10 _ _ (one_le_six K O) c1

end Ord

/-! ### k = 2m + 5 -/

def cB (cm : R) : R := (K.add (castN K 2880) (K.mul cm (K.add (castN K 2592) (K.mul cm (castN K 576)))))
def cC (cm : R) : R := (K.add (castN K 30240) (K.mul cm (K.add (castN K 57936) (K.mul cm (K.add (castN K 41376) (K.mul cm (K.add (castN K 13056) (K.mul cm (castN K 1536)))))))))
def cE (cm : R) : R := (K.add (castN K 414720) (K.mul cm (K.add (castN K 1755648) (K.mul cm (K.add (castN K 1880064) (K.mul cm (K.add (castN K 774144) (K.mul cm (castN K 110592)))))))))
def h4 (cm : R) : R := (K.add (castN K 308880) (K.mul cm (K.add (castN K 670152) (K.mul cm (K.add (castN K 579840) (K.mul cm (K.add (castN K 250080) (K.mul cm (K.add (castN K 53760) (K.mul cm (castN K 4608)))))))))))
def h5 (cm : R) : R := (K.add (castN K 1651968) (K.mul cm (K.add (castN K 4425216) (K.mul cm (K.add (castN K 4921920) (K.mul cm (K.add (castN K 2908224) (K.mul cm (K.add (castN K 962304) (K.mul cm (K.add (castN K 168960) (K.mul cm (castN K 12288)))))))))))))
def h6 (cm : R) : R := (K.add (castN K 3162240) (K.mul cm (K.add (castN K 9726336) (K.mul cm (K.add (castN K 12725536) (K.mul cm (K.add (castN K 9172544) (K.mul cm (K.add (castN K 3929344) (K.mul cm (K.add (castN K 998912) (K.mul cm (K.add (castN K 139264) (K.mul cm (castN K 8192)))))))))))))))
def h7 (cm : R) : R := (K.add (castN K 2903040) (K.mul cm (K.add (castN K 9755136) (K.mul cm (K.add (castN K 14021888) (K.mul cm (K.add (castN K 11175808) (K.mul cm (K.add (castN K 5334272) (K.mul cm (K.add (castN K 1524736) (K.mul cm (K.add (castN K 241664) (K.mul cm (castN K 16384)))))))))))))))
def h8 (cm : R) : R := (K.add (castN K 1016064) (K.mul cm (K.add (castN K 3588480) (K.mul cm (K.add (castN K 5423296) (K.mul cm (K.add (castN K 4546592) (K.mul cm (K.add (castN K 2283520) (K.mul cm (K.add (castN K 687104) (K.mul cm (K.add (castN K 114688) (K.mul cm (castN K 8192)))))))))))))))

def nn (cm : R) : R := K.add (K.mul (castN K 4) cm) (castN K 9)
def DD (cm x v : R) : R :=
  K.add (K.add (K.add (K.mul (castN K 6) (K.mul x (K.mul x x)))
    (K.mul (K.mul (castN K 6) (nn K cm)) (K.mul (K.mul x x) v)))
    (K.mul (K.mul (castN K 3) (K.mul (nn K cm) (K.add (K.mul (castN K 4) cm) (castN K 8)))) (K.mul x (K.mul v v))))
    (K.mul (K.mul (nn K cm) (K.mul (K.add (K.mul (castN K 4) cm) (castN K 8)) (K.add (K.mul (castN K 4) cm) (castN K 7)))) (K.mul v (K.mul v v)))

def al5 (cm : R) : R := K.add (K.mul (castN K 2) cm) (castN K 4)
def kk5 (cm : R) : R := K.add (K.mul (castN K 2) cm) (castN K 5)
def be5 (cm x : R) : R := sub K (K.mul (castN K 2) (sub K (K.mul (kk5 K cm) (kk5 K cm)) K.one)) (K.mul (K.mul (castN K 2) (K.mul (kk5 K cm) (kk5 K cm))) (K.mul x x))
def ga5 (cm x : R) : R := K.mul (K.add (K.mul (castN K 2) cm) (castN K 6)) (K.mul x x)

theorem cert5 (cm x : R) :
    K.mul (K.mul (castN K 4) (cC K cm))
      (sub K (sub K (K.mul (al5 K cm) (K.mul (DD K cm x (sub K K.one x)) (DD K cm x (sub K K.one x))))
        (K.mul (be5 K cm x) (K.mul (K.mul (castN K 6) (K.mul x (K.mul x x))) (DD K cm x (sub K K.one x)))))
        (K.mul (ga5 K cm x) (K.mul (K.mul (castN K 6) (K.mul x (K.mul x x))) (K.mul (castN K 6) (K.mul x (K.mul x x))))))
    = K.add (K.mul (K.mul (pw K x 5) (sub K K.one x))
        (K.add (K.mul (sub K (K.mul (K.mul (castN K 2) (cC K cm)) (sub K K.one x)) (K.mul (cB K cm) x))
                      (sub K (K.mul (K.mul (castN K 2) (cC K cm)) (sub K K.one x)) (K.mul (cB K cm) x)))
               (K.mul (cE K cm) (K.mul x x))))
      (K.mul (K.mul (castN K 4) (cC K cm))
        (K.add (K.add (K.add (K.add (K.mul (h4 K cm) (K.mul (pw K x 4) (pw K (sub K K.one x) 4)))
          (K.mul (h5 K cm) (K.mul (pw K x 3) (pw K (sub K K.one x) 5))))
          (K.mul (h6 K cm) (K.mul (pw K x 2) (pw K (sub K K.one x) 6))))
          (K.mul (h7 K cm) (K.mul x (pw K (sub K K.one x) 7))))
          (K.mul (h8 K cm) (pw K (sub K K.one x) 8)))) := by
  unfold cC cB cE h4 h5 h6 h7 h8 DD nn al5 be5 ga5 kk5 sub
  lib_ringz

theorem castN_4m6 (m : Nat) : castN K (4 * m + 6) = K.add (K.mul (castN K 4) (castN K m)) (castN K 6) := by
  rw [LibRingZ.castN_add', LibRingZ.castN_mul']

theorem D6_DD (m : Nat) (x v : R) : D6 K (4 * m + 6) x v = DD K (castN K m) x v := by
  unfold D6 DD nn six three
  rw [show castN K (4 * m + 6 + 3) = K.add K.one (K.add K.one (K.add K.one (castN K (4 * m + 6)))) from rfl,
    show castN K (4 * m + 6 + 2) = K.add K.one (K.add K.one (castN K (4 * m + 6))) from rfl,
    show castN K (4 * m + 6 + 1) = K.add K.one (castN K (4 * m + 6)) from rfl, castN_4m6]
  lib_ringz

/-! ### k = 3 -/

theorem cert3 (x : R) :
    K.mul (castN K 64) (hqE K 2 (castN K 2) (sub K (castN K 16) (K.mul (castN K 18) (K.mul x x))) (K.mul (castN K 4) (K.mul x x)) x)
    = K.add (K.mul (K.mul (pw K x 4) (sub K K.one x))
        (K.add (K.add (K.mul (K.mul (castN K 1152) x) (K.mul (sub K (K.mul (castN K 2) x) (K.mul (castN K 13) (sub K K.one x)))
                                                       (sub K (K.mul (castN K 2) x) (K.mul (castN K 13) (sub K K.one x)))))
          (K.mul (K.mul (castN K 72) (sub K K.one x)) (K.mul (sub K (K.mul (castN K 8) x) (K.mul (castN K 49) (sub K K.one x)))
                                                       (sub K (K.mul (castN K 8) x) (K.mul (castN K 49) (sub K K.one x))))))
          (K.mul (castN K 956088) (pw K (sub K K.one x) 3))))
      (K.mul (castN K 64)
        (K.add (K.add (K.add (K.mul (castN K 46080) (K.mul (pw K x 3) (pw K (sub K K.one x) 5)))
          (K.mul (castN K 50400) (K.mul (pw K x 2) (pw K (sub K K.one x) 6))))
          (K.mul (castN K 28800) (K.mul x (pw K (sub K K.one x) 7))))
          (K.mul (castN K 7200) (pw K (sub K K.one x) 8)))) := by
  unfold hqE D6 six three
  rw [show castN K (2 + 3) = castN K 5 from rfl, show castN K (2 + 2) = castN K 4 from rfl, show castN K (2 + 1) = castN K 3 from rfl]
  unfold sub
  lib_ringz

section Ord2
variable (O : ORing K)

theorem one_le_cast (n : Nat) : O.le K.one (castN K (n + 1)) := one_le_add K O _ (cast_nn K O n)

theorem pw_nn' (x : R) (hx : O.le K.zero x) (n : Nat) : O.le K.zero (pw K x n) := LibChebPow.pw_nonneg K O x hx n

theorem sq_nn (a : R) : O.le K.zero (K.mul a a) := by
  cases O.le_total K.zero a with
  | inl h => exact mul_nn K O h h
  | inr h =>
    have hn : O.le K.zero (K.neg a) := by
      have h2 := O.add_le_add _ _ _ _ h (O.le_refl (K.neg a))
      have e1 : K.add a (K.neg a) = K.zero := by lib_ring
      have e2 : K.add K.zero (K.neg a) = K.neg a := by lib_ring
      rw [e1, e2] at h2; exact h2
    have e : K.mul (K.neg a) (K.neg a) = K.mul a a := by lib_ring
    rw [← e]; exact mul_nn K O hn hn

/-- k = 2m + 5: 0 ≤ x³ Q_k(x). -/
theorem q5 (h10 : K.one ≠ K.zero) (m : Nat) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) :
    O.le K.zero (K.mul (K.mul x (K.mul x x)) (qpoly K x (m + 2))) := by
  have hv := sub_nn K O x hx1
  have hcm := cast_nn K O m
  have hq : O.le K.zero (hqE K (4 * m + 6) (al5 K (castN K m)) (be5 K (castN K m) x) (ga5 K (castN K m) x) x) := by
    have hc : O.le K.one (K.mul (castN K 4) (cC K (castN K m))) := by
      have e : K.mul (castN K 4) (cC K (castN K m)) = K.add K.one (K.add (castN K 120959)
          (K.mul (castN K 4) (K.mul (castN K m) (K.add (castN K 57936) (K.mul (castN K m) (K.add (castN K 41376)
            (K.mul (castN K m) (K.add (castN K 13056) (K.mul (castN K m) (castN K 1536)))))))))) := by
        unfold cC; lib_ringz
      rw [e]
      apply one_le_add K O
      repeat' (first | exact hcm | exact cast_nn K O _ | apply add_nn K O | apply mul_nn K O)
    apply cancel_r K O h10 _ _ hc
    have e : K.mul (hqE K (4 * m + 6) (al5 K (castN K m)) (be5 K (castN K m) x) (ga5 K (castN K m) x) x)
          (K.mul (castN K 4) (cC K (castN K m)))
        = K.mul (K.mul (castN K 4) (cC K (castN K m)))
          (sub K (sub K (K.mul (al5 K (castN K m)) (K.mul (DD K (castN K m) x (sub K K.one x)) (DD K (castN K m) x (sub K K.one x))))
            (K.mul (be5 K (castN K m) x) (K.mul (K.mul (castN K 6) (K.mul x (K.mul x x))) (DD K (castN K m) x (sub K K.one x)))))
            (K.mul (ga5 K (castN K m) x) (K.mul (K.mul (castN K 6) (K.mul x (K.mul x x))) (K.mul (castN K 6) (K.mul x (K.mul x x)))))) := by
      unfold hqE
      rw [D6_DD]
      unfold six
      lib_ringz
    rw [e, cert5]
    repeat' (first | exact hx0 | exact hv | exact hcm | exact cast_nn K O _ | exact pw_nn' K O x hx0 _ | exact pw_nn' K O _ hv _ | exact sq_nn K O _ | apply add_nn K O | apply mul_nn K O)
  have hα : O.le K.zero (al5 K (castN K m)) := by
    unfold al5; repeat' (first | exact hcm | exact cast_nn K O _ | apply add_nn K O | apply mul_nn K O)
  have hγ : O.le K.zero (ga5 K (castN K m) x) := by
    unfold ga5; repeat' (first | exact hx0 | exact hcm | exact cast_nn K O _ | apply add_nn K O | apply mul_nn K O)
  have c := core K O h10 (4 * m + 6) _ _ _ x hα hγ hx0 hx1 hq
  have e : K.mul (K.mul x (K.mul x x)) (qpoly K x (m + 2))
      = K.mul (K.mul x (K.mul x x)) (sub K (sub K (al5 K (castN K m)) (K.mul (be5 K (castN K m) x) (pw K x (4 * m + 6 + 3))))
          (K.mul (ga5 K (castN K m) x) (K.mul (pw K x (4 * m + 6 + 3)) (pw K x (4 * m + 6 + 3))))) := by
    unfold qpoly al5 be5 ga5 kk5
    rw [show 4 * (m + 2) + 1 = 4 * m + 6 + 3 by lib_nat, show 4 * (m + 2) + 3 = (4 * m + 6 + 3) + 2 by lib_nat,
      show 8 * (m + 2) + 4 = ((4 * m + 6 + 3) + (4 * m + 6 + 3)) + 2 by lib_nat,
      show pw K x ((4 * m + 6 + 3) + 2) = K.mul (K.mul (pw K x (4 * m + 6 + 3)) x) x from rfl,
      show pw K x ((4 * m + 6 + 3) + (4 * m + 6 + 3) + 2) = K.mul (K.mul (pw K x ((4 * m + 6 + 3) + (4 * m + 6 + 3))) x) x from rfl,
      LibChebPow.pw_add K x (4 * m + 6 + 3) (4 * m + 6 + 3),
      show castN K (m + 2) = K.add K.one (K.add K.one (castN K m)) from rfl]
    unfold sub
    lib_ringz
  rw [e]; exact c

/-- k = 3: 0 ≤ x³ Q_3(x). -/
theorem q3 (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) :
    O.le K.zero (K.mul (K.mul x (K.mul x x)) (qpoly K x 1)) := by
  have hv := sub_nn K O x hx1
  have hq : O.le K.zero (hqE K 2 (castN K 2) (sub K (castN K 16) (K.mul (castN K 18) (K.mul x x))) (K.mul (castN K 4) (K.mul x x)) x) := by
    apply cancel_r K O h10 _ (castN K 64) (one_le_cast K O 63)
    rw [K.mul_comm, cert3]
    repeat' (first | exact hx0 | exact hv | exact cast_nn K O _ | exact pw_nn' K O x hx0 _ | exact pw_nn' K O _ hv _ | exact sq_nn K O _ | apply add_nn K O | apply mul_nn K O)
  have c := core K O h10 2 _ _ _ x (cast_nn K O 2) (mul_nn K O (cast_nn K O 4) (mul_nn K O hx0 hx0)) hx0 hx1 hq
  have e : K.mul (K.mul x (K.mul x x)) (qpoly K x 1)
      = K.mul (K.mul x (K.mul x x)) (sub K (sub K (castN K 2) (K.mul (sub K (castN K 16) (K.mul (castN K 18) (K.mul x x))) (pw K x (2 + 3))))
          (K.mul (K.mul (castN K 4) (K.mul x x)) (K.mul (pw K x (2 + 3)) (pw K x (2 + 3))))) := by
    unfold qpoly
    show K.mul (K.mul x (K.mul x x)) (K.add (K.add (K.add (K.add (castN K 1) (castN K 1)) (K.neg (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one))
      (K.mul (castN K 1) (K.add (castN K 1) K.one))) (pw K x 5)))) (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add (K.add (castN K 1) (castN K 1)) K.one) (K.add (K.add (castN K 1) (castN K 1)) K.one))) (pw K x 7)))
      (K.neg (K.mul (K.add (K.add (castN K 1) (castN K 1)) (K.add K.one K.one)) (pw K x 12)))) = _
    rw [show pw K x (2 + 3) = pw K x 5 from rfl, show pw K x 12 = K.mul (pw K x 5) (K.mul (pw K x 5) (K.mul x x)) by
      rw [show (12 : Nat) = 5 + 7 from rfl, LibChebPow.pw_add, show pw K x 7 = K.mul (K.mul (pw K x 5) x) x from rfl]; lib_ring,
      show pw K x 7 = K.mul (K.mul (pw K x 5) x) x from rfl]
    unfold sub
    lib_ringz
  rw [e]; exact c

/-- **Pointwise positivity.** 0 ≤ x ≤ 1 ⇒ 0 ≤ x^{(2i)²} Q_{2i+1}(x). -/
theorem q_nonneg (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) :
    ∀ i, O.le K.zero (K.mul (pw K x ((2 * i) * (2 * i))) (qpoly K x i))
  | 0 => by
    have e : K.mul (pw K x ((2 * 0) * (2 * 0))) (qpoly K x 0)
        = K.mul (K.mul (castN K 2) (K.mul x (K.mul x x))) (sub K K.one x) := by
      unfold qpoly
      show K.mul K.one (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one))
        (K.mul K.zero (K.add K.zero K.one))) (pw K x 1)))) (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add (K.add K.zero K.zero) K.one) (K.add (K.add K.zero K.zero) K.one))) (K.mul (K.mul (K.mul K.one x) x) x)))
        (K.neg (K.mul (K.add (K.add K.zero K.zero) (K.add K.one K.one)) (K.mul (K.mul (K.mul (K.mul K.one x) x) x) x)))) = _
      unfold sub; lib_ringz
    rw [e]
    exact mul_nn K O (mul_nn K O (cast_nn K O 2) (mul_nn K O hx0 (mul_nn K O hx0 hx0))) (sub_nn K O x hx1)
  | 1 => by
    have e : K.mul (pw K x ((2 * 1) * (2 * 1))) (qpoly K x 1) = K.mul x (K.mul (K.mul x (K.mul x x)) (qpoly K x 1)) := by
      show K.mul (K.mul (K.mul (K.mul (K.mul K.one x) x) x) x) (qpoly K x 1) = _; lib_ring
    rw [e]; exact mul_nn K O hx0 (q3 K O h10 x hx0 hx1)
  | m + 2 => by
    have e : K.mul (pw K x ((2 * (m + 2)) * (2 * (m + 2)))) (qpoly K x (m + 2))
        = K.mul (pw K x (4 * m * m + 16 * m + 13)) (K.mul (K.mul x (K.mul x x)) (qpoly K x (m + 2))) := by
      rw [show (2 * (m + 2)) * (2 * (m + 2)) = (4 * m * m + 16 * m + 13) + 3 by lib_nat, LibChebPow.pw_add,
        show pw K x 3 = K.mul (K.mul (K.mul K.one x) x) x from rfl]
      lib_ring
    rw [e]; exact mul_nn K O (pw_nn' K O x hx0 _) (q5 K O h10 m x hx0 hx1)

/-- **Odd Gaussian sum is nonnegative.** 0 ≤ x ≤ 1 ⇒ 2M x^{(2M)²} ≤ Σ_{i<M} 2x^{k²}(1 − k²(1 − x²)), k = 2i + 1. -/
theorem oddsum_lower (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (M : Nat) :
    O.le (K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M)))) (ssum K (oddT K x) M) := by
  rw [tel K x M]
  have s := ssum_nn K O (fun i => K.mul (pw K x ((2 * i) * (2 * i))) (qpoly K x i)) M
    (fun i _ => q_nonneg K O h10 x hx0 hx1 i) M (Nat.le_refl M)
  have h := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M))))) s
  have e1 : K.add (K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M)))) K.zero
      = K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M))) := by lib_ring
  have e2 : K.add (K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M))))
        (ssum K (fun i => K.mul (pw K x ((2 * i) * (2 * i))) (qpoly K x i)) M)
      = K.add (ssum K (fun i => K.mul (pw K x ((2 * i) * (2 * i))) (qpoly K x i)) M)
        (K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M)))) := by lib_ring
  rw [e1, e2] at h; exact h

end Ord2

end LibThetaQPos

#print axioms LibThetaQPos.cert5
#print axioms LibThetaQPos.cert3
#print axioms LibThetaQPos.q_nonneg
#print axioms LibThetaQPos.oddsum_lower

#print axioms LibThetaQPos.tr3_D6
#print axioms LibThetaQPos.D6_eq
#print axioms LibThetaQPos.pw_one'
#print axioms LibThetaQPos.add_nn
#print axioms LibThetaQPos.mul_nn
#print axioms LibThetaQPos.cast_nn
#print axioms LibThetaQPos.one_le_add
#print axioms LibThetaQPos.ne_zero_of_one_le
#print axioms LibThetaQPos.one_le_six
#print axioms LibThetaQPos.sub_nn
#print axioms LibThetaQPos.cancel_r
#print axioms LibThetaQPos.D6_ge
#print axioms LibThetaQPos.core
#print axioms LibThetaQPos.castN_4m6
#print axioms LibThetaQPos.D6_DD
#print axioms LibThetaQPos.one_le_cast
#print axioms LibThetaQPos.pw_nn'
#print axioms LibThetaQPos.sq_nn
#print axioms LibThetaQPos.q5
#print axioms LibThetaQPos.q3
