/-
  ym/PosRatio — T45, cycle 45 (Lad2, any finite gauge group): partition-function ratios from positivity.

  Plaquette weights w i : fields → R (plaquette i of the list), bounded m ≤ w i c ≤ Mx with 0 ≤ m (for the Wilson
  action w = e^{β(Re tr U_p − d)}: m = e^{−2βd}, Mx = 1). Z(M) = Σ_c Π_{i ∈ M} w i c for a plaquette mask M.
    prodW_split     Π_M w = Π_{M \ X} w · Π_{M ∩ X} w
    prodW_ge        Π_Y w ≥ m^|Y|,   prodW_le   Π_Y w ≤ Mx^|Y|
    ratio_pos       Z(M \ X) · m^|M ∩ X| ≤ Z(M) ≤ Z(M \ X) · Mx^|M ∩ X|
  No GKS: this replaces Ratio.ratio for a general group, at the price of a factor (Mx/m)^|X| → 1 as β → 0.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.MeanZero
import ym.Ratio
import ym.Gap

namespace PosRatio

open YMChain LinkIntegral LinkFactor Indep Closure Factor Seeds Count Ratio

variable {R : Type} (K : DetChain.CRing R) {G : Type}

def prodW (w : Nat → List G → R) : Nat → List Bool → List G → R
  | _, [], _ => K.one
  | k, b :: M, c => K.mul (if b = true then w k c else K.one) (prodW w (k + 1) M c)

theorem prodW_split (w : Nat → List G → R) (c : List G) : ∀ (k : Nat) (M X : List Bool), M.length = X.length →
    prodW K w k M c = K.mul (prodW K w k (andB M (notB X)) c) (prodW K w k (andB M X) c)
  | _, [], _, _ => (K.one_mul _).symm
  | _, _ :: _, [], h => absurd h Nat.noConfusion
  | k, b :: M, x :: X, h => by
    show K.mul (if b = true then w k c else K.one) (prodW K w (k + 1) M c)
      = K.mul (K.mul (if (b && !x) = true then w k c else K.one) (prodW K w (k + 1) (andB M (notB X)) c))
          (K.mul (if (b && x) = true then w k c else K.one) (prodW K w (k + 1) (andB M X) c))
    rw [prodW_split w c (k + 1) M X (Nat.succ.inj h)]
    have mul4 : ∀ a b c d : R, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := fun a b c d => by
      rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]
    rw [mul4]
    congr 1
    cases b <;> cases x
    · show K.one = K.mul K.one K.one; rw [K.one_mul]
    · show K.one = K.mul K.one K.one; rw [K.one_mul]
    · show w k c = K.mul (w k c) K.one; rw [K.mul_comm, K.one_mul]
    · show w k c = K.mul K.one (w k c); rw [K.one_mul]

variable (O : ORing K)

theorem prodW_ge (w : Nat → List G → R) (m : R) (hm : O.le K.zero m) (h1 : O.le K.zero K.one) (hm1 : O.le m K.one)
    (hw : ∀ k c, O.le m (w k c)) (c : List G) : ∀ (k : Nat) (Y : List Bool),
    O.le (pwR K m (cnt Y)) (prodW K w k Y c)
  | _, [] => O.le_refl _
  | k, true :: Y => by
    show O.le (K.mul (pwR K m (cnt Y)) m) (K.mul (w k c) (prodW K w (k + 1) Y c))
    rw [K.mul_comm]
    exact Gap.mul_le_mul4 K O _ _ _ _ hm (AreaLower.pw_nn K O m hm h1 _)
      (O.le_trans _ _ _ (AreaLower.pw_nn K O m hm h1 _) (prodW_ge w m hm h1 hm1 hw c (k + 1) Y)) (hw k c)
      (prodW_ge w m hm h1 hm1 hw c (k + 1) Y)
  | k, false :: Y => by
    show O.le (pwR K m (cnt Y)) (K.mul K.one (prodW K w (k + 1) Y c))
    rw [K.one_mul]; exact prodW_ge w m hm h1 hm1 hw c (k + 1) Y

theorem prodW_nn (w : Nat → List G → R) (h1 : O.le K.zero K.one) (hw : ∀ k c, O.le K.zero (w k c)) (c : List G) :
    ∀ (k : Nat) (Y : List Bool), O.le K.zero (prodW K w k Y c)
  | _, [] => h1
  | k, b :: Y => O.mul_nonneg _ _ (by cases b; exact h1; exact hw k c) (prodW_nn w h1 hw c (k + 1) Y)

theorem prodW_le (w : Nat → List G → R) (Mx : R) (h1 : O.le K.zero K.one) (hM : O.le K.zero Mx)
    (hw0 : ∀ k c, O.le K.zero (w k c)) (hw : ∀ k c, O.le (w k c) Mx) (c : List G) : ∀ (k : Nat) (Y : List Bool),
    O.le (prodW K w k Y c) (pwR K Mx (cnt Y))
  | _, [] => O.le_refl _
  | k, true :: Y => by
    show O.le (K.mul (w k c) (prodW K w (k + 1) Y c)) (K.mul (pwR K Mx (cnt Y)) Mx)
    rw [K.mul_comm (pwR K Mx (cnt Y))]
    exact Gap.mul_le_mul4 K O _ _ _ _ (hw0 k c) (prodW_nn K O w h1 hw0 c (k + 1) Y)
      (AreaLower.pw_nn K O Mx hM h1 _) (hw k c) (prodW_le w Mx h1 hM hw0 hw c (k + 1) Y)
  | k, false :: Y => by
    show O.le (K.mul K.one (prodW K w (k + 1) Y c)) (pwR K Mx (cnt Y))
    rw [K.one_mul]; exact prodW_le w Mx h1 hM hw0 hw c (k + 1) Y

/-- **Ratio bounds from positivity.** -/
theorem ratio_pos (els : List G) (L : Nat) (w : Nat → List G → R) (m Mx : R) (h1 : O.le K.zero K.one)
    (hm : O.le K.zero m) (hm1 : O.le m K.one) (hMx : O.le K.zero Mx)
    (hwm : ∀ k c, O.le m (w k c)) (hwM : ∀ k c, O.le (w k c) Mx) (M X : List Bool) (hl : M.length = X.length) :
    O.le (K.mul (sumK K (prodW K w 0 (andB M (notB X))) (cfgs els L)) (pwR K m (cnt (andB M X))))
        (sumK K (prodW K w 0 M) (cfgs els L)) ∧
      O.le (sumK K (prodW K w 0 M) (cfgs els L))
        (K.mul (sumK K (prodW K w 0 (andB M (notB X))) (cfgs els L)) (pwR K Mx (cnt (andB M X)))) := by
  have hw0 : ∀ k c, O.le K.zero (w k c) := fun k c => O.le_trans _ _ _ hm (hwm k c)
  rw [sumK_mul, sumK_mul]
  constructor
  · refine MaskSum.sumK_le K O _ _ _ (fun c _ => ?_)
    rw [prodW_split K w c 0 M X hl]
    rw [K.mul_comm (prodW K w 0 (andB M (notB X)) c), K.mul_comm (prodW K w 0 (andB M (notB X)) c)]
    exact O.mul_le_mul_right _ _ _ (prodW_ge K O w m hm h1 hm1 hwm c 0 _) (prodW_nn K O w h1 hw0 c 0 _)
  · refine MaskSum.sumK_le K O _ _ _ (fun c _ => ?_)
    rw [prodW_split K w c 0 M X hl]
    rw [K.mul_comm (prodW K w 0 (andB M (notB X)) c), K.mul_comm (prodW K w 0 (andB M (notB X)) c)]
    exact O.mul_le_mul_right _ _ _ (prodW_le K O w Mx h1 hMx hw0 hwM c 0 _) (prodW_nn K O w h1 hw0 c 0 _)

end PosRatio

#print axioms PosRatio.prodW_split
#print axioms PosRatio.prodW_ge
#print axioms PosRatio.prodW_le
#print axioms PosRatio.ratio_pos
