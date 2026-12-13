/-
  ym/DimLev — T45C-CL1-G-c step 3′ (every compact group, any rank): the cone bound with the irreducibles grouped
  by level.  Irreducibles (l, j), j < n_l, at level l with dimension d_{l,j} ≥ 0, class functions |χ_{l,j}| ≤ d_{l,j},
  cone coefficients 0 ≤ a_{l,j} ≤ A d_{l,j} y^{m+l}.  If the level sums of squared dimensions grow at most
  geometrically, Σ_{j<n_l} d_{l,j}² ≤ B w^l (Weyl: polynomial growth, so any w > 1 with B large), and w y ≤ z with
  z + z ≤ 1, then
      |Σ_{l<Λ} Σ_{j<n_l} a_{l,j} χ_{l,j}|  ≤  A y^m (2B).
  This replaces the rank-one hypothesis of ym/DimGeo.
    sum_mul_r   Σ f_j c = (Σ f_j) c
    abs_sum     |x_l| ≤ c_l ⇒ |Σ x_l| ≤ Σ c_l
    lev_bd      one level: |Σ_j a_{l,j} χ_{l,j}| ≤ A y^m B z^l
    cone_lev    the bound above
  Lean 4 core only, no axioms.
-/
import ym.DimGeo
import ym.GapWilsonLim

namespace DimLev

open YMChain LinkIntegral ExpProdE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_mul_r (f : Nat → R) (c : R) : ∀ n, sumR K (fun j => K.mul (f j) c) n = K.mul (sumR K f n) c
  | 0 => by show K.zero = K.mul K.zero c; lib_ring
  | n + 1 => by
    show K.add (sumR K (fun j => K.mul (f j) c) n) (K.mul (f n) c) = K.mul (K.add (sumR K f n) (f n)) c
    rw [sum_mul_r f c n]
    generalize sumR K f n = s
    lib_ring

theorem abs_sum (x c : Nat → R) (h : ∀ l, O.le (K.neg (c l)) (x l) ∧ O.le (x l) (c l)) :
    ∀ n, O.le (K.neg (sumR K c n)) (sumR K x n) ∧ O.le (sumR K x n) (sumR K c n)
  | 0 => by
    refine ⟨?_, O.le_refl _⟩
    show O.le (K.neg K.zero) K.zero
    have e : K.neg K.zero = K.zero := by
      have := DetChain.add_neg' K K.zero; rw [DetChain.add_zero'] at this; exact this
    rw [e]; exact O.le_refl _
  | n + 1 => by
    obtain ⟨l, u⟩ := abs_sum x c h n
    constructor
    · show O.le (K.neg (K.add (sumR K c n) (c n))) (K.add (sumR K x n) (x n))
      rw [ConeGap.neg_add K]
      exact O.add_le_add _ _ _ _ l (h n).1
    · exact O.add_le_add _ _ _ _ u (h n).2

theorem lev_bd (h1 : O.le K.zero K.one) (A B w y z : R) (hA : O.le K.zero A) (hB : O.le K.zero B) (hy0 : O.le K.zero y)
    (hw0 : O.le K.zero w) (hwy : O.le (K.mul w y) z) (m l : Nat) (nl : Nat) (d a χ : Nat → R)
    (hd : ∀ j, O.le K.zero (d j)) (hdim : O.le (sumR K (fun j => K.mul (d j) (d j)) nl) (K.mul B (pwR K w l)))
    (ha0 : ∀ j, O.le K.zero (a j)) (ha : ∀ j, O.le (a j) (K.mul (K.mul A (d j)) (pwR K y (m + l))))
    (hχ : ∀ j, O.le (K.neg (d j)) (χ j) ∧ O.le (χ j) (d j)) :
    O.le (K.neg (K.mul (K.mul A (pwR K y m)) (K.mul B (pwR K z l)))) (sumR K (fun j => K.mul (a j) (χ j)) nl) ∧
      O.le (sumR K (fun j => K.mul (a j) (χ j)) nl) (K.mul (K.mul A (pwR K y m)) (K.mul B (pwR K z l))) := by
  obtain ⟨lo, up⟩ := ConeGapG.cone_tail K O A y m (fun _ => l) d a χ hd ha0 ha hχ nl
  have e1 : sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y l)) nl =
      K.mul (sumR K (fun j => K.mul (d j) (d j)) nl) (pwR K y l) :=
    sum_mul_r K (fun j => K.mul (d j) (d j)) (pwR K y l) nl
  rw [e1] at lo up
  have py := AreaLower.pw_nn K O y hy0 h1 l
  have b1 := O.mul_le_mul_right _ _ _ hdim py
  have wy0 : O.le K.zero (K.mul w y) := O.mul_nonneg _ _ hw0 hy0
  have pz := GapWilsonLim.pw_mono' K O h1 (K.mul w y) z wy0 hwy l
  rw [GKS2.pwR_mul] at pz
  have e2 : K.mul (K.mul B (pwR K w l)) (pwR K y l) = K.mul B (K.mul (pwR K w l) (pwR K y l)) := K.mul_assoc _ _ _
  rw [e2] at b1
  have b2 := O.mul_le_mul_right _ _ _ pz hB
  rw [K.mul_comm _ B, K.mul_comm _ B] at b2
  have X := O.le_trans _ _ _ b1 b2
  have pm := AreaLower.pw_nn K O y hy0 h1 m
  have X1 := O.mul_le_mul_right _ _ _ X pm
  rw [K.mul_comm _ (pwR K y m), K.mul_comm _ (pwR K y m)] at X1
  have X2 := O.mul_le_mul_right _ _ _ X1 hA
  rw [K.mul_comm _ A, K.mul_comm _ A] at X2
  have e3 : K.mul A (K.mul (pwR K y m) (K.mul B (pwR K z l))) = K.mul (K.mul A (pwR K y m)) (K.mul B (pwR K z l)) :=
    (K.mul_assoc _ _ _).symm
  rw [e3] at X2
  exact ⟨O.le_trans _ _ _ (ConeGap.neg_le K O _ _ X2) lo, O.le_trans _ _ _ up X2⟩

/-- **the cone bound grouped by level** -/
theorem cone_lev (h1 : O.le K.zero K.one) (A B w y z : R) (hA : O.le K.zero A) (hB : O.le K.zero B)
    (hy0 : O.le K.zero y) (hw0 : O.le K.zero w) (hz0 : O.le K.zero z) (hwy : O.le (K.mul w y) z)
    (hz : O.le (K.add z z) K.one) (m : Nat) (n : Nat → Nat) (d a χ : Nat → Nat → R)
    (hd : ∀ l j, O.le K.zero (d l j))
    (hdim : ∀ l, O.le (sumR K (fun j => K.mul (d l j) (d l j)) (n l)) (K.mul B (pwR K w l)))
    (ha0 : ∀ l j, O.le K.zero (a l j)) (ha : ∀ l j, O.le (a l j) (K.mul (K.mul A (d l j)) (pwR K y (m + l))))
    (hχ : ∀ l j, O.le (K.neg (d l j)) (χ l j) ∧ O.le (χ l j) (d l j)) (Λ : Nat) :
    O.le (K.neg (K.mul (K.mul A (pwR K y m)) (K.add B B)))
        (sumR K (fun l => sumR K (fun j => K.mul (a l j) (χ l j)) (n l)) Λ) ∧
      O.le (sumR K (fun l => sumR K (fun j => K.mul (a l j) (χ l j)) (n l)) Λ)
        (K.mul (K.mul A (pwR K y m)) (K.add B B)) := by
  obtain ⟨lo, up⟩ := abs_sum K O (fun l => sumR K (fun j => K.mul (a l j) (χ l j)) (n l))
    (fun l => K.mul (K.mul A (pwR K y m)) (K.mul B (pwR K z l)))
    (fun l => lev_bd K O h1 A B w y z hA hB hy0 hw0 hwy m l (n l) (d l) (a l) (χ l) (hd l) (hdim l) (ha0 l) (ha l) (hχ l)) Λ
  have e : ∀ L, sumR K (fun l => K.mul (K.mul A (pwR K y m)) (K.mul B (pwR K z l))) L =
      K.mul (K.mul A (pwR K y m)) (sumR K (fun l => K.mul B (pwR K z (0 + l))) L) := by
    intro L
    induction L with
    | zero => show K.zero = K.mul (K.mul A (pwR K y m)) K.zero; lib_ring
    | succ L ih =>
      show K.add (sumR K (fun l => K.mul (K.mul A (pwR K y m)) (K.mul B (pwR K z l))) L)
          (K.mul (K.mul A (pwR K y m)) (K.mul B (pwR K z L))) =
        K.mul (K.mul A (pwR K y m)) (K.add (sumR K (fun l => K.mul B (pwR K z (0 + l))) L) (K.mul B (pwR K z (0 + L))))
      rw [ih, Nat.zero_add]
      generalize sumR K (fun l => K.mul B (pwR K z (0 + l))) L = s
      lib_ring
  rw [e] at lo up
  have g := DimGeo.geo_sumB K O h1 B z hB hz0 hz Λ
  have Ay : O.le K.zero (K.mul A (pwR K y m)) := O.mul_nonneg _ _ hA (AreaLower.pw_nn K O y hy0 h1 m)
  have g1 := O.mul_le_mul_right _ _ _ g Ay
  rw [K.mul_comm _ (K.mul A (pwR K y m)), K.mul_comm _ (K.mul A (pwR K y m))] at g1
  exact ⟨O.le_trans _ _ _ (ConeGap.neg_le K O _ _ g1) lo, O.le_trans _ _ _ up g1⟩

end DimLev

#print axioms DimLev.sum_mul_r
#print axioms DimLev.abs_sum
#print axioms DimLev.lev_bd
#print axioms DimLev.cone_lev
