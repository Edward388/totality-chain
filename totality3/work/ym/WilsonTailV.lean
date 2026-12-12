/-
  ym/WilsonTailV — T45, G76b3: the Wilson VV polynomial inequality for every truncation Kk = K' + 2, given the
  explicit tail condition  Σ_{i ≤ K'+2} 2^{2s} y^s / ((s−1)!)² ≤ 1  (s = i + K' + 2):
      (m+1)(m+3)·Q₀₂ + (m+3)²·y·Q₂₂ ≤ (m+2)²·Q₁₁ + (m+2)(m+4)·y·Q₁₃,   Q_ab = ev(pL_a·pL_b)(y),
  for all m and y ≥ 0. Head: [Φ]₀ = δ = (m+2)/((m+2)!)² exactly; middle: WilsonVVR.vv_co; tail: each
  coefficient s ≥ Kk is ≤ δ·2^{2s}/((s−1)!)² by WilsonTailB, absorbed by WilsonTailS.sum_cmp.
  Lean 4 core only, no axioms.
-/
import ym.WilsonTailB
import ym.WilsonTailS
import ym.WilsonVVR
import ym.Projective
import ym.TopLC
import ym.Lagrange

namespace WilsonTailV

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp LibBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- a/A ≤ b/B from a·B ≤ b·A -/
theorem frac_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a A b B : Nat) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : a * B ≤ b * A) : O.le (K.mul (cN K a) (F.inv (cN K A))) (K.mul (cN K b) (F.inv (cN K B))) := by
  have pA := pos_of_ge_one K O h1 h10 A hA
  have pB := pos_of_ge_one K O h1 h10 B hB
  have P0 := O.mul_nonneg _ _ pA.1 pB.1
  have Pne : K.mul (cN K A) (cN K B) ≠ K.zero := by
    rw [← cN_mul K]; exact (pos_of_ge_one K O h1 h10 _ (Nat.mul_le_mul hA hB)).2
  refine GridQ.cancel K O F _ _ _ P0 Pne ?_
  have iA := F.mul_inv _ pA.2
  have iB := F.mul_inv _ pB.2
  have le := cN_mono K O h1 _ _ h
  rw [cN_mul K, cN_mul K] at le
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ le (TripleE.le_of_eq' K O _ _ ?_))
  · rw [show K.mul (K.mul (cN K A) (cN K B)) (K.mul (cN K a) (F.inv (cN K A)))
        = K.mul (K.mul (cN K A) (F.inv (cN K A))) (K.mul (cN K a) (cN K B)) by lib_ring, iA]
    lib_ring
  · rw [show K.mul (K.mul (cN K A) (cN K B)) (K.mul (cN K b) (F.inv (cN K B)))
        = K.mul (K.mul (cN K B) (F.inv (cN K B))) (K.mul (cN K b) (cN K A)) by lib_ring, iB]
    lib_ring

/-- a/A + d/B ≤ c/Cc from (a·B + d·A)·Cc ≤ c·(A·B) -/
theorem frac_add_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a A d B c Cc : Nat) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hC : 1 ≤ Cc) (h : (a * B + d * A) * Cc ≤ c * (A * B)) :
    O.le (K.add (K.mul (cN K a) (F.inv (cN K A))) (K.mul (cN K d) (F.inv (cN K B))))
      (K.mul (cN K c) (F.inv (cN K Cc))) := by
  have pA := pos_of_ge_one K O h1 h10 A hA
  have pB := pos_of_ge_one K O h1 h10 B hB
  have pC := pos_of_ge_one K O h1 h10 Cc hC
  have P0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pA.1 pB.1) pC.1
  have Pne : K.mul (K.mul (cN K A) (cN K B)) (cN K Cc) ≠ K.zero := by
    rw [← cN_mul K, ← cN_mul K]
    exact (pos_of_ge_one K O h1 h10 _ (Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC)).2
  refine GridQ.cancel K O F _ _ _ P0 Pne ?_
  have iA := F.mul_inv _ pA.2
  have iB := F.mul_inv _ pB.2
  have iC := F.mul_inv _ pC.2
  have le := cN_mono K O h1 _ _ h
  rw [cN_mul K, cN_add K, cN_mul K, cN_mul K, cN_mul K c, cN_mul K A] at le
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ le (TripleE.le_of_eq' K O _ _ ?_))
  · rw [show K.mul (K.mul (K.mul (cN K A) (cN K B)) (cN K Cc))
          (K.add (K.mul (cN K a) (F.inv (cN K A))) (K.mul (cN K d) (F.inv (cN K B))))
        = K.add (K.mul (K.mul (cN K A) (F.inv (cN K A))) (K.mul (K.mul (cN K a) (cN K B)) (cN K Cc)))
            (K.mul (K.mul (cN K B) (F.inv (cN K B))) (K.mul (K.mul (cN K d) (cN K A)) (cN K Cc))) by lib_ring, iA, iB]
    lib_ring
  · rw [show K.mul (K.mul (K.mul (cN K A) (cN K B)) (cN K Cc)) (K.mul (cN K c) (F.inv (cN K Cc)))
        = K.mul (K.mul (cN K Cc) (F.inv (cN K Cc))) (K.mul (cN K c) (K.mul (cN K A) (cN K B))) by lib_ring, iC]
    lib_ring

/-- shifted coefficients -/
def sh (f : Nat → R) : Nat → R
  | 0 => K.zero
  | s + 1 => f s

theorem shift_sum (f : Nat → R) (y : R) : ∀ N,
    K.mul y (sumN K (fun T => K.mul (f T) (pwR K y T)) N) = sumN K (fun s => K.mul (sh K f s) (pwR K y s)) (N + 1)
  | 0 => by
    show K.mul y K.zero = K.add K.zero (K.mul K.zero K.one)
    lib_ring
  | N + 1 => by
    show K.mul y (K.add (sumN K (fun T => K.mul (f T) (pwR K y T)) N) (K.mul (f N) (pwR K y N)))
      = K.add (sumN K (fun s => K.mul (sh K f s) (pwR K y s)) (N + 1)) (K.mul (f N) (K.mul (pwR K y N) y))
    rw [← shift_sum f y N]
    lib_ring

/-- coefficients of products of truncated Wilson series are nonnegative -/
theorem co_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a b Kk T : Nat) :
    O.le K.zero (co K (mulL K (WilsonTuranF.pL K O F a Kk) (WilsonTuranF.pL K O F b Kk)) T) := by
  have pnn : ∀ c j, O.le K.zero (co K (WilsonTuranF.pL K O F c Kk) j) := fun c j => by
    cases Nat.lt_or_ge j Kk with
    | inl hj =>
      rw [WilsonTuranF.co_pL_in K O F c Kk j hj]
      unfold WilsonTuranF.α
      have hD := WilsonTuranF.fpos K O h1 h10 j (c + j + 1)
      exact F.inv_pos _ hD.1 hD.2
    | inr hj => rw [WilsonTuranF.co_pL_out K O F c Kk j hj]; exact O.le_refl _
  rw [co_mulL]
  have z := WilsonTuranF.anti_zero_diag K T (fun _ _ => K.zero) (fun _ _ _ => rfl)
  rw [← z]
  exact WilsonTailB.anti_mono K O T _ _ (fun j k _ => O.mul_nonneg _ _ (pnn a j) (pnn b k))

theorem co_zero (a b Kk : Nat) (hK : 1 ≤ Kk) :
    co K (mulL K (WilsonTuranF.pL K O F a Kk) (WilsonTuranF.pL K O F b Kk)) 0
      = K.mul (WilsonTuranF.α K O F a 0) (WilsonTuranF.α K O F b 0) := by
  rw [co_mulL]
  show K.mul (co K (WilsonTuranF.pL K O F a Kk) 0) (co K (WilsonTuranF.pL K O F b Kk) 0) = _
  rw [WilsonTuranF.co_pL_in K O F a Kk 0 hK, WilsonTuranF.co_pL_in K O F b Kk 0 hK]

/-- the exact head: (m+1)(m+3)α(m,0)α(m+2,0) + (m+2)/((m+2)!)² ≤ (m+2)²α(m+1,0)² -/
theorem head0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (m : Nat) :
    O.le (K.add (K.mul (cN K ((m + 1) * (m + 3))) (K.mul (WilsonTuranF.α K O F m 0) (WilsonTuranF.α K O F (m + 2) 0)))
        (K.mul (cN K (m + 2)) (F.inv (cN K (fact (m + 2) * fact (m + 2))))))
      (K.mul (cN K ((m + 2) * (m + 2))) (K.mul (WilsonTuranF.α K O F (m + 1) 0) (WilsonTuranF.α K O F (m + 1) 0))) := by
  unfold WilsonTuranF.α
  have p0 := WilsonTuranF.fpos K O h1 h10 0 (m + 0 + 1)
  have p2 := WilsonTuranF.fpos K O h1 h10 0 (m + 2 + 0 + 1)
  have p1 := WilsonTuranF.fpos K O h1 h10 0 (m + 1 + 0 + 1)
  rw [← Projective.inv_mul K O F _ _ p0.2 p2.2, ← Projective.inv_mul K O F _ _ p1.2 p1.2, ← cN_mul K, ← cN_mul K]
  have f1 : 1 ≤ fact 0 * fact (m + 0 + 1) * (fact 0 * fact (m + 2 + 0 + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (fact_pos _) (fact_pos _)) (Nat.mul_le_mul (fact_pos _) (fact_pos _))
  have f2 : 1 ≤ fact (m + 2) * fact (m + 2) := Nat.mul_le_mul (fact_pos _) (fact_pos _)
  have f3 : 1 ≤ fact 0 * fact (m + 1 + 0 + 1) * (fact 0 * fact (m + 1 + 0 + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (fact_pos _) (fact_pos _)) (Nat.mul_le_mul (fact_pos _) (fact_pos _))
  refine O.le_trans _ _ _ (frac_add_le K O F h1 h10 _ _ _ _ ((m + 2) * (m + 2)) _ f1 f2 f3 ?_) (O.le_refl _)
  apply Nat.le_of_eq
  rw [show fact (m + 2 + 0 + 1) = fact (m + 1) * (m + 2) * (m + 3) from rfl,
    show fact (m + 1 + 0 + 1) = fact (m + 1) * (m + 2) from rfl, show fact (m + 0 + 1) = fact (m + 1) from rfl,
    show fact 0 = 1 from rfl]
  lib_nat

/-- the left identity of nat_tail with independent atoms (a, b, c, d) = (m+1, m+2, m+3, r+2) -/
theorem eL_atoms (a b c d Q Fm Gr : Nat) :
    (a * c * (Q * 2 * 2) * (Gr * Gr * (Fm * b * c * (Fm * b * c)))
      + c * c * Q * (Gr * d * (Gr * d) * (b * (Fm * (Fm * b * c)))))
      * (Fm * b * (Fm * b) * (Gr * Gr))
      = (Q * (Fm * Fm * Fm * Fm) * (Gr * Gr * Gr * Gr) * (b * b * b * b) * (c * c * c)) * (4 * a + d * d) := by lib_nat

/-- the right identity of nat_tail with independent atoms -/
theorem eR_atoms (b c d Q Fm Gr : Nat) :
    b * (Q * 2 * 2) * (Gr * d * (Gr * d) * (b * (Fm * (Fm * b * c))) * (Gr * Gr * (Fm * b * c * (Fm * b * c))))
      = (Q * (Fm * Fm * Fm * Fm) * (Gr * Gr * Gr * Gr) * (b * b * b * b) * (c * c * c)) * (4 * b * (d * d)) := by lib_nat

/-- the Nat comparison behind one tail coefficient (s = r + 2) -/
theorem nat_tail (m r C1 C2 : Nat) (hC1 : C1 ≤ 2 ^ ((r + 2) + (r + 2))) (hC2 : C2 ≤ 2 ^ ((r + 1) + (r + 1))) :
    ((m + 1) * (m + 3) * C1 * (fact (r + 1) * fact (r + 1) * (fact (m + 3) * fact (m + 3)))
      + (m + 3) * (m + 3) * C2 * (fact (r + 2) * fact (r + 2) * ((m + 2) * (fact (m + 1) * fact (m + 3)))))
      * (fact (m + 2) * fact (m + 2) * (fact (r + 1) * fact (r + 1)))
    ≤ (m + 2) * 2 ^ ((r + 2) + (r + 2))
      * (fact (r + 2) * fact (r + 2) * ((m + 2) * (fact (m + 1) * fact (m + 3)))
        * (fact (r + 1) * fact (r + 1) * (fact (m + 3) * fact (m + 3)))) := by
  have hP : 2 ^ ((r + 2) + (r + 2)) = 2 ^ ((r + 1) + (r + 1)) * 2 * 2 := by
    rw [show (r + 2) + (r + 2) = (r + 1) + (r + 1) + 2 by lib_nat]; rfl
  rw [hP] at hC1 ⊢
  rw [show fact (r + 2) = fact (r + 1) * (r + 2) from rfl, show fact (m + 3) = fact (m + 1) * (m + 2) * (m + 3) from rfl,
    show fact (m + 2) = fact (m + 1) * (m + 2) from rfl]
  generalize 2 ^ ((r + 1) + (r + 1)) = Q at hC1 hC2 ⊢
  generalize fact (m + 1) = Fm
  generalize fact (r + 1) = Gr
  have W1 := Nat.mul_le_mul_left ((m + 1) * (m + 3)) hC1
  have W2 := Nat.mul_le_mul_left ((m + 3) * (m + 3)) hC2
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.mul_le_mul_right (Gr * Gr * (Fm * (m + 2) * (m + 3) * (Fm * (m + 2) * (m + 3)))) W1)
    (Nat.mul_le_mul_right (Gr * (r + 2) * (Gr * (r + 2)) * ((m + 2) * (Fm * (Fm * (m + 2) * (m + 3))))) W2))) ?_
  have eL := eL_atoms (m + 1) (m + 2) (m + 3) (r + 2) Q Fm Gr
  have eR := eR_atoms (m + 2) (m + 3) (r + 2) Q Fm Gr
  refine Nat.le_trans (Nat.le_of_eq eL) (Nat.le_trans ?_ (Nat.le_of_eq eR.symm))
  exact Nat.mul_le_mul_left _ (by lib_nat_le)

/-- c·x ≤ c·y -/
theorem lmul (c x y : R) (hc : O.le K.zero c) (h : O.le x y) : O.le (K.mul c x) (K.mul c y) := by
  have := O.mul_le_mul_right _ _ c h hc
  rw [K.mul_comm x, K.mul_comm y] at this; exact this

/-- **one tail coefficient** (s = r + 2): L_s ≤ δ·2^{2s}/((s−1)!)²·y^s, δ = (m+2)/((m+2)!)² -/
theorem tail_term (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (m Kk r : Nat) (y : R) (hy : O.le K.zero y) :
    O.le (K.add (K.mul (cN K ((m + 1) * (m + 3)))
          (K.mul (co K (mulL K (WilsonTuranF.pL K O F m Kk) (WilsonTuranF.pL K O F (m + 2) Kk)) (r + 2)) (pwR K y (r + 2))))
        (K.mul (cN K ((m + 3) * (m + 3)))
          (K.mul (co K (mulL K (WilsonTuranF.pL K O F (m + 2) Kk) (WilsonTuranF.pL K O F (m + 2) Kk)) (r + 1)) (pwR K y (r + 2)))))
      (K.mul (K.mul (cN K (m + 2)) (F.inv (cN K (fact (m + 2) * fact (m + 2)))))
        (K.mul (K.mul (cN K (2 ^ ((r + 2) + (r + 2)))) (F.inv (cN K (fact (r + 1) * fact (r + 1))))) (pwR K y (r + 2)))) := by
  have b02 := WilsonTailB.co02_le K O F h1 h10 m Kk (r + 2) (Nat.succ_le_succ (Nat.zero_le _))
  have b22 := WilsonTailB.co22_le K O F h1 h10 m Kk (r + 1)
  have py := AreaLower.pw_nn K O y hy h1 (r + 2)
  have c1 := cN_nn K O h1 ((m + 1) * (m + 3))
  have c2 := cN_nn K O h1 ((m + 3) * (m + 3))
  have X1 : 1 ≤ fact (r + 2) * fact (r + 2) * ((m + 2) * (fact (m + 1) * fact (m + 3))) :=
    Nat.mul_le_mul (Nat.mul_le_mul (fact_pos _) (fact_pos _))
      (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.mul_le_mul (fact_pos _) (fact_pos _)))
  have X2 : 1 ≤ fact (r + 1) * fact (r + 1) * (fact (m + 3) * fact (m + 3)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (fact_pos _) (fact_pos _)) (Nat.mul_le_mul (fact_pos _) (fact_pos _))
  have DG : 1 ≤ fact (m + 2) * fact (m + 2) * (fact (r + 1) * fact (r + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (fact_pos _) (fact_pos _)) (Nat.mul_le_mul (fact_pos _) (fact_pos _))
  have fr := frac_add_le K O F h1 h10 _ _ _ _ ((m + 2) * 2 ^ ((r + 2) + (r + 2))) _ X1 X2 DG
    (nat_tail m r _ _ (WilsonTailB.C_le_pow ((r + 2) + (r + 2)) (r + 2)) (WilsonTailB.C_le_pow ((r + 1) + (r + 1)) (r + 1)))
  have s1 := O.add_le_add _ _ _ _ (lmul K O _ _ _ c1 b02) (lmul K O _ _ _ c2 b22)
  have e1 : K.add (K.mul (cN K ((m + 1) * (m + 3))) (K.mul (cN K (C ((r + 2) + (r + 2)) (r + 2)))
        (F.inv (cN K (fact (r + 2) * fact (r + 2) * ((m + 2) * (fact (m + 1) * fact (m + 3))))))))
      (K.mul (cN K ((m + 3) * (m + 3))) (K.mul (cN K (C ((r + 1) + (r + 1)) (r + 1)))
        (F.inv (cN K (fact (r + 1) * fact (r + 1) * (fact (m + 3) * fact (m + 3)))))))
      = K.add (K.mul (cN K ((m + 1) * (m + 3) * C ((r + 2) + (r + 2)) (r + 2)))
          (F.inv (cN K (fact (r + 2) * fact (r + 2) * ((m + 2) * (fact (m + 1) * fact (m + 3)))))))
        (K.mul (cN K ((m + 3) * (m + 3) * C ((r + 1) + (r + 1)) (r + 1)))
          (F.inv (cN K (fact (r + 1) * fact (r + 1) * (fact (m + 3) * fact (m + 3)))))) := by
    rw [cN_mul K ((m + 1) * (m + 3)), cN_mul K ((m + 3) * (m + 3))]
    lib_ring
  have s2 := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ e1) fr)) py
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · have pD := WilsonTuranF.fpos K O h1 h10 (m + 2) (m + 2)
    have pG := WilsonTuranF.fpos K O h1 h10 (r + 1) (r + 1)
    rw [cN_mul K (m + 2), cN_mul K (fact (m + 2) * fact (m + 2)), Projective.inv_mul K O F _ _ pD.2 pG.2]
    lib_ring

/-- **Wilson VV polynomial inequality at truncation Kk = K' + 2, given the explicit tail condition** -/
theorem vv_poly (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (m K' : Nat) (y : R) (hy : O.le K.zero y)
    (htail : O.le (sumN K (fun i => K.mul (K.mul (cN K (2 ^ ((i + K' + 2) + (i + K' + 2))))
        (F.inv (cN K (fact (i + K' + 1) * fact (i + K' + 1))))) (pwR K y (i + K' + 2))) (K' + 3)) K.one) :
    O.le (K.add (K.mul (cN K ((m + 1) * (m + 3)))
          (ev K (mulL K (WilsonTuranF.pL K O F m (K' + 2)) (WilsonTuranF.pL K O F (m + 2) (K' + 2))) y))
        (K.mul (cN K ((m + 3) * (m + 3)))
          (K.mul y (ev K (mulL K (WilsonTuranF.pL K O F (m + 2) (K' + 2)) (WilsonTuranF.pL K O F (m + 2) (K' + 2))) y))))
      (K.add (K.mul (cN K ((m + 2) * (m + 2)))
          (ev K (mulL K (WilsonTuranF.pL K O F (m + 1) (K' + 2)) (WilsonTuranF.pL K O F (m + 1) (K' + 2))) y))
        (K.mul (cN K ((m + 2) * (m + 4)))
          (K.mul y (ev K (mulL K (WilsonTuranF.pL K O F (m + 1) (K' + 2)) (WilsonTuranF.pL K O F (m + 3) (K' + 2))) y)))) := by
  generalize eq02 : co K (mulL K (WilsonTuranF.pL K O F m (K' + 2)) (WilsonTuranF.pL K O F (m + 2) (K' + 2))) = q02
  have ev02 : ev K (mulL K (WilsonTuranF.pL K O F m (K' + 2)) (WilsonTuranF.pL K O F (m + 2) (K' + 2))) y
      = sumN K (fun T => K.mul (q02 T) (pwR K y T)) (2 * (K' + 2) + 1) := by
    rw [← eq02]; exact WilsonTuranF.ev_co K y _ _ (fun T hT => WilsonTuranF.co_hi K O F _ _ _ T (Nat.le_of_succ_le hT))
  have ev11 : ev K (mulL K (WilsonTuranF.pL K O F (m + 1) (K' + 2)) (WilsonTuranF.pL K O F (m + 1) (K' + 2))) y
      = sumN K (fun T => K.mul (co K (mulL K (WilsonTuranF.pL K O F (m + 1) (K' + 2)) (WilsonTuranF.pL K O F (m + 1) (K' + 2))) T)
          (pwR K y T)) (2 * (K' + 2) + 1) :=
    WilsonTuranF.ev_co K y _ _ (fun T hT => WilsonTuranF.co_hi K O F _ _ _ T (Nat.le_of_succ_le hT))
  have ev22 : K.mul y (ev K (mulL K (WilsonTuranF.pL K O F (m + 2) (K' + 2)) (WilsonTuranF.pL K O F (m + 2) (K' + 2))) y)
      = sumN K (fun s => K.mul (sh K (co K (mulL K (WilsonTuranF.pL K O F (m + 2) (K' + 2))
          (WilsonTuranF.pL K O F (m + 2) (K' + 2)))) s) (pwR K y s)) (2 * (K' + 2) + 1) := by
    rw [WilsonTuranF.ev_co K y _ (2 * (K' + 2)) (WilsonTuranF.co_hi K O F _ _ _)]
    exact shift_sum K _ y _
  have ev13 : K.mul y (ev K (mulL K (WilsonTuranF.pL K O F (m + 1) (K' + 2)) (WilsonTuranF.pL K O F (m + 3) (K' + 2))) y)
      = sumN K (fun s => K.mul (sh K (co K (mulL K (WilsonTuranF.pL K O F (m + 1) (K' + 2))
          (WilsonTuranF.pL K O F (m + 3) (K' + 2)))) s) (pwR K y s)) (2 * (K' + 2) + 1) := by
    rw [WilsonTuranF.ev_co K y _ (2 * (K' + 2)) (WilsonTuranF.co_hi K O F _ _ _)]
    exact shift_sum K _ y _
  rw [ev02, ev11, ev22, ev13, ← sumN_mul K, ← sumN_mul K, ← sumN_mul K, ← sumN_mul K, ← sumN_add K, ← sumN_add K,
    show 2 * (K' + 2) + 1 = (K' + 3) + (K' + 2) by lib_nat]
  have hδ : O.le K.zero (K.mul (cN K (m + 2)) (F.inv (cN K (fact (m + 2) * fact (m + 2))))) := by
    have p := WilsonTuranF.fpos K O h1 h10 (m + 2) (m + 2)
    exact O.mul_nonneg _ _ (cN_nn K O h1 _) (F.inv_pos _ p.1 p.2)
  have hK : 1 ≤ K' + 2 := Nat.succ_le_succ (Nat.zero_le _)
  have cnn := fun a b T => co_nn K O F h1 h10 a b (K' + 2) T
  have py := fun s => AreaLower.pw_nn K O y hy h1 s
  refine WilsonTailS.sum_cmp K O _ _ (K.mul (cN K (m + 2)) (F.inv (cN K (fact (m + 2) * fact (m + 2))))) (K' + 2) (K' + 3) hK ?_ ?_ ?_ ?_
  · -- head
    show O.le (K.add (K.add (K.mul (cN K ((m + 1) * (m + 3))) (K.mul (q02 0) K.one))
        (K.mul (cN K ((m + 3) * (m + 3))) (K.mul K.zero K.one))) _)
      (K.add (K.mul (cN K ((m + 2) * (m + 2)))
        (K.mul (co K (mulL K (WilsonTuranF.pL K O F (m + 1) (K' + 2)) (WilsonTuranF.pL K O F (m + 1) (K' + 2))) 0) K.one))
        (K.mul (cN K ((m + 2) * (m + 4))) (K.mul K.zero K.one)))
    rw [← eq02, co_zero K O F _ _ _ hK, co_zero K O F _ _ _ hK]
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ (head0 K O F h1 h10 m) (TripleE.le_of_eq' K O _ _ ?_))
    · lib_ring
    · lib_ring
  · -- middle
    intro s hs1 hs
    cases s with
    | zero => exact absurd hs1 (Nat.not_succ_le_zero 0)
    | succ T =>
      have v := WilsonVVR.vv_co K O F h1 h10 m (K' + 2) T hs
      rw [eq02] at v
      have w := O.mul_le_mul_right _ _ _ v (py (T + 1))
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
      · show K.add (K.mul (cN K ((m + 1) * (m + 3))) (K.mul (q02 (T + 1)) (pwR K y (T + 1))))
            (K.mul (cN K ((m + 3) * (m + 3))) (K.mul (co K (mulL K (WilsonTuranF.pL K O F (m + 2) (K' + 2))
              (WilsonTuranF.pL K O F (m + 2) (K' + 2))) T) (pwR K y (T + 1)))) = _
        lib_ring
      · show _ = K.add (K.mul (cN K ((m + 2) * (m + 2))) (K.mul (co K (mulL K (WilsonTuranF.pL K O F (m + 1) (K' + 2))
              (WilsonTuranF.pL K O F (m + 1) (K' + 2))) (T + 1)) (pwR K y (T + 1))))
            (K.mul (cN K ((m + 2) * (m + 4))) (K.mul (co K (mulL K (WilsonTuranF.pL K O F (m + 1) (K' + 2))
              (WilsonTuranF.pL K O F (m + 3) (K' + 2))) T) (pwR K y (T + 1))))
        lib_ring
  · -- R ≥ 0
    intro s
    have sh13 : O.le K.zero (sh K (co K (mulL K (WilsonTuranF.pL K O F (m + 1) (K' + 2))
        (WilsonTuranF.pL K O F (m + 3) (K' + 2)))) s) := by
      cases s with
      | zero => exact O.le_refl _
      | succ T => exact cnn _ _ T
    exact TopLC.add_nn K O _ _ (O.mul_nonneg _ _ (cN_nn K O h1 _) (O.mul_nonneg _ _ (cnn _ _ s) (py s)))
      (O.mul_nonneg _ _ (cN_nn K O h1 _) (O.mul_nonneg _ _ sh13 (py s)))
  · -- tail
    refine O.le_trans _ _ _ (Lagrange.sum_le_lt K O _ (fun i => K.mul (K.mul (cN K (m + 2)) (F.inv (cN K (fact (m + 2) * fact (m + 2)))))
        (K.mul (K.mul (cN K (2 ^ ((i + K' + 2) + (i + K' + 2)))) (F.inv (cN K (fact (i + K' + 1) * fact (i + K' + 1)))))
          (pwR K y (i + K' + 2)))) (K' + 3) (fun i _ => ?_)) ?_
    · have tt := tail_term K O F h1 h10 m (K' + 2) (i + K') y hy
      rw [eq02] at tt
      exact tt
    · rw [sumN_mul K]
      have := lmul K O _ _ _ hδ htail
      rw [show K.mul (K.mul (cN K (m + 2)) (F.inv (cN K (fact (m + 2) * fact (m + 2))))) K.one
        = K.mul (cN K (m + 2)) (F.inv (cN K (fact (m + 2) * fact (m + 2)))) by lib_ring] at this
      exact this

end WilsonTailV

#print axioms WilsonTailV.frac_le
#print axioms WilsonTailV.frac_add_le
#print axioms WilsonTailV.shift_sum
#print axioms WilsonTailV.co_nn
#print axioms WilsonTailV.co_zero
#print axioms WilsonTailV.head0
#print axioms WilsonTailV.eL_atoms
#print axioms WilsonTailV.eR_atoms
#print axioms WilsonTailV.nat_tail
#print axioms WilsonTailV.lmul
#print axioms WilsonTailV.tail_term
#print axioms WilsonTailV.vv_poly
