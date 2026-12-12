/-
  ym/N0Close — T45, G78m 6f-A′-1d: the closing algebra of the n = 0 size comparison (pure ordered-ring algebra).
  Inputs (A = ϑ₃(x), A₂ = ϑ₃(x²), A₄, A₈; X = x², v = 1 − X; b = ϑ₄(x), b′ = Σ(−1)^c c² x^{c²};
  a′ = Σ c² x^{c²}, U′ = Σ 2c² x^{2c²}; S = A A₂² A₄⁴ A₈⁴, β″ = A A₂ A₄² β′):
    S b ≤ A₈⁴ β                                     (ThetaBound3.th4_bound3 at x, times A₈⁴)
    −T ≤ S (A b′),  T = β″U′ + U′β″ + S E + a′ A₈⁴ β  (ThetaDBound3.th4d_scaled)
    v a′ ≤ A,  (1 − X²) U′ ≤ 2 A₂                    (N0Aux.mom_le at x and x²)
    core: 4 A₂²A₄² β′ + (2 + v) A₈⁴ β + 2v A₂²A₄⁴A₈⁴ E ≤ S · W · v   (i.e. A A₄² A₈⁴ W v ≳ 4β′ + 3β)
  Output:  0 ≤ W + (1 + X) b′ − b      (with N0Link.n0_low: Σ_{m<J} pairT x m ≥ 0, i.e. R_0 ≥ R_1)
  Proof: v (S A W − (1+X) T − A A₈⁴ β) = A·(core gap) + 2β″(2A₂ − (1−X²)U′) + S E v (1 − X)
         + A₈⁴ β ((2A − 2v a′) + v a′ (1 − X)), every bracket ≥ 0.
  Lean 4 core only, no axioms.
-/
import ym.ThetaLow
import ym.AltSum

namespace N0Close

open YMChain

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem nn_add (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) := by
  have := O.add_le_add _ _ _ _ ha hb
  rw [K.zero_add] at this
  exact this

theorem le_eq (a b : R) (h : a = b) : O.le a b := by rw [h]; exact O.le_refl _

theorem nn_sub (a b : R) (h : O.le b a) : O.le K.zero (K.add a (K.neg b)) := AltSum.le_sub K O _ _ h

/-- **closing step** -/
theorem close (A A2 A4 A8 W X b bp ap Up β β' E : R)
    (hA : O.le K.zero A) (hA2 : O.le K.zero A2) (hA4 : O.le K.zero A4) (hA8 : O.le K.zero A8)
    (hW : O.le K.zero W) (hX0 : O.le K.zero X) (hX1 : O.le X K.one)
    (hβ : O.le K.zero β) (hβ' : O.le K.zero β') (hE : O.le K.zero E) (hap : O.le K.zero ap) (hUp : O.le K.zero Up)
    (hm1 : O.le (K.mul (K.add K.one (K.neg X)) ap) A)
    (hm2 : O.le (K.mul (K.add K.one (K.neg (K.mul X X))) Up) (K.add A2 A2))
    (hb : O.le (K.mul (K.mul (K.mul A (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4)))) (K.mul (K.mul A8 A8) (K.mul A8 A8))) b)
      (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) β))
    (hd : O.le (K.neg (K.add (K.add (K.add
          (K.mul (K.mul (K.mul A (K.mul A2 (K.mul A4 A4))) β') Up) (K.mul Up (K.mul (K.mul A (K.mul A2 (K.mul A4 A4))) β')))
          (K.mul (K.mul (K.mul A (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4)))) (K.mul (K.mul A8 A8) (K.mul A8 A8))) E))
          (K.mul ap (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) β))))
        (K.mul (K.mul (K.mul A (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4)))) (K.mul (K.mul A8 A8) (K.mul A8 A8))) (K.mul A bp)))
    (hcore : O.le (K.add (K.add
          (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) β')))
          (K.mul (K.add (K.add K.one K.one) (K.add K.one (K.neg X))) (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) β)))
          (K.mul (K.add (K.add K.one (K.neg X)) (K.add K.one (K.neg X)))
            (K.mul (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4))) (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) E))))
        (K.mul (K.mul (K.mul A (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4)))) (K.mul (K.mul A8 A8) (K.mul A8 A8)))
          (K.mul W (K.add K.one (K.neg X)))))
    (hv : K.add K.one (K.neg X) ≠ K.zero)
    (hSA : K.mul (K.mul (K.mul A (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4)))) (K.mul (K.mul A8 A8) (K.mul A8 A8))) A ≠ K.zero) :
    O.le K.zero (K.add (K.add W (K.mul (K.add K.one X) bp)) (K.neg b)) := by
  have hv0 : O.le K.zero (K.add K.one (K.neg X)) := nn_sub K O _ _ hX1
  have h1X : O.le K.zero (K.add K.one X) := O.le_trans _ _ _ hv0 (by
    apply ThetaLow.le_of_sub K O
    rw [show K.add (K.add K.one X) (K.neg (K.add K.one (K.neg X))) = K.add X X by lib_ring]
    exact nn_add K O _ _ hX0 hX0)
  -- nonnegative atoms
  have p2 := O.mul_nonneg _ _ hA2 hA2
  have p4 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hA4 hA4) (O.mul_nonneg _ _ hA4 hA4)
  have p8 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hA8 hA8) (O.mul_nonneg _ _ hA8 hA8)
  have hS : O.le K.zero (K.mul (K.mul A (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4)))) (K.mul (K.mul A8 A8) (K.mul A8 A8))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ hA (O.mul_nonneg _ _ p2 p4)) p8
  have hB'' : O.le K.zero (K.mul (K.mul A (K.mul A2 (K.mul A4 A4))) β') :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ hA (O.mul_nonneg _ _ hA2 (O.mul_nonneg _ _ hA4 hA4))) hβ'
  -- the four brackets
  have k0 := O.mul_nonneg _ _ hA (nn_sub K O _ _ hcore)
  have k1 := O.mul_nonneg _ _ (nn_add K O _ _ hB'' hB'') (nn_sub K O _ _ hm2)
  have k2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hS hE) (O.mul_nonneg _ _ hv0 (nn_sub K O _ _ hX1))
  have k3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ p8 hβ)
    (nn_add K O _ _ (nn_sub K O _ _ (O.add_le_add _ _ _ _ hm1 hm1)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hv0 hap) (nn_sub K O _ _ hX1)))
  have ksum := nn_add K O _ _ (nn_add K O _ _ k0 k1) (nn_add K O _ _ k2 k3)
  -- v · (S A W − (1+X) T − A A₈⁴ β) ≥ 0
  generalize hS' : K.mul (K.mul A (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4)))) (K.mul (K.mul A8 A8) (K.mul A8 A8)) = S at hb hd hSA hS k2 ksum hcore k0
  generalize hT : K.add (K.add (K.add
          (K.mul (K.mul (K.mul A (K.mul A2 (K.mul A4 A4))) β') Up) (K.mul Up (K.mul (K.mul A (K.mul A2 (K.mul A4 A4))) β')))
          (K.mul S E)) (K.mul ap (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) β)) = T at hd
  have eq : K.add (K.add (K.mul A (K.add (K.mul S
          (K.mul W (K.add K.one (K.neg X))))
        (K.neg (K.add (K.add
          (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) β')))
          (K.mul (K.add (K.add K.one K.one) (K.add K.one (K.neg X))) (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) β)))
          (K.mul (K.add (K.add K.one (K.neg X)) (K.add K.one (K.neg X)))
            (K.mul (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4))) (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) E)))))))
        (K.mul (K.add (K.mul (K.mul A (K.mul A2 (K.mul A4 A4))) β') (K.mul (K.mul A (K.mul A2 (K.mul A4 A4))) β'))
          (K.add (K.add A2 A2) (K.neg (K.mul (K.add K.one (K.neg (K.mul X X))) Up)))))
        (K.add (K.mul (K.mul S E) (K.mul (K.add K.one (K.neg X)) (K.add K.one (K.neg X))))
          (K.mul (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) β)
            (K.add (K.add (K.add A A) (K.neg (K.add (K.mul (K.add K.one (K.neg X)) ap) (K.mul (K.add K.one (K.neg X)) ap))))
              (K.mul (K.mul (K.add K.one (K.neg X)) ap) (K.add K.one (K.neg X))))))
      = K.mul (K.add K.one (K.neg X)) (K.add (K.add (K.mul (K.mul S A) W) (K.neg (K.mul (K.add K.one X) T)))
          (K.neg (K.mul A (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) β)))) := by
    rw [← hT, ← hS']
    lib_ring
  rw [eq] at ksum
  -- cancel v
  have r0 : O.le K.zero (K.add (K.add (K.mul (K.mul S A) W) (K.neg (K.mul (K.add K.one X) T)))
      (K.neg (K.mul A (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) β)))) := by
    apply O.pos_cancel _ _ _ hv0 hv
    exact O.le_trans _ _ _ (le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ ksum (le_eq K O _ _ (by lib_ring)))
  -- S A Z ≥ r0-quantity
  have d1 := O.mul_le_mul_right _ _ _ hd h1X
  have d2 := O.mul_le_mul_right _ _ _ hb hA
  have tot := O.add_le_add _ _ _ _ r0 (O.add_le_add _ _ _ _ (nn_sub K O _ _ d1) (nn_sub K O _ _ d2))
  rw [K.zero_add, K.zero_add] at tot
  apply O.pos_cancel _ _ _ (O.mul_nonneg _ _ hS hA) hSA
  rw [show K.mul K.zero (K.mul S A) = K.zero by lib_ring]
  exact O.le_trans _ _ _ tot (le_eq K O _ _ (by lib_ring))

end N0Close

#print axioms N0Close.nn_add
#print axioms N0Close.le_eq
#print axioms N0Close.close
