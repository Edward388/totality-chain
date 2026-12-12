/-
  ym/Monotone — T45, cycle 25 (ℤ₂, any dimension, any finite lattice): ⟨W⟩ is nondecreasing in each plaquette coupling.

  Weights 1 + t_q U_q with 0 ≤ t_q ≤ 1. Raising one coupling t → t' (t ≤ t' ≤ 1, t² ≠ 1) multiplies the weight of that
  plaquette by a + b U_q with a = 1 − t t', b = t' − t ≥ 0:
    expand        (1 + tU)(a + bU) = (a + tb) + (b + ta)U         (U² = 1)
    coeff0/1      a + tb = 1 − t²,  b + ta = (1 − t²) t'
    reweight      (1 + tU)(a + bU) = (1 − t²)(1 + t'U)
    coupling_monotone   N_W(t) · Z(t') ≤ N_W(t') · Z(t),  i.e. ⟨W⟩_t ≤ ⟨W⟩_t'   (GKS II, GKS2.monotone_plaquette)
  With PlaqLower/AreaLower: every Wilson loop expectation is a nondecreasing function of β = artanh t on every finite
  lattice; the infinite-volume limits along increasing β exist by monotonicity once the volume limit is taken.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AreaLower

namespace Monotone

open YMChain LinkIntegral GKS StrongZ2 WilsonBound PlaqLower

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem expand (t a b U : R) (hU : K.mul U U = K.one) :
    K.mul (K.add K.one (K.mul t U)) (K.add a (K.mul b U))
      = K.add (K.add a (K.mul t b)) (K.mul (K.add b (K.mul t a)) U) := by
  rw [DetChain.right_distrib, K.one_mul, K.distrib (K.mul t U) a (K.mul b U)]
  have h1 : K.mul (K.mul t U) a = K.mul (K.mul t a) U := by
    rw [K.mul_assoc, K.mul_comm U a, ← K.mul_assoc]
  have h2 : K.mul (K.mul t U) (K.mul b U) = K.mul t b := by
    rw [K.mul_assoc, swap3 K U b U, hU, K.mul_comm b K.one, K.one_mul]
  rw [h1, h2, DetChain.right_distrib K b (K.mul t a) U, K.add_comm (K.mul (K.mul t a) U) (K.mul t b), DetChain.add_mid4]

theorem coeff0 (t t' : R) :
    K.add (K.add K.one (K.neg (K.mul t t'))) (K.mul t (K.add t' (K.neg t))) = K.add K.one (K.neg (K.mul t t)) := by
  rw [K.distrib, mul_neg_r K, K.add_assoc, ← K.add_assoc (K.neg (K.mul t t')) (K.mul t t'), DetChain.add_neg', K.zero_add]

theorem coeff1 (t t' : R) :
    K.add (K.add t' (K.neg t)) (K.mul t (K.add K.one (K.neg (K.mul t t'))))
      = K.mul (K.add K.one (K.neg (K.mul t t))) t' := by
  rw [K.distrib, mul_neg_r K, K.mul_comm t K.one, K.one_mul, K.add_assoc, ← K.add_assoc (K.neg t) t,
    DetChain.add_neg', K.zero_add, DetChain.right_distrib, K.one_mul, DetChain.neg_mul_left, K.mul_assoc]

theorem reweight (t t' U : R) (hU : K.mul U U = K.one) :
    K.mul (K.add K.one (K.mul t U)) (K.add (K.add K.one (K.neg (K.mul t t'))) (K.mul (K.add t' (K.neg t)) U))
      = K.mul (K.add K.one (K.neg (K.mul t t))) (K.add K.one (K.mul t' U)) := by
  rw [expand K t _ _ U hU, coeff0, coeff1, K.distrib (K.add K.one (K.neg (K.mul t t))) K.one (K.mul t' U),
    K.mul_comm (K.add K.one (K.neg (K.mul t t))) K.one, K.one_mul, K.mul_assoc]

theorem mono_sq (n : List Nat) (c : List Bool) : K.mul (mono K n c) (mono K n c) = K.one := by
  cases mono_pm K n c with
  | inl h => rw [h, K.one_mul]
  | inr h => rw [h]; exact negone_sq K

/-- **⟨W⟩ is nondecreasing in a plaquette coupling.** -/
theorem coupling_monotone (h1 : O.le K.zero K.one) (L : Nat) (P : List (List Nat × R × R))
    (hP : ∀ x, memL x P → x.1.length = L ∧ O.le K.zero x.2.2 ∧ O.le x.2.2 x.2.1)
    (nW q : List Nat) (hW : nW.length = L) (hq : q.length = L) (t t' : R) (ht0 : O.le K.zero t)
    (ht1 : O.le t K.one) (htt : O.le t t') (hc : K.add K.one (K.neg (K.mul t t)) ≠ K.zero) :
    O.le (K.mul (sumK K (fun c => K.mul (mono K nW c) (prodQ' K ((q, K.one, t) :: P) c)) (bools L))
                (sumK K (prodQ' K ((q, K.one, t') :: P)) (bools L)))
         (K.mul (sumK K (fun c => K.mul (mono K nW c) (prodQ' K ((q, K.one, t') :: P) c)) (bools L))
                (sumK K (prodQ' K ((q, K.one, t) :: P)) (bools L))) := by
  let c0 := K.add K.one (K.neg (K.mul t t))
  have hP0 : ∀ x, memL x ((q, K.one, t) :: P) → x.1.length = L ∧ O.le K.zero x.2.2 ∧ O.le x.2.2 x.2.1 :=
    fun x hx => by
      cases hx with
      | inl e => rw [e]; exact ⟨hq, ht0, ht1⟩
      | inr e => exact hP x e
  have hb : O.le K.zero (K.add t' (K.neg t)) := by
    have := O.add_le_add _ _ _ _ htt (O.le_refl (K.neg t))
    rw [K.add_neg] at this
    exact this
  have m := GKS2.monotone_plaquette K O h1 L ((q, K.one, t) :: P) hP0 nW q hW hq
    (K.add K.one (K.neg (K.mul t t'))) (K.add t' (K.neg t)) hb
  have pw : ∀ c, K.mul (prodQ' K ((q, K.one, t) :: P) c)
      (K.add (K.add K.one (K.neg (K.mul t t'))) (K.mul (K.add t' (K.neg t)) (mono K q c)))
      = K.mul c0 (prodQ' K ((q, K.one, t') :: P) c) := fun c => by
    show K.mul (K.mul (K.add K.one (K.mul t (mono K q c))) (prodQ' K P c)) _
      = K.mul c0 (K.mul (K.add K.one (K.mul t' (mono K q c))) (prodQ' K P c))
    rw [K.mul_assoc, K.mul_comm (prodQ' K P c), ← K.mul_assoc, reweight K t t' _ (mono_sq K q c), K.mul_assoc]
  have eZ : sumK K (fun c => K.mul (prodQ' K ((q, K.one, t) :: P) c)
      (K.add (K.add K.one (K.neg (K.mul t t'))) (K.mul (K.add t' (K.neg t)) (mono K q c)))) (bools L)
      = K.mul c0 (sumK K (prodQ' K ((q, K.one, t') :: P)) (bools L)) := by
    rw [mul_sumK]
    exact sumK_ext K _ _ pw _
  have eN : sumK K (fun c => K.mul (K.mul (mono K nW c) (prodQ' K ((q, K.one, t) :: P) c))
      (K.add (K.add K.one (K.neg (K.mul t t'))) (K.mul (K.add t' (K.neg t)) (mono K q c)))) (bools L)
      = K.mul c0 (sumK K (fun c => K.mul (mono K nW c) (prodQ' K ((q, K.one, t') :: P) c)) (bools L)) := by
    rw [mul_sumK]
    exact sumK_ext K _ _ (fun c => by rw [K.mul_assoc, pw c, swap3 K]) _
  rw [eZ, eN] at m
  have hc0 : O.le K.zero c0 := by
    have := O.add_le_add _ _ _ _ (AreaLower.tt_le_one K O t ht0 ht1) (O.le_refl (K.neg (K.mul t t)))
    rw [K.add_neg] at this
    exact this
  apply O.pos_cancel _ _ c0 hc0 hc
  have e1 : ∀ X Y : R, K.mul (K.mul X Y) c0 = K.mul X (K.mul c0 Y) := fun X Y => by
    rw [K.mul_assoc, K.mul_comm Y c0]
  rw [e1, e1]
  rw [K.mul_comm c0 (sumK K (fun c => K.mul (mono K nW c) (prodQ' K ((q, K.one, t') :: P) c)) (bools L))] at m
  rw [K.mul_assoc] at m
  exact m

end Monotone

#print axioms Monotone.expand
#print axioms Monotone.coeff0
#print axioms Monotone.coeff1
#print axioms Monotone.reweight
#print axioms Monotone.mono_sq
#print axioms Monotone.coupling_monotone
