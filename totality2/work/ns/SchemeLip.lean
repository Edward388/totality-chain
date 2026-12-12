/-
  ns/SchemeLip.lean — T37 cycle 925 (goal G614b): continuous dependence for the projected semi-implicit 3D Galerkin
  scheme NS3DScheme.sch, over any ordered field (ℚ included). For two solutions a, b (same parameters, initial data
  a0, b0), with D_t = Σ_{p<N} |a_{t,p} − b_{t,p}|², E^a_t, E^b_t their energies and K_k = Σ_{q<N} |k_q|²:
    D_{t+1} ≤ (1 + h + (h + h²) · 2ι² K_k N² (E^a_t + E^b_t)) · D_t.
  With NS3DScheme.global (E ≤ 2E_0) this gives D_t ≤ ρ^t D_0 on the bounded horizon: discrete uniqueness and
  Lipschitz dependence on the data for every truncation.

  Lean 4 core plus ns/NS3DScheme (sch), ns/StepStab3 (comb_sub, sum_stab), ns/ForceLip (lip_mode),
  ns/ForceSum (rl, lsum_rl, lsum_const), ns/ForcedCN (ne_of_one_add via GoodModesQ).
-/
import ns.NS3DScheme
import ns.StepStab3
import ns.ForceLip

namespace SchemeLip
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin LerayProj GalerkinForce ProjStep ForceSum
  NS3DScheme StepStab3 ForceLip GoodModesQ

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sumN_const (c : R) : ∀ N, sumN K (fun _ => c) N = K.mul (castN K N) c
  | 0 => by show K.zero = K.mul K.zero c; lib_ring
  | N + 1 => by
    show K.add (sumN K (fun _ => c) N) c = K.mul (K.add K.one (castN K N)) c
    rw [sumN_const c N]; lib_ring

include O

theorem diff_step (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)
    (δ : Nat → Nat → Nat → R) (ι h : R) (k : Nat → V3 R) (x κ : Nat → R) (N : Nat) (a0 b0 : Nat → V3 R)
    (hx : ∀ p, O.nn (x p)) (hh : O.nn h) (hκ : ∀ p, O.nn (κ p)) (hκk : ∀ p, K.mul (dot3 K (k p) (k p)) (κ p) = K.one)
    (hδ : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one) (t : Nat) :
    Le K O.toCone (sumN K (fun p => dot3 K (sub3 K (sch K inv δ ι h k x κ N a0 (t + 1) p) (sch K inv δ ι h k x κ N b0 (t + 1) p))
        (sub3 K (sch K inv δ ι h k x κ N a0 (t + 1) p) (sch K inv δ ι h k x κ N b0 (t + 1) p))) N)
      (K.mul (K.add (K.add K.one h) (K.mul (K.add h (K.mul h h)) (K.mul (K.mul (K.add K.one K.one)
          (K.mul (K.mul ι ι) (K.mul (sumN K (fun q => dot3 K (k q) (k q)) N) (K.mul (castN K N) (castN K N)))))
          (K.add (sumN K (fun p => dot3 K (sch K inv δ ι h k x κ N a0 t p) (sch K inv δ ι h k x κ N a0 t p)) N)
            (sumN K (fun p => dot3 K (sch K inv δ ι h k x κ N b0 t p) (sch K inv δ ι h k x κ N b0 t p)) N)))))
        (sumN K (fun p => dot3 K (sub3 K (sch K inv δ ι h k x κ N a0 t p) (sch K inv δ ι h k x κ N b0 t p))
          (sub3 K (sch K inv δ ι h k x κ N a0 t p) (sch K inv δ ι h k x κ N b0 t p))) N)) := by
  generalize ha : sch K inv δ ι h k x κ N a0 t = a
  generalize hb : sch K inv δ ι h k x κ N b0 t = b
  have hι : ∀ p, K.mul (K.add K.one (x p)) (inv (K.add K.one (x p))) = K.one :=
    fun p => mul_inv _ (ne_of_one_add K O h10 (x p) (hx p))
  let G : Nat → V3 R := fun p => sub3 K (proj K (κ p) (k p) (Nl K (rl N) δ ι k a a p)) (proj K (κ p) (k p) (Nl K (rl N) δ ι k b b p))
  have step : ∀ p, sub3 K (sch K inv δ ι h k x κ N a0 (t + 1) p) (sch K inv δ ι h k x κ N b0 (t + 1) p)
      = comb K (inv (K.add K.one (x p))) (x p) h (sub3 K (a p) (b p)) (G p) := by
    intro p
    show sub3 K (comb K (inv (K.add K.one (x p))) (x p) h (sch K inv δ ι h k x κ N a0 t p)
        (proj K (κ p) (k p) (Nl K (rl N) δ ι k (sch K inv δ ι h k x κ N a0 t) (sch K inv δ ι h k x κ N a0 t) p)))
      (comb K (inv (K.add K.one (x p))) (x p) h (sch K inv δ ι h k x κ N b0 t p)
        (proj K (κ p) (k p) (Nl K (rl N) δ ι k (sch K inv δ ι h k x κ N b0 t) (sch K inv δ ι h k x κ N b0 t) p))) = _
    rw [ha, hb, comb_sub]
  rw [sumN_ext K _ _ (fun p => by rw [step p]) N]
  have s1 := sum_stab K O.toCone (fun p => inv (K.add K.one (x p))) x h (fun p => sub3 K (a p) (b p)) G hx hh hι N
  -- Σ_r |G_r|² ≤ N · (2ι²(D K_k)(N E_a) + 2ι²(E_b K_k)(N D))
  have s2 := sum_le K O.toCone _ _ (fun r => lip_mode K O.toCone (rl N) δ ι k a b (κ r) r hδ (hκ r) (hκk r)) N
  rw [lsum_const, lsum_const] at s2
  repeat rw [lsum_rl] at s2
  rw [sumN_const] at s2
  have s3 := le_mul_nn K O.toCone (K.add h (K.mul h h)) _ _ (O.nn_add _ _ hh (O.nn_sq h)) s2
  have s4 := le_trans' K O.toCone _ _ _ s1 (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) s3)
  refine le_trans' K O.toCone _ _ _ s4 ⟨K.zero, O.nn_zero, ?_⟩
  generalize sumN K (fun p => dot3 K (sub3 K (a p) (b p)) (sub3 K (a p) (b p))) N = D
  generalize sumN K (fun q => dot3 K (k q) (k q)) N = Kk
  generalize sumN K (fun p => dot3 K (a p) (a p)) N = Ea
  generalize sumN K (fun p => dot3 K (b p) (b p)) N = Eb
  generalize castN K N = n
  lib_ring

/-- Discrete Gronwall: D_{t+1} ≤ c_t D_t with 0 ≤ c_t ≤ ρ, D_t ≥ 0 ⇒ D_t ≤ ρ^t D_0 for t ≤ T. -/
theorem gronwall (D c : Nat → R) (ρ : R) (T : Nat) (hD : ∀ t, O.nn (D t)) (hcn : ∀ t, O.nn (c t))
    (hc : ∀ t, t < T → Le K O.toCone (c t) ρ) (st : ∀ t, t < T → Le K O.toCone (D (t + 1)) (K.mul (c t) (D t))) :
    ∀ t, t ≤ T → Le K O.toCone (D t) (K.mul (pw K ρ t) (D 0))
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add (D 0) K.zero = K.mul K.one (D 0); lib_ring⟩
  | t + 1, ht => by
    have ih := gronwall D c ρ T hD hcn hc st t (Nat.le_of_lt ht)
    have ρnn : O.nn ρ := by
      cases hc t ht with
      | intro w hw => rw [← hw.2]; exact O.nn_add _ _ (hcn t) hw.1
    cases st t ht with
    | intro w1 hw1 => cases hc t ht with
      | intro w2 hw2 => cases ih with
        | intro w3 hw3 =>
          refine ⟨K.add w1 (K.add (K.mul w2 (D t)) (K.mul ρ w3)),
            O.nn_add _ _ hw1.1 (O.nn_add _ _ (O.nn_mul _ _ hw2.1 (hD t)) (O.nn_mul _ _ ρnn hw3.1)), ?_⟩
          show K.add (D (t + 1)) (K.add w1 (K.add (K.mul w2 (D t)) (K.mul ρ w3))) = K.mul (K.mul (pw K ρ t) ρ) (D 0)
          have e1 := hw1.2; have e2 := hw2.2; have e3 := hw3.2
          calc K.add (D (t + 1)) (K.add w1 (K.add (K.mul w2 (D t)) (K.mul ρ w3)))
              = K.add (K.add (D (t + 1)) w1) (K.add (K.mul w2 (D t)) (K.mul ρ w3)) := by lib_ring
            _ = K.add (K.mul (c t) (D t)) (K.add (K.mul w2 (D t)) (K.mul ρ w3)) := by rw [e1]
            _ = K.add (K.mul (K.add (c t) w2) (D t)) (K.mul ρ w3) := by lib_ring
            _ = K.add (K.mul ρ (D t)) (K.mul ρ w3) := by rw [e2]
            _ = K.mul ρ (K.add (D t) w3) := by lib_ring
            _ = K.mul ρ (K.mul (pw K ρ t) (D 0)) := by rw [e3]
            _ = _ := by lib_ring

/-- **Lipschitz dependence on the data** for the projected 3D scheme, on the horizon of NS3DScheme.global. -/
theorem lipschitz (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)
    (δ : Nat → Nat → Nat → R) (ι h : R) (k : Nat → V3 R) (x κ : Nat → R) (N T : Nat) (a0 b0 : Nat → V3 R)
    (hx : ∀ p, O.nn (x p)) (hh : O.nn h) (hκ : ∀ p, O.nn (κ p)) (hκk : ∀ p, K.mul (dot3 K (k p) (k p)) (κ p) = K.one)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ y : R, K.add y y = K.zero → y = K.zero)
    (ha0 : ∀ p, dot3 K (k p) (a0 p) = K.zero) (hb0 : ∀ p, dot3 K (k p) (b0 p) = K.zero)
    (smalla : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul (K.mul (K.mul h h)
        (K.mul (sumN K (fun r => K.add (x r) (K.add K.one K.one)) N)
          (K.mul (K.mul (K.mul ι ι) (sumN K (fun q => dot3 K (k q) (k q)) N)) (castN K N))))
        (sumN K (fun p => dot3 K (a0 p) (a0 p)) N))) K.one)
    (smallb : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul (K.mul (K.mul h h)
        (K.mul (sumN K (fun r => K.add (x r) (K.add K.one K.one)) N)
          (K.mul (K.mul (K.mul ι ι) (sumN K (fun q => dot3 K (k q) (k q)) N)) (castN K N))))
        (sumN K (fun p => dot3 K (b0 p) (b0 p)) N))) K.one) :
    ∀ t, t ≤ T → Le K O.toCone
      (sumN K (fun p => dot3 K (sub3 K (sch K inv δ ι h k x κ N a0 t p) (sch K inv δ ι h k x κ N b0 t p))
        (sub3 K (sch K inv δ ι h k x κ N a0 t p) (sch K inv δ ι h k x κ N b0 t p))) N)
      (K.mul (pw K (K.add (K.add K.one h) (K.mul (K.add h (K.mul h h)) (K.mul (K.mul (K.add K.one K.one)
          (K.mul (K.mul ι ι) (K.mul (sumN K (fun q => dot3 K (k q) (k q)) N) (K.mul (castN K N) (castN K N)))))
          (K.add (K.add (sumN K (fun p => dot3 K (a0 p) (a0 p)) N) (sumN K (fun p => dot3 K (a0 p) (a0 p)) N))
            (K.add (sumN K (fun p => dot3 K (b0 p) (b0 p)) N) (sumN K (fun p => dot3 K (b0 p) (b0 p)) N)))))) t)
        (sumN K (fun p => dot3 K (sub3 K (a0 p) (b0 p)) (sub3 K (a0 p) (b0 p))) N)) := by
  have hδ : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one := fun p q r =>
    (htri p q r).elim Or.inl (fun h => Or.inr h.1)
  have ga := NS3DScheme.global K O inv mul_inv h10 δ ι h k x κ N T a0 hx hκ hκk htri hsym h2 ha0 smalla
  have gb := NS3DScheme.global K O inv mul_inv h10 δ ι h k x κ N T b0 hx hκ hκk htri hsym h2 hb0 smallb
  have Qnn : O.nn (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (sumN K (fun q => dot3 K (k q) (k q)) N)
      (K.mul (castN K N) (castN K N))))) :=
    O.nn_mul _ _ (O.nn_add _ _ (StepStab.one_nn K O.toCone) (StepStab.one_nn K O.toCone))
      (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (sumN_nn K O.toCone _ (fun q => ForceBound.dot3_nn K O.toCone (k q)) N)
        (O.nn_mul _ _ (castN_nn K O N) (castN_nn K O N))))
  have hhh : O.nn (K.add h (K.mul h h)) := O.nn_add _ _ hh (O.nn_sq h)
  have h1h : O.nn (K.add K.one h) := O.nn_add _ _ (StepStab.one_nn K O.toCone) hh
  generalize hQ : K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (sumN K (fun q => dot3 K (k q) (k q)) N)
      (K.mul (castN K N) (castN K N)))) = Q at Qnn ⊢
  refine gronwall K O _ (fun t => K.add (K.add K.one h) (K.mul (K.add h (K.mul h h)) (K.mul Q
      (K.add (sumN K (fun p => dot3 K (sch K inv δ ι h k x κ N a0 t p) (sch K inv δ ι h k x κ N a0 t p)) N)
        (sumN K (fun p => dot3 K (sch K inv δ ι h k x κ N b0 t p) (sch K inv δ ι h k x κ N b0 t p)) N))))) _ T
    (fun t => sumN_nn K O.toCone _ (fun p => ForceBound.dot3_nn K O.toCone _) N)
    (fun t => O.nn_add _ _ h1h (O.nn_mul _ _ hhh (O.nn_mul _ _ Qnn (O.nn_add _ _
      (sumN_nn K O.toCone _ (fun p => ForceBound.dot3_nn K O.toCone _) N) (sumN_nn K O.toCone _ (fun p => ForceBound.dot3_nn K O.toCone _) N)))))
    (fun t ht => le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) (le_mul_nn K O.toCone _ _ _ hhh
      (le_mul_nn K O.toCone _ _ _ Qnn (le_add' K O.toCone _ _ _ _ (ga t (Nat.le_of_lt ht)) (gb t (Nat.le_of_lt ht))))))
    (fun t _ => ?_)
  have d := diff_step K O inv mul_inv h10 δ ι h k x κ N a0 b0 hx hh hκ hκk hδ t
  rw [hQ] at d
  exact d

end Gen

end SchemeLip

#print axioms SchemeLip.sumN_const
#print axioms SchemeLip.diff_step
#print axioms SchemeLip.gronwall
#print axioms SchemeLip.lipschitz
