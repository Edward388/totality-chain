/-
  hodge/LoClamp.lean — HODGE goal HC-T1c-e4e (onto, lower case, the clamped end): for a Gaussian rational u in the
  lower region (|u₁| + |u₂| ≥ |u|², i.e. |1/u|₁ ≥ 1) and a unit direction d with ρ = Re(u d) ≥ 0, ι = Im(u d), the
  l¹ norm c = |d₁| + |d₂| satisfies
    key        U c ≥ (ρ − |ι|) L₁                (U = |u|², L₁ = |u₁| + |u₂|; from U d = ū (u d))
    clamp_sq   c² ≤ U  ⇒  (c − ρ)² ≤ ι²
    clamp      c² ≤ U  ⇒  |u − c d̄|² ≤ 2 ι²     (the wedge of [u : 1] and the equator point [c d̄ : 1])
  Lean 4 core plus hodge/LoDir4, hodge/QAbs. Proofs by hand.
-/
import hodge.LoDir4
import hodge.QAbs

namespace LoClamp
open Open.HodgeF LibRat Open.RQ P1OctBox QBle LoWedge LoDir1 LoDir2 LoDir4 BisIn QAbs LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

theorem abs_cases (x : Q) : (absQ x = x ∧ ratPos.nn x) ∨ (absQ x = N x ∧ ratPos.nn (N x)) := by
  cases x with
  | mk num den dp red =>
    cases num with
    | ofNat n => exact Or.inl ⟨rfl, ⟨n, rfl⟩⟩
    | negSucc n => exact Or.inr ⟨rfl, abs_nn ⟨Int.negSucc n, den, dp, red⟩⟩

theorem two_nn (x : Q) (h : ratPos.nn x) : ratPos.nn (A x x) := ratPos.nn_add _ _ h h

theorem zero_eq' (x : Q) (e : x = ratR.zero) : ratPos.nn x := by
  rw [e]
  exact ratPos.nn_zero

/-- |x| ≥ x and |x| ≥ −x. -/
theorem abs_ge (x : Q) : ratPos.nn (A (absQ x) (N x)) ∧ ratPos.nn (A (absQ x) x) := by
  cases abs_cases x with
  | inl h =>
    rw [h.1]
    refine ⟨zero_eq' _ (by lib_ring), ?_⟩
    exact two_nn x h.2
  | inr h =>
    rw [h.1]
    refine ⟨?_, zero_eq' _ (by lib_ring)⟩
    exact two_nn (N x) h.2

/-- |a||b| ≥ ab and |a||b| ≥ −ab. -/
theorem abs_mul_ge (a b : Q) :
    ratPos.nn (A (M (absQ a) (absQ b)) (N (M a b))) ∧ ratPos.nn (A (M (absQ a) (absQ b)) (M a b)) := by
  cases abs_cases a with
  | inl ha =>
    cases abs_cases b with
    | inl hb =>
      rw [ha.1, hb.1]
      exact ⟨zero_eq' _ (by lib_ring), two_nn _ (ratPos.nn_mul _ _ ha.2 hb.2)⟩
    | inr hb =>
      rw [ha.1, hb.1]
      refine ⟨?_, zero_eq' _ (by lib_ring)⟩
      have e : A (M a (N b)) (N (M a b)) = A (M a (N b)) (M a (N b)) := by lib_ring
      rw [e]
      exact two_nn _ (ratPos.nn_mul _ _ ha.2 hb.2)
  | inr ha =>
    cases abs_cases b with
    | inl hb =>
      rw [ha.1, hb.1]
      refine ⟨?_, zero_eq' _ (by lib_ring)⟩
      have e : A (M (N a) b) (N (M a b)) = A (M (N a) b) (M (N a) b) := by lib_ring
      rw [e]
      exact two_nn _ (ratPos.nn_mul _ _ ha.2 hb.2)
    | inr hb =>
      rw [ha.1, hb.1]
      refine ⟨zero_eq' _ (by lib_ring), ?_⟩
      have e : A (M (N a) (N b)) (M a b) = A (M (N a) (N b)) (M (N a) (N b)) := by lib_ring
      rw [e]
      exact two_nn _ (ratPos.nn_mul _ _ ha.2 hb.2)

/-- **The key inequality** U c ≥ (ρ − |ι|) L₁. -/
theorem key (u d : GQ) :
    ratPos.nn (A (M (nd u) (A (absQ d.1) (absQ d.2)))
      (N (M (A (rho u d) (N (absQ (iota u d)))) (A (absQ u.1) (absQ u.2))))) := by
  have g1 := abs_ge d.1
  have g2 := abs_ge d.2
  have m1 := abs_mul_ge (iota u d) u.1
  have m2 := abs_mul_ge (iota u d) u.2
  have hU : ratPos.nn (nd u) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have c1 := abs_cases u.1
  have c2 := abs_cases u.2
  revert g1 g2 m1 m2 c1 c2
  generalize absQ d.1 = D1
  generalize absQ d.2 = D2
  generalize absQ (iota u d) = J
  generalize absQ u.1 = A1
  generalize absQ u.2 = A2
  intro g1 g2 m1 m2 c1 c2
  cases c1 with
  | inl h1 =>
    have hA1 : A1 = u.1 := h1.1
    cases c2 with
    | inl h2 =>
      have hA2 : A2 = u.2 := h2.1
      have e : A (M (nd u) (A D1 D2)) (N (M (A (rho u d) (N J)) (A A1 A2)))
          = A (A (M (nd u) (A D1 (N d.1))) (M (nd u) (A D2 d.2))) (A (A (M J A1) (N (M (iota u d) u.1))) (A (M J A2) (M (iota u d) u.2))) := by
        rw [hA1, hA2]
        unfold nd rho iota
        lib_ring
      rw [e]
      exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hU g1.1) (ratPos.nn_mul _ _ hU g2.2)) (ratPos.nn_add _ _ m1.1 m2.2)
    | inr h2 =>
      have hA2 : A2 = N u.2 := h2.1
      have e : A (M (nd u) (A D1 D2)) (N (M (A (rho u d) (N J)) (A A1 A2)))
          = A (A (M (nd u) (A D1 (N d.1))) (M (nd u) (A D2 (N d.2)))) (A (A (M J A1) (M (iota u d) u.1)) (A (M J A2) (M (iota u d) u.2))) := by
        rw [hA1, hA2]
        unfold nd rho iota
        lib_ring
      rw [e]
      exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hU g1.1) (ratPos.nn_mul _ _ hU g2.1)) (ratPos.nn_add _ _ m1.2 m2.2)
  | inr h1 =>
    have hA1 : A1 = N u.1 := h1.1
    cases c2 with
    | inl h2 =>
      have hA2 : A2 = u.2 := h2.1
      have e : A (M (nd u) (A D1 D2)) (N (M (A (rho u d) (N J)) (A A1 A2)))
          = A (A (M (nd u) (A D1 d.1)) (M (nd u) (A D2 d.2))) (A (A (M J A1) (N (M (iota u d) u.1))) (A (M J A2) (N (M (iota u d) u.2)))) := by
        rw [hA1, hA2]
        unfold nd rho iota
        lib_ring
      rw [e]
      exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hU g1.2) (ratPos.nn_mul _ _ hU g2.2)) (ratPos.nn_add _ _ m1.1 m2.1)
    | inr h2 =>
      have hA2 : A2 = N u.2 := h2.1
      have e : A (M (nd u) (A D1 D2)) (N (M (A (rho u d) (N J)) (A A1 A2)))
          = A (A (M (nd u) (A D1 d.1)) (M (nd u) (A D2 (N d.2)))) (A (A (M J A1) (M (iota u d) u.1)) (A (M J A2) (N (M (iota u d) u.2)))) := by
        rw [hA1, hA2]
        unfold nd rho iota
        lib_ring
      rw [e]
      exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hU g1.2) (ratPos.nn_mul _ _ hU g2.1)) (ratPos.nn_add _ _ m1.2 m2.1)

theorem bz_true : bleQ zeroQ zeroQ = true := rfl

/-- nn (U x), U ≥ 0, U ≠ 0 ⇒ nn x. -/
theorem cancel_pos (U x : Q) (hU : ratPos.nn U) (hz : U ≠ zeroQ) (h : ratPos.nn (M U x)) : ratPos.nn x := by
  have hi := mul_invQ U hz
  have e : x = M (invQ U) (M U x) := by
    have e1 : M (invQ U) (M U x) = M (M U (invQ U)) x := by
      generalize invQ U = v
      lib_ring
    rw [e1]
    show x = M (mulQ U (invQ U)) x
    rw [hi]
    show x = M ratR.one x
    lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ (nn_inv U hU) h

/-- **The clamped modulus**: c² ≤ U ⇒ (c − ρ)² ≤ ι². -/
theorem clamp_sq (U c ρ ι L1 : Q) (hρ : ratPos.nn ρ) (hc : ratPos.nn c) (hU : A (M ρ ρ) (M ι ι) = U)
    (hcU : ratPos.nn (A U (N (M c c)))) (hL : ratPos.nn (A L1 (N U)))
    (hk : ratPos.nn (A (M U c) (N (M (A ρ (N (absQ ι))) L1)))) :
    ratPos.nn (A (M ι ι) (N (M (A c (N ρ)) (A c (N ρ))))) := by
  have hUn : ratPos.nn U := by
    rw [← hU]
    exact ratPos.nn_add _ _ (ratPos.nn_sq ρ) (ratPos.nn_sq ι)
  cases hcr : bleQ ρ c with
  | true =>
    have hd : ratPos.nn (A c (N ρ)) := QLe.nn_sub_of_le (ble_true hcr)
    have e : A (M ι ι) (N (M (A c (N ρ)) (A c (N ρ)))) = A (A U (N (M c c))) (M q2 (M ρ (A c (N ρ)))) := by
      rw [← hU]
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ hcU (ratPos.nn_mul _ _ (ratPos.nn_add _ _ LoDir1.one_nn LoDir1.one_nn) (ratPos.nn_mul _ _ hρ hd))
  | false =>
    have hd : ratPos.nn (A ρ (N c)) := QLe.nn_sub_of_le (ble_false hcr)
    have esq : M (A c (N ρ)) (A c (N ρ)) = M (A ρ (N c)) (A ρ (N c)) := by lib_ring
    rw [esq]
    cases hU0 : bleQ U zeroQ with
    | true =>
      have hneg : ratPos.nn (A ratR.zero (N U)) := QLe.nn_sub_of_le (ble_true hU0)
      have hneg' : ratPos.nn (N U) := by
        have e : A ratR.zero (N U) = N U := by lib_ring
        rw [e] at hneg
        exact hneg
      have z : U = ratR.zero := rat_antisymm U hUn hneg'
      have e : A (M ι ι) (N (M (A ρ (N c)) (A ρ (N c))))
          = A (A (M q2 (M ι ι)) (M q2 (M ρ c))) (A U (N (M c c))) := by
        have e2 : A (M ρ ρ) (M ι ι) = ratR.zero := hU.trans z
        have e3 : M ρ ρ = N (M ι ι) := by
          calc M ρ ρ = A (A (M ρ ρ) (M ι ι)) (N (M ι ι)) := by lib_ring
            _ = N (M ι ι) := by rw [e2]; lib_ring
        rw [z]
        calc A (M ι ι) (N (M (A ρ (N c)) (A ρ (N c))))
            = A (A (M ι ι) (N (M ρ ρ))) (A (M q2 (M ρ c)) (N (M c c))) := by lib_ring
          _ = _ := by rw [e3]; lib_ring
      rw [e]
      exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_add _ _ LoDir1.one_nn LoDir1.one_nn) (ratPos.nn_sq ι))
        (ratPos.nn_mul _ _ (ratPos.nn_add _ _ LoDir1.one_nn LoDir1.one_nn) (ratPos.nn_mul _ _ hρ hc))) hcU
    | false =>
      have hz : U ≠ zeroQ := fun e => by
        rw [e, bz_true] at hU0
        exact Bool.noConfusion hU0
      have ai := abs_nn ι
      cases hri : bleQ ρ (absQ ι) with
      | true =>
        have hr : ratPos.nn (A (absQ ι) (N ρ)) := QLe.nn_sub_of_le (ble_true hri)
        have s1 := sq_mono ρ (absQ ι) hρ hr
        have e : A (M ι ι) (N (M (A ρ (N c)) (A ρ (N c))))
            = A (A (M (absQ ι) (absQ ι)) (N (M ρ ρ))) (M c (A (A ρ (N c)) ρ)) := by
          have ea : M (absQ ι) (absQ ι) = M ι ι := abs_sq ι
          rw [ea]
          lib_ring
        rw [e]
        exact ratPos.nn_add _ _ s1 (ratPos.nn_mul _ _ hc (ratPos.nn_add _ _ hd hρ))
      | false =>
        have hr : ratPos.nn (A ρ (N (absQ ι))) := QLe.nn_sub_of_le (ble_false hri)
        have hx : ratPos.nn (M U (A (absQ ι) (N (A ρ (N c))))) := by
          have e : M U (A (absQ ι) (N (A ρ (N c))))
              = A (A (M U c) (N (M (A ρ (N (absQ ι))) L1))) (M (A ρ (N (absQ ι))) (A L1 (N U))) := by
            generalize absQ ι = J
            lib_ring
          rw [e]
          exact ratPos.nn_add _ _ hk (ratPos.nn_mul _ _ hr hL)
        have hx' := cancel_pos U _ hUn hz hx
        have s1 := sq_mono (A ρ (N c)) (absQ ι) hd hx'
        have ea : M (absQ ι) (absQ ι) = M ι ι := abs_sq ι
        have s2 : Le' (M (A ρ (N c)) (A ρ (N c))) (M ι ι) := by
          rw [← ea]
          exact s1
        exact s2

/-- **The clamped wedge**: |u − c d̄|² ≤ 2ι² when c² ≤ U and |u₁| + |u₂| ≥ U. -/
theorem clamp (u d : GQ) (hd : nd d = ratR.one) (hρ : ratPos.nn (rho u d))
    (hL : ratPos.nn (A (A (absQ u.1) (absQ u.2)) (N (nd u))))
    (hcU : ratPos.nn (A (nd u) (N (M (A (absQ d.1) (absQ d.2)) (A (absQ d.1) (absQ d.2)))))) :
    Le' (A (M (A u.1 (N (M (A (absQ d.1) (absQ d.2)) d.1))) (A u.1 (N (M (A (absQ d.1) (absQ d.2)) d.1))))
          (M (A u.2 (M (A (absQ d.1) (absQ d.2)) d.2)) (A u.2 (M (A (absQ d.1) (absQ d.2)) d.2))))
        (M q2 (M (iota u d) (iota u d))) := by
  have hc : ratPos.nn (A (absQ d.1) (absQ d.2)) := ratPos.nn_add _ _ (abs_nn _) (abs_nn _)
  have hn := nrm_id u d
  rw [hd] at hn
  have hU : A (M (rho u d) (rho u d)) (M (iota u d) (iota u d)) = nd u := by
    rw [hn]
    show M (A (M u.1 u.1) (M u.2 u.2)) ratR.one = A (M u.1 u.1) (M u.2 u.2)
    lib_ring
  have cs := clamp_sq (nd u) _ (rho u d) (iota u d) _ hρ hc hU hcU hL (key u d)
  revert cs hc hcU
  generalize A (absQ d.1) (absQ d.2) = c
  intro _ _ cs
  have e1 : A (M (A u.1 (N (M c d.1))) (A u.1 (N (M c d.1)))) (M (A u.2 (M c d.2)) (A u.2 (M c d.2)))
      = A (A (nd u) (N (M q2 (M c (rho u d))))) (M (M c c) (nd d)) := by
    unfold nd rho
    lib_ring
  show ratPos.nn (A (M q2 (M (iota u d) (iota u d)))
    (N (A (M (A u.1 (N (M c d.1))) (A u.1 (N (M c d.1)))) (M (A u.2 (M c d.2)) (A u.2 (M c d.2))))))
  rw [e1, hd, ← hU]
  have e2 : A (M q2 (M (iota u d) (iota u d)))
      (N (A (A (A (M (rho u d) (rho u d)) (M (iota u d) (iota u d))) (N (M q2 (M c (rho u d))))) (M (M c c) ratR.one)))
      = A (M (iota u d) (iota u d)) (N (M (A c (N (rho u d))) (A c (N (rho u d))))) := by
    generalize rho u d = R
    generalize iota u d = I
    lib_ring
  rw [e2]
  exact cs

end LoClamp

#print axioms LoClamp.abs_cases
#print axioms LoClamp.abs_ge
#print axioms LoClamp.abs_mul_ge
#print axioms LoClamp.key
#print axioms LoClamp.cancel_pos
#print axioms LoClamp.clamp_sq
#print axioms LoClamp.clamp
