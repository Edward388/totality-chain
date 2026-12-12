/-
  lang/TeichChar — T54, cycle 829 (concrete ι₂, part 1): **units of ℤ/p² and the p-th power killing p-multiples**
  (M + 1 = p², p = J + 2 prime):
    pow_sq0     x² = 0 ⇒ (a + x)^(n+1) = a^(n+1) + (n + 1)·(aⁿ x)
    pow_p_kill  P² = 0 (P = p·1) ⇒ (a + P u)^p = a^p
    one_plus    red(a) ≠ 0 ⇒ a^(p−1) = 1 + P t
    unit_p2     red(a) ≠ 0 ⇒ a · a^(J(J+3)+1) = 1   (a^(p(p−1)) = 1)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.RedKer
import lang.TeichRoot
import lib.RingTac
import lib.Semi

namespace TeichChar

open ZMod Frobenius

section gen
variable {A : Type} (K : DetChain.CRing A)

theorem pow_sq0 (a x : A) (hx : K.mul x x = K.zero) :
    ∀ n : Nat, pw K (K.add a x) (n + 1) = K.add (pw K a (n + 1)) (K.mul (nsm K (n + 1) K.one) (K.mul (pw K a n) x))
  | 0 => by
    show K.mul K.one (K.add a x) = K.add (K.mul K.one a) (K.mul (K.add K.zero K.one) (K.mul K.one x))
    lib_ring
  | n + 1 => by
    show K.mul (pw K (K.add a x) (n + 1)) (K.add a x) = K.add (K.mul (K.mul (pw K a n) a) a)
      (K.mul (K.add (nsm K (n + 1) K.one) K.one) (K.mul (K.mul (pw K a n) a) x))
    rw [pow_sq0 a x hx n]
    show K.mul (K.add (K.mul (pw K a n) a) (K.mul (nsm K (n + 1) K.one) (K.mul (pw K a n) x))) (K.add a x) = _
    calc K.mul (K.add (K.mul (pw K a n) a) (K.mul (nsm K (n + 1) K.one) (K.mul (pw K a n) x))) (K.add a x)
        = K.add (K.add (K.mul (K.mul (pw K a n) a) a) (K.mul (K.add (nsm K (n + 1) K.one) K.one) (K.mul (K.mul (pw K a n) a) x)))
            (K.mul (K.mul (nsm K (n + 1) K.one) (pw K a n)) (K.mul x x)) := by lib_ring
      _ = _ := by rw [hx]; lib_ring

theorem pow_p_kill (p : Nat) (hP : K.mul (nsm K (p + 1) K.one) (nsm K (p + 1) K.one) = K.zero) (a u : A) :
    pw K (K.add a (K.mul (nsm K (p + 1) K.one) u)) (p + 1) = pw K a (p + 1) := by
  have hx : K.mul (K.mul (nsm K (p + 1) K.one) u) (K.mul (nsm K (p + 1) K.one) u) = K.zero := by
    calc _ = K.mul (K.mul (nsm K (p + 1) K.one) (nsm K (p + 1) K.one)) (K.mul u u) := by lib_ring
      _ = K.zero := by rw [hP]; lib_ring
  rw [pow_sq0 K a _ hx p]
  calc K.add (pw K a (p + 1)) (K.mul (nsm K (p + 1) K.one) (K.mul (pw K a p) (K.mul (nsm K (p + 1) K.one) u)))
      = K.add (pw K a (p + 1)) (K.mul (K.mul (nsm K (p + 1) K.one) (nsm K (p + 1) K.one)) (K.mul (pw K a p) u)) := by lib_ring
    _ = _ := by rw [hP]; lib_ring
end gen

variable (J M : Nat) (hpr : ∀ d, FTAChain.Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
  (hM : M + 1 = (J + 1 + 1) * (J + 1 + 1))

include hpr hM in
theorem one_plus (a : Zp M) (ha : RedP2.red J M a ≠ (ring (J + 1)).zero) :
    ∃ t, pw (ring M) a (J + 1) = (ring M).add (ring M).one ((ring M).mul (nsm (ring M) (J + 1 + 1) (ring M).one) t) := by
  have hr : RedP2.red J M ((ring M).add (pw (ring M) a (J + 1)) ((ring M).neg (ring M).one)) = (ring (J + 1)).zero := by
    have hneg : ∀ y, RedP2.red J M ((ring M).neg y) = (ring (J + 1)).neg (RedP2.red J M y) := fun y => by
      have h0 := RedP2.red_add J M (J + 1 + 1) hM y ((ring M).neg y)
      rw [show (ring M).add y ((ring M).neg y) = (ring M).zero by lib_ring, RedP2.red_zero J M (J + 1 + 1) hM] at h0
      calc RedP2.red J M ((ring M).neg y)
          = (ring (J + 1)).add (ring (J + 1)).zero ((ring (J + 1)).neg (RedP2.red J M y)) := by
            rw [h0]; lib_ring
        _ = _ := by lib_ring
    rw [RedP2.red_add J M (J + 1 + 1) hM, hneg, TeichRoot.map_pw (ring M) (ring (J + 1)) (RedP2.red J M)
      (RedP2.red_mul J M (J + 1 + 1) hM) (RedP2.red_one J M (J + 1 + 1) hM), unit_pow J hpr _ ha,
      RedP2.red_one J M (J + 1 + 1) hM]
    lib_ring
  obtain ⟨t, ht⟩ := RedP2.red_ker J M _ hr
  exact ⟨t, by
    calc pw (ring M) a (J + 1) = (ring M).add ((ring M).add (pw (ring M) a (J + 1)) ((ring M).neg (ring M).one)) (ring M).one := by lib_ring
      _ = _ := by rw [ht]; lib_ring⟩

include hpr hM in
/-- **units of ℤ/p²**: red(a) ≠ 0 ⇒ a · a^(J(J+3)+1) = 1. -/
theorem unit_p2 (a : Zp M) (ha : RedP2.red J M a ≠ (ring (J + 1)).zero) :
    (ring M).mul a (pw (ring M) a (J * (J + 3) + 1)) = (ring M).one := by
  obtain ⟨t, ht⟩ := one_plus J M hpr hM a ha
  have e : (ring M).mul a (pw (ring M) a (J * (J + 3) + 1)) = pw (ring M) (pw (ring M) a (J + 1)) (J + 1 + 1) := by
    rw [RootAll.pw_pw, show (ring M).mul a (pw (ring M) a (J * (J + 3) + 1)) = pw (ring M) a (J * (J + 3) + 1 + 1) by
      show _ = (ring M).mul (pw (ring M) a (J * (J + 3) + 1)) a; lib_ring, show J * (J + 3) + 1 + 1 = (J + 1) * (J + 1 + 1) by lib_nat]
  rw [e, ht]
  exact Teich.teich (ring M) (J + 1 + 1) t (RedP2.P_sq J M hM)

end TeichChar

#print axioms TeichChar.pow_sq0
#print axioms TeichChar.pow_p_kill
#print axioms TeichChar.one_plus
#print axioms TeichChar.unit_p2
