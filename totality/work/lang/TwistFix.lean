/-
  lang/TwistFix — T49 (Kummer step): **Frobenius-fixed elements of K[x]/(x^n − c) are constants, and fixed idempotents
  are 0 or 1** (n = m + 1 prime, ω = c^t of order n, lang/TwistCoef):
    gt_mono0          (s·1)(d) = s·[d = 0]
    fix_const         Φ(u) = u ⇒ u = u(0)·1
    idem_fix          Φ(u) = u, u² = u ⇒ u = 0 ∨ u = 1
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TwistBeta

namespace TwistFix

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius TwistRing TwistFrob TwistPhi TwistIter TwistCoef TwistS

variable {R : Type} (K : CRing R) (j' : Nat) (c : R) (t : Nat)

theorem gt_mono0_zero (s : R) : gt K (j' + 1) (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero s) (ring (j' + 1)).zero = s := by
  rw [GroupRingFrob.gt_mono]
  unfold delta
  rw [ite_pos' _ _ rfl, K.mul_comm, K.one_mul]

theorem fix_const (hK : NoZD K) (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (j' + 1 + 1) * t + 1)
    (hferm : ∀ a, pw K a ((j' + 1 + 1) * t + 1) = a)
    (hr : ∀ d, Dv d (j' + 1 + 1) → d = 1 ∨ d = j' + 1 + 1)
    (hwr : pw K (pw K c t) (j' + 1 + 1) = K.one) (hw1 : pw K c t ≠ K.one) (u : V R (j' + 1 + 1))
    (hfix : Phi K (j' + 1) c t u = u) :
    u = GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero (gt K (j' + 1) u (ring (j' + 1)).zero) :=
  GroupRing.ext K (j' + 1) _ _ (fun d => by
    have hm : 1 < j' + 1 + 1 := Nat.succ_lt_succ (Nat.zero_lt_succ j')
    rw [GroupRingFrob.gt_mono]
    by_cases hd : d = (ring (j' + 1)).zero
    · rw [hd]
      unfold delta
      rw [ite_pos' _ _ rfl, K.mul_comm, K.one_mul]
    · unfold delta
      rw [ite_neg' _ _ hd, DetChain.mul_zero]
      have h1 : gt K (j' + 1) (phiN K (j' + 1) c t 1 u) d = gt K (j' + 1) u d := by
        show gt K (j' + 1) (Phi K (j' + 1) c t u) d = _
        rw [hfix]
      rw [gt_phiN K (j' + 1) c t j e hpr hp hQ hm hferm] at h1
      have h2 : pw K (pw K c t) d.val ≠ K.one := by
        have H : ∀ v, v < j' + 1 + 1 → d.val = v → pw K (pw K c t) v ≠ K.one := fun v => match v with
          | 0 => fun _ hv => absurd (Subtype.ext hv : d = (ring (j' + 1)).zero) hd
          | v' + 1 => fun hlt _ => pw_ne_one K j' hr (pw K c t) hwr hw1 (v' + 1) (Nat.zero_lt_succ v') hlt
        exact H d.val d.property rfl
      have e2 : K.mul (gt K (j' + 1) u d) (K.add (pw K (pw K c t) d.val) (K.neg K.one)) = K.zero := by
        calc K.mul (gt K (j' + 1) u d) (K.add (pw K (pw K c t) d.val) (K.neg K.one))
            = K.add (K.mul (gt K (j' + 1) u d) (pw K (pw K (pw K c t) d.val) 1)) (K.neg (gt K (j' + 1) u d)) := by
              show _ = K.add (K.mul (gt K (j' + 1) u d) (K.mul K.one (pw K (pw K c t) d.val))) (K.neg (gt K (j' + 1) u d))
              lib_ring
          _ = K.zero := by rw [h1]; lib_ring
      rcases hK _ _ e2 with e3 | e3
      · exact e3
      · exact absurd (calc pw K (pw K c t) d.val = K.add (K.add (pw K (pw K c t) d.val) (K.neg K.one)) K.one := by lib_ring
            _ = K.add K.zero K.one := by rw [e3]
            _ = K.one := by lib_ring) h2)

/-- **Fixed idempotents are 0 or 1.** -/
theorem idem_fix (hK : NoZD K) (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (j' + 1 + 1) * t + 1)
    (hferm : ∀ a, pw K a ((j' + 1 + 1) * t + 1) = a)
    (hr : ∀ d, Dv d (j' + 1 + 1) → d = 1 ∨ d = j' + 1 + 1)
    (hwr : pw K (pw K c t) (j' + 1 + 1) = K.one) (hw1 : pw K c t ≠ K.one) (u : V R (j' + 1 + 1))
    (hfix : Phi K (j' + 1) c t u = u) (hid : (tring (j' + 1) K c).mul u u = u) :
    u = (tring (j' + 1) K c).zero ∨ u = (tring (j' + 1) K c).one := by
  have hu := fix_const K j' c t hK j e hpr hp hQ hferm hr hwr hw1 u hfix
  obtain ⟨s, hs⟩ : ∃ s, s = gt K (j' + 1) u (ring (j' + 1)).zero := ⟨_, rfl⟩
  rw [← hs] at hu
  rw [hu] at hid
  have hss : K.mul s s = s := by
    have h := congrArg (fun v => gt K (j' + 1) v (ring (j' + 1)).zero) hid
    have h' : gt K (j' + 1) (tmul (j' + 1) K c (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero s)
        (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero s)) (ring (j' + 1)).zero
        = gt K (j' + 1) (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero s) (ring (j' + 1)).zero := h
    rw [mono0_mul, gt_mono0_zero, gt_mono0_zero] at h'
    exact h'
  have e2 : K.mul s (K.add s (K.neg K.one)) = K.zero := by
    calc K.mul s (K.add s (K.neg K.one)) = K.add (K.mul s s) (K.neg s) := by lib_ring
      _ = K.zero := by rw [hss]; lib_ring
  rcases hK _ _ e2 with e3 | e3
  · left
    rw [hu, e3]
    exact TwistBeta.mono0_zero K j' c
  · right
    have e4 : s = K.one := by
      calc s = K.add (K.add s (K.neg K.one)) K.one := by lib_ring
        _ = K.add K.zero K.one := by rw [e3]
        _ = K.one := by lib_ring
    rw [hu, e4]
    exact (one_eq K (j' + 1) c).symm

end TwistFix

#print axioms TwistFix.gt_mono0_zero
#print axioms TwistFix.fix_const
#print axioms TwistFix.idem_fix
