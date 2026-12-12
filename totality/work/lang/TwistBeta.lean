/-
  lang/TwistBeta — T49 (Kummer step): **an idempotent orthogonal to its Frobenius conjugates forces c to be an n-th
  power**. In E = K[x]/(x^n − c), n = m + 1 prime, K a field with a^Q = a (Q = p^e = nt + 1), ω = c^t ≠ 1, ω^n = 1:
  if u ≠ 0, u² = u and u·Φ^k(u) = 0 for 0 < k < n, then (lang/TwistS) u = u·(b x) with b = n·u(1); b ≠ 0, so
  x u = β u (β = 1/b), x^n u = β^n u, c = β^n, and ω = β^(nt) = 1 — a contradiction.
    mul_S        u·S_(N+1)(u) = u
    mono0_zero   0·1 = 0
    twist_beta   False
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TwistS

namespace TwistBeta

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius TwistRing TwistFrob TwistPhi TwistIter TwistCoef TwistS

variable {R : Type} (K : CRing R) (j' : Nat) (c : R) (t : Nat)

theorem mul_S (u : V R (j' + 1 + 1)) (hid : (tring (j' + 1) K c).mul u u = u)
    (horth : ∀ k, 0 < k → k < j' + 1 + 1 → (tring (j' + 1) K c).mul u (phiN K (j' + 1) c t k u) = (tring (j' + 1) K c).zero) :
    ∀ N, N < j' + 1 + 1 → (tring (j' + 1) K c).mul u (Ssum K (j' + 1) c t u (N + 1)) = u
  | 0, _ => by
    show (tring (j' + 1) K c).mul u ((tring (j' + 1) K c).add (tring (j' + 1) K c).zero
      ((tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero (pw K (pw K (pw K c t) (j' + 1)) 0))
        (phiN K (j' + 1) c t 0 u))) = u
    rw [(tring (j' + 1) K c).zero_add]
    show (tring (j' + 1) K c).mul u ((tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero K.one) u) = u
    rw [← one_eq K (j' + 1) c, (tring (j' + 1) K c).one_mul]
    exact hid
  | N + 1, h => by
    show (tring (j' + 1) K c).mul u ((tring (j' + 1) K c).add (Ssum K (j' + 1) c t u (N + 1))
      ((tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero (pw K (pw K (pw K c t) (j' + 1)) (N + 1)))
        (phiN K (j' + 1) c t (N + 1) u))) = u
    rw [(tring (j' + 1) K c).distrib, mul_S u hid horth N (Nat.lt_of_succ_lt h), ← (tring (j' + 1) K c).mul_assoc,
      (tring (j' + 1) K c).mul_comm u, (tring (j' + 1) K c).mul_assoc, horth (N + 1) (Nat.zero_lt_succ N) h,
      DetChain.mul_zero, (tring (j' + 1) K c).add_comm, (tring (j' + 1) K c).zero_add]

theorem mono0_zero : GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero K.zero = (tring (j' + 1) K c).zero :=
  GroupRing.ext K (j' + 1) _ _ (fun d => by
    rw [GroupRingFrob.gt_mono, DetChain.zero_mul']
    exact (gt_tb K (j' + 1) (fun _ => K.zero) d).symm)

/-- **The contradiction.** -/
theorem twist_beta [DecidableEq R] (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (j' + 1 + 1) * t + 1)
    (hferm : ∀ a, pw K a ((j' + 1 + 1) * t + 1) = a)
    (hr : ∀ d, Dv d (j' + 1 + 1) → d = 1 ∨ d = j' + 1 + 1)
    (hwr : pw K (pw K c t) (j' + 1 + 1) = K.one) (hw1 : pw K c t ≠ K.one) (u : V R (j' + 1 + 1))
    (hid : (tring (j' + 1) K c).mul u u = u)
    (horth : ∀ k, 0 < k → k < j' + 1 + 1 → (tring (j' + 1) K c).mul u (phiN K (j' + 1) c t k u) = (tring (j' + 1) K c).zero)
    (hu0 : u ≠ (tring (j' + 1) K c).zero) : False := by
  have hm : 1 < j' + 1 + 1 := Nat.succ_lt_succ (Nat.zero_lt_succ j')
  have hS := mul_S K j' c t u hid horth (j' + 1) (Nat.lt_succ_self _)
  rw [s_eq K j' c t hK j e hpr hp hQ hferm hr hwr hw1 u, mono_split K (j' + 1) c 1 hm] at hS
  obtain ⟨b, hb⟩ : ∃ b, b = K.mul (gt K (j' + 1) u (mk (j' + 1) 1)) (nsm K (j' + 1 + 1) K.one) := ⟨_, rfl⟩
  rw [← hb] at hS
  have hx1 : pw (tring (j' + 1) K c) (xT K (j' + 1)) 1 = xT K (j' + 1) := (tring (j' + 1) K c).one_mul _
  rw [hx1] at hS
  by_cases hb0 : b = K.zero
  · apply hu0
    rw [← hS, hb0, mono0_zero K j' c]
    show (tring (j' + 1) K c).mul u ((tring (j' + 1) K c).mul (tring (j' + 1) K c).zero (xT K (j' + 1))) = (tring (j' + 1) K c).zero
    rw [(tring (j' + 1) K c).mul_comm (tring (j' + 1) K c).zero, DetChain.mul_zero, DetChain.mul_zero]
  · match hinv b hb0 with
    | ⟨β, hβ⟩ =>
      have hxu : (tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero β) u
          = (tring (j' + 1) K c).mul (xT K (j' + 1)) u := by
        calc (tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero β) u
            = (tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero β)
                ((tring (j' + 1) K c).mul u (tmul (j' + 1) K c (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero b) (xT K (j' + 1)))) := by
              rw [hS]
          _ = (tring (j' + 1) K c).mul ((tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero β)
                (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero b)) ((tring (j' + 1) K c).mul u (xT K (j' + 1))) := by
              show (tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero β)
                ((tring (j' + 1) K c).mul u ((tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero b) (xT K (j' + 1))))
                = _
              lib_ring
          _ = (tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero (K.mul β b))
                ((tring (j' + 1) K c).mul u (xT K (j' + 1))) := by
              show (tring (j' + 1) K c).mul (tmul (j' + 1) K c (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero β)
                (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero b)) _ = _
              rw [mono0_mul]
          _ = (tring (j' + 1) K c).mul (xT K (j' + 1)) u := by
              rw [K.mul_comm β b, hβ, ← one_eq K (j' + 1) c, (tring (j' + 1) K c).one_mul, (tring (j' + 1) K c).mul_comm]
      have hpow : ∀ k, (tring (j' + 1) K c).mul (pw (tring (j' + 1) K c) (xT K (j' + 1)) k) u
          = (tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero (pw K β k)) u := by
        intro k
        induction k with
        | zero =>
          show (tring (j' + 1) K c).mul (tring (j' + 1) K c).one u
            = (tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero K.one) u
          rw [one_eq]
        | succ k ih =>
          show (tring (j' + 1) K c).mul ((tring (j' + 1) K c).mul (pw (tring (j' + 1) K c) (xT K (j' + 1)) k) (xT K (j' + 1))) u
            = (tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero (K.mul (pw K β k) β)) u
          rw [(tring (j' + 1) K c).mul_assoc, ← hxu, ← (tring (j' + 1) K c).mul_assoc,
            (tring (j' + 1) K c).mul_comm (pw (tring (j' + 1) K c) (xT K (j' + 1)) k), (tring (j' + 1) K c).mul_assoc, ih,
            ← (tring (j' + 1) K c).mul_assoc]
          show (tring (j' + 1) K c).mul (tmul (j' + 1) K c (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero β)
            (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero (pw K β k))) u = _
          rw [mono0_mul, K.mul_comm]
      have hc : (tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero c) u
          = (tring (j' + 1) K c).mul (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero (pw K β (j' + 1 + 1))) u := by
        rw [← x_pow_top K (j' + 1) c hm]
        exact hpow (j' + 1 + 1)
      have hcoef : ∀ d, K.mul c (gt K (j' + 1) u d) = K.mul (pw K β (j' + 1 + 1)) (gt K (j' + 1) u d) := fun d =>
        (gt_mono0_mul K (j' + 1) c c u d).symm.trans
          ((congrArg (fun v => gt K (j' + 1) v d) hc).trans (gt_mono0_mul K (j' + 1) c _ u d))
      by_cases hδ : c = pw K β (j' + 1 + 1)
      · have hβ0 : β ≠ K.zero := fun h => h10 (by rw [← hβ, h, DetChain.mul_zero])
        apply hw1
        rw [hδ, TwoPower.pwpow]
        have hf : K.mul (pw K β ((j' + 1 + 1) * t)) β = β := hferm β
        have e2 : K.mul (K.add (pw K β ((j' + 1 + 1) * t)) (K.neg K.one)) β = K.zero := by
          calc K.mul (K.add (pw K β ((j' + 1 + 1) * t)) (K.neg K.one)) β
              = K.add (K.mul (pw K β ((j' + 1 + 1) * t)) β) (K.neg β) := by lib_ring
            _ = K.add β (K.neg β) := by rw [hf]
            _ = K.zero := by lib_ring
        rcases hK _ _ e2 with e3 | e3
        · calc pw K β ((j' + 1 + 1) * t) = K.add (K.add (pw K β ((j' + 1 + 1) * t)) (K.neg K.one)) K.one := by lib_ring
            _ = K.add K.zero K.one := by rw [e3]
            _ = K.one := by lib_ring
        · exact absurd e3 hβ0
      · apply hu0
        apply GroupRing.ext K (j' + 1)
        intro d
        have e2 : K.mul (K.add c (K.neg (pw K β (j' + 1 + 1)))) (gt K (j' + 1) u d) = K.zero := by
          calc K.mul (K.add c (K.neg (pw K β (j' + 1 + 1)))) (gt K (j' + 1) u d)
              = K.add (K.mul c (gt K (j' + 1) u d)) (K.neg (K.mul (pw K β (j' + 1 + 1)) (gt K (j' + 1) u d))) := by lib_ring
            _ = K.zero := by rw [hcoef d]; lib_ring
        rcases hK _ _ e2 with e3 | e3
        · exact absurd (calc c = K.add (K.add c (K.neg (pw K β (j' + 1 + 1)))) (pw K β (j' + 1 + 1)) := by lib_ring
              _ = K.add K.zero (pw K β (j' + 1 + 1)) := by rw [e3]
              _ = pw K β (j' + 1 + 1) := by lib_ring) hδ
        · rw [e3]
          exact (gt_tb K (j' + 1) (fun _ => K.zero) d).symm

end TwistBeta

#print axioms TwistBeta.mul_S
#print axioms TwistBeta.mono0_zero
#print axioms TwistBeta.twist_beta
