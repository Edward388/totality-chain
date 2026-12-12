/-
  lang/TwistCoef — T49 (Kummer step): **coefficients of the character sum S(u) = Σ_{k<n} ω^(mk) Φ^k(u)** in
  K[x]/(x^n − c) (lang/TwistIter), n = m + 1, ω = c^t:
    gt_mono0_mul      ((s·1)·v)(d) = s·v(d)
    gt_phiN           Φ^k(u)(d) = u(d)·(ω^d)^k
    Ssum, gt_Ssum     S_N(u)(d) = u(d)·Σ_{k<N} (ω^d ω^m)^k
    pw_ne_one         w^p = 1, w ≠ 1, p prime ⇒ w^a ≠ 1 for 0 < a < p
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TwistIter
import lang.RootSum

namespace TwistCoef

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius TwistRing TwistFrob TwistPhi TwistIter

variable {R : Type} (K : CRing R) (m : Nat) (c : R) (t : Nat)

theorem gt_mono0_mul (s : R) (v : V R (m + 1)) (d : Zp m) :
    gt K m (tmul m K c (GroupRingFrob.mono K m (ring m).zero s) v) d = K.mul s (gt K m v d) := by
  rw [gt_tmul]
  have e : sumK K (fun a => K.mul (K.mul (gt K m (GroupRingFrob.mono K m (ring m).zero s) a) (gt K m v (tsb m d a)))
        (W m K c a (tsb m d a))) (GroupRing.L m)
      = sumK K (fun a => K.mul (delta K a (ring m).zero) (K.mul s (K.mul (gt K m v (tsb m d a)) (W m K c a (tsb m d a)))))
        (GroupRing.L m) :=
    sumK_ext K _ _ (fun a => by rw [GroupRingFrob.gt_mono]; lib_ring) _
  rw [e]
  refine (pick K _ (CMInert.complete_allZ m K) (fun a => K.mul s (K.mul (gt K m v (tsb m d a)) (W m K c a (tsb m d a))))
    (ring m).zero).trans ?_
  show K.mul s (K.mul (gt K m v (tsb m d (ring m).zero)) (W m K c (ring m).zero (tsb m d (ring m).zero))) = K.mul s (gt K m v d)
  rw [w_zero, show tsb m d (ring m).zero = d by unfold tsb; lib_ring, K.mul_comm (gt K m v d) K.one, K.one_mul]

theorem gt_phiN (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (m + 1) * t + 1)
    (hm : 1 < m + 1) (hferm : ∀ a, pw K a ((m + 1) * t + 1) = a) (u : V R (m + 1)) (k : Nat) (d : Zp m) :
    gt K m (phiN K m c t k u) d = K.mul (gt K m u d) (pw K (pw K (pw K c t) d.val) k) := by
  rw [phiN_gen K m c t j e hpr hp hQ hm hferm u k, TwistFrob.gt_sum]
  have e1 : sumK K (fun a => gt K m (GroupRingFrob.mono K m a (K.mul (gt K m u a) (pw K (pw K (pw K c t) a.val) k))) d)
        (GroupRing.L m)
      = sumK K (fun a => K.mul (delta K a d) (K.mul (gt K m u a) (pw K (pw K (pw K c t) a.val) k))) (GroupRing.L m) :=
    sumK_ext K _ _ (fun a => by rw [GroupRingFrob.gt_mono, delta_symm, K.mul_comm]) _
  rw [e1]
  exact pick K _ (CMInert.complete_allZ m K) (fun a => K.mul (gt K m u a) (pw K (pw K (pw K c t) a.val) k)) d

/-- S_N(u) = Σ_{k<N} (ω^m)^k·Φ^k(u). -/
def Ssum (u : V R (m + 1)) : Nat → V R (m + 1)
  | 0 => gzero K m
  | k + 1 => gadd K m (Ssum u k)
      (tmul m K c (GroupRingFrob.mono K m (ring m).zero (pw K (pw K (pw K c t) m) k)) (phiN K m c t k u))

theorem gt_Ssum (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (m + 1) * t + 1)
    (hm : 1 < m + 1) (hferm : ∀ a, pw K a ((m + 1) * t + 1) = a) (u : V R (m + 1)) (d : Zp m) :
    ∀ N, gt K m (Ssum K m c t u N) d
      = K.mul (gt K m u d) (RootSum.gsum K (K.mul (pw K (pw K c t) d.val) (pw K (pw K c t) m)) N)
  | 0 => by
    show gt K m (gzero K m) d = K.mul (gt K m u d) K.zero
    unfold gzero
    rw [gt_tb, DetChain.mul_zero]
  | N + 1 => by
    show gt K m (gadd K m (Ssum K m c t u N)
        (tmul m K c (GroupRingFrob.mono K m (ring m).zero (pw K (pw K (pw K c t) m) N)) (phiN K m c t N u))) d
      = K.mul (gt K m u d) (K.add (RootSum.gsum K (K.mul (pw K (pw K c t) d.val) (pw K (pw K c t) m)) N)
          (pw K (K.mul (pw K (pw K c t) d.val) (pw K (pw K c t) m)) N))
    unfold gadd
    rw [gt_tb, gt_Ssum j e hpr hp hQ hm hferm u d N, gt_mono0_mul, gt_phiN K m c t j e hpr hp hQ hm hferm, Frobenius.pw_mul K]
    lib_ring

/-- **Prime order**: w^p = 1, w ≠ 1, p = j + 2 prime ⇒ w^a ≠ 1 for 0 < a < p. -/
theorem pw_ne_one (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (w : R)
    (h1 : pw K w (j + 1 + 1) = K.one) (hw : w ≠ K.one) (a : Nat) (ha0 : 0 < a) (ha : a < j + 1 + 1) :
    pw K w a ≠ K.one := fun hwa => by
  have hxa : (mk (j + 1) a).val = a := md_small (j + 1) a ha
  have hx : mk (j + 1) a ≠ (ring (j + 1)).zero := fun h => by
    have h0 : (mk (j + 1) a).val = 0 := congrArg Subtype.val h
    rw [hxa] at h0
    rw [h0] at ha0
    exact Nat.lt_irrefl 0 ha0
  have hinv := ZMod.inv_exists j hpr (mk (j + 1) a) hx
  have hv0 : md (j + 1) ((pw (ring (j + 1)) (mk (j + 1) a) j).val * (mk (j + 1) a).val) = md (j + 1) 1 :=
    congrArg Subtype.val hinv
  rw [hxa, md_small (j + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ j))] at hv0
  match md_spec (j + 1) ((pw (ring (j + 1)) (mk (j + 1) a) j).val * a) with
  | ⟨q, hq⟩ =>
    rw [hv0] at hq
    have k1 : pw K w ((pw (ring (j + 1)) (mk (j + 1) a) j).val * a) = K.one := by
      rw [Nat.mul_comm, ← TwoPower.pwpow, hwa, TwoPower.pwone]
    have k2 : pw K w ((pw (ring (j + 1)) (mk (j + 1) a) j).val * a) = w := by
      rw [hq, TwistRing.pw_add K w 1 (q * (j + 1 + 1)), Nat.mul_comm q, ← TwoPower.pwpow, h1, TwoPower.pwone]
      show K.mul (K.mul K.one w) K.one = w
      rw [K.mul_comm, K.one_mul, K.one_mul]
    exact hw (k2.symm.trans k1)

end TwistCoef

#print axioms TwistCoef.gt_mono0_mul
#print axioms TwistCoef.gt_phiN
#print axioms TwistCoef.Ssum
#print axioms TwistCoef.gt_Ssum
#print axioms TwistCoef.pw_ne_one
