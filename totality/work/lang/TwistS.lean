/-
  lang/TwistS — T49 (Kummer step): **the character sum picks out the coefficient of x**. In K[x]/(x^n − c), n = m + 1 prime,
  K without zero divisors, ω = c^t with ω^n = 1 and ω ≠ 1 (lang/TwistCoef):
    gsum_one       Σ_{k<N} 1^k = N·1
    z_pow          (ω^a)^n = 1
    gt_S_one       S(u)(1) = u(1)·n
    gt_S_ne        S(u)(d) = 0 for d ≠ 1
    s_eq           S(u) = (n·u(1)) x
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TwistCoef

namespace TwistS

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius TwistRing TwistFrob TwistPhi TwistIter TwistCoef

variable {R : Type} (K : CRing R)

theorem gsum_one : ∀ N, RootSum.gsum K K.one N = nsm K N K.one
  | 0 => rfl
  | N + 1 => by
    show K.add (RootSum.gsum K K.one N) (pw K K.one N) = K.add (nsm K N K.one) K.one
    rw [gsum_one N, TwoPower.pwone]

theorem z_pow (n : Nat) (w : R) (hw : pw K w n = K.one) (a : Nat) : pw K (pw K w a) n = K.one := by
  rw [TwoPower.pwpow, Nat.mul_comm, ← TwoPower.pwpow, hw, TwoPower.pwone]

variable (j' : Nat) (c : R) (t : Nat)

theorem gt_S_one (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (j' + 1 + 1) * t + 1)
    (hferm : ∀ a, pw K a ((j' + 1 + 1) * t + 1) = a) (hwr : pw K (pw K c t) (j' + 1 + 1) = K.one)
    (u : V R (j' + 1 + 1)) :
    gt K (j' + 1) (Ssum K (j' + 1) c t u (j' + 1 + 1)) (mk (j' + 1) 1)
      = K.mul (gt K (j' + 1) u (mk (j' + 1) 1)) (nsm K (j' + 1 + 1) K.one) := by
  have hm : 1 < j' + 1 + 1 := Nat.succ_lt_succ (Nat.zero_lt_succ j')
  rw [gt_Ssum K (j' + 1) c t j e hpr hp hQ hm hferm, mk_val' (j' + 1) 1 hm, ← TwistRing.pw_add,
    show 1 + (j' + 1) = j' + 1 + 1 by lib_nat, hwr, gsum_one]

theorem gt_S_ne (hK : NoZD K) (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (j' + 1 + 1) * t + 1)
    (hferm : ∀ a, pw K a ((j' + 1 + 1) * t + 1) = a)
    (hr : ∀ d, Dv d (j' + 1 + 1) → d = 1 ∨ d = j' + 1 + 1)
    (hwr : pw K (pw K c t) (j' + 1 + 1) = K.one) (hw1 : pw K c t ≠ K.one)
    (u : V R (j' + 1 + 1)) (d : Zp (j' + 1)) (hd : d.val ≠ 1) :
    gt K (j' + 1) (Ssum K (j' + 1) c t u (j' + 1 + 1)) d = K.zero := by
  have hm : 1 < j' + 1 + 1 := Nat.succ_lt_succ (Nat.zero_lt_succ j')
  rw [gt_Ssum K (j' + 1) c t j e hpr hp hQ hm hferm, ← TwistRing.pw_add]
  have H : ∀ v, v < j' + 1 + 1 → v ≠ 1 → pw K (pw K c t) (v + (j' + 1)) ≠ K.one := fun v => match v with
    | 0 => fun _ _ => by
      rw [Nat.zero_add]
      exact pw_ne_one K j' hr (pw K c t) hwr hw1 (j' + 1) (Nat.zero_lt_succ j') (Nat.lt_succ_self _)
    | 1 => fun _ h => absurd rfl h
    | d' + 1 + 1 => fun hlt _ => by
      rw [show d' + 1 + 1 + (j' + 1) = (d' + 1) + (j' + 1 + 1) by lib_nat, TwistRing.pw_add, hwr, K.mul_comm, K.one_mul]
      exact pw_ne_one K j' hr (pw K c t) hwr hw1 (d' + 1) (Nat.zero_lt_succ d') (Nat.lt_of_succ_lt hlt)
  have hz1 := H d.val d.property hd
  rw [RootSum.root_sum K hK _ (j' + 1 + 1) hz1 (z_pow K (j' + 1 + 1) (pw K c t) hwr _), DetChain.mul_zero]

/-- **S(u) = (n·u(1))·x.** -/
theorem s_eq (hK : NoZD K) (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (j' + 1 + 1) * t + 1)
    (hferm : ∀ a, pw K a ((j' + 1 + 1) * t + 1) = a)
    (hr : ∀ d, Dv d (j' + 1 + 1) → d = 1 ∨ d = j' + 1 + 1)
    (hwr : pw K (pw K c t) (j' + 1 + 1) = K.one) (hw1 : pw K c t ≠ K.one) (u : V R (j' + 1 + 1)) :
    Ssum K (j' + 1) c t u (j' + 1 + 1)
      = GroupRingFrob.mono K (j' + 1) (mk (j' + 1) 1) (K.mul (gt K (j' + 1) u (mk (j' + 1) 1)) (nsm K (j' + 1 + 1) K.one)) :=
  GroupRing.ext K (j' + 1) _ _ (fun d => by
    rw [GroupRingFrob.gt_mono]
    have hm : 1 < j' + 1 + 1 := Nat.succ_lt_succ (Nat.zero_lt_succ j')
    by_cases hd : d = mk (j' + 1) 1
    · rw [hd, gt_S_one K j' c t j e hpr hp hQ hferm hwr u]
      unfold delta
      rw [ite_pos' _ _ rfl, K.mul_comm _ K.one, K.one_mul]
    · have hv : d.val ≠ 1 := fun h => hd (Subtype.ext (by rw [h, mk_val' (j' + 1) 1 hm]))
      rw [gt_S_ne K j' c t hK j e hpr hp hQ hferm hr hwr hw1 u d hv]
      unfold delta
      rw [ite_neg' _ _ hd, DetChain.mul_zero])

end TwistS

#print axioms TwistS.gsum_one
#print axioms TwistS.z_pow
#print axioms TwistS.gt_S_one
#print axioms TwistS.gt_S_ne
#print axioms TwistS.s_eq
