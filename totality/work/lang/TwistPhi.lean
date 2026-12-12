/-
  lang/TwistPhi — T49 (Kummer step): **the Frobenius u ↦ u^Q on K[x]/(x^n − c)**, n = m + 1, when K has prime
  characteristic p, Q = p^k and a^Q = a for every a ∈ K, and Q = n t + 1. With ω = c^t:
    frob_pk, frob_pk_sum    (a + b)^(p^k) = a^(p^k) + b^(p^k), and for finite sums
    mono0_mul, mono0_pow    s ↦ s·1 is multiplicative: (s·1)(t·1) = st·1, (s·1)^k = s^k·1
    mono_split              s x^i = (s·1)·x^i (i < n)
    phi_x                   x^Q = (ω·1)·x
    phi_mono                (s x^i)^Q = (s ω^i) x^i
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TwistFrob
import lang.TwoPower

namespace TwistPhi

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius TwistRing TwistFrob

theorem pow_succ_ex (x : Nat) : ∀ n, ∃ N, (x + 1) ^ n = N + 1
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    match pow_succ_ex x n with
    | ⟨N, h⟩ =>
      exact ⟨N * x + N + x, by
        show (x + 1) ^ n * (x + 1) = _
        rw [h]
        lib_nat⟩

section
variable {S : Type} (E : CRing S) (j : Nat)

theorem frob_pk (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm E (j + 1 + 1) E.one = E.zero) (a b : S) : ∀ k, pw E (E.add a b) ((j + 1 + 1) ^ k) = E.add (pw E a ((j + 1 + 1) ^ k)) (pw E b ((j + 1 + 1) ^ k))
  | 0 => by
    show E.mul E.one (E.add a b) = E.add (E.mul E.one a) (E.mul E.one b)
    rw [E.one_mul, E.one_mul, E.one_mul]
  | k + 1 => by
    show pw E (E.add a b) ((j + 1 + 1) ^ k * (j + 1 + 1))
      = E.add (pw E a ((j + 1 + 1) ^ k * (j + 1 + 1))) (pw E b ((j + 1 + 1) ^ k * (j + 1 + 1)))
    rw [← TwoPower.pwpow, ← TwoPower.pwpow, ← TwoPower.pwpow, frob_pk hpr hp a b k, frob_add E j hpr hp]

theorem frob_pk_sum (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm E (j + 1 + 1) E.one = E.zero) {A : Type} (f : A → S) (k : Nat) : ∀ l : List A,
    pw E (sumK E f l) ((j + 1 + 1) ^ k) = sumK E (fun a => pw E (f a) ((j + 1 + 1) ^ k)) l
  | [] => by
    match pow_succ_ex (j + 1) k with
    | ⟨N, hN⟩ =>
      show pw E E.zero ((j + 1 + 1) ^ k) = E.zero
      rw [hN]
      exact GroupRingFrob.pw_zero_succ' E N
  | a :: l => by
    show pw E (E.add (f a) (sumK E f l)) ((j + 1 + 1) ^ k) = E.add (pw E (f a) ((j + 1 + 1) ^ k)) (sumK E (fun a => pw E (f a) ((j + 1 + 1) ^ k)) l)
    rw [frob_pk E j hpr hp, frob_pk_sum hpr hp f k l]
end

section
variable {R : Type} (K : CRing R) (m : Nat) (c : R)

theorem mono0_mul (s t : R) :
    tmul m K c (GroupRingFrob.mono K m (ring m).zero s) (GroupRingFrob.mono K m (ring m).zero t)
      = GroupRingFrob.mono K m (ring m).zero (K.mul s t) := by
  rw [mono_mul_t, w_zero, show (ring m).add (ring m).zero (ring m).zero = (ring m).zero by lib_ring,
    K.mul_comm (K.mul s t) K.one, K.one_mul]

theorem one_eq : (tring m K c).one = GroupRingFrob.mono K m (ring m).zero K.one :=
  GroupRing.ext K m _ _ (fun d => by
    show gt K m (gone K m) d = _
    unfold gone
    rw [gt_tb, GroupRingFrob.gt_mono, K.one_mul])

theorem mono0_pow (s : R) : ∀ k, pw (tring m K c) (GroupRingFrob.mono K m (ring m).zero s) k
    = GroupRingFrob.mono K m (ring m).zero (pw K s k)
  | 0 => one_eq K m c
  | k + 1 => by
    show tmul m K c (pw (tring m K c) (GroupRingFrob.mono K m (ring m).zero s) k) (GroupRingFrob.mono K m (ring m).zero s) = _
    rw [mono0_pow s k, mono0_mul]
    rfl

theorem mono_split (i : Nat) (hi : i < m + 1) (s : R) :
    GroupRingFrob.mono K m (mk m i) s = tmul m K c (GroupRingFrob.mono K m (ring m).zero s) (pw (tring m K c) (xT K m) i) := by
  rw [x_pow K m c i hi, mono_mul_t, w_zero, show (ring m).add (ring m).zero (mk m i) = mk m i by lib_ring,
    K.mul_comm s K.one, K.one_mul, K.mul_comm s K.one, K.one_mul]

theorem phi_x (hm : 1 < m + 1) (t : Nat) :
    pw (tring m K c) (xT K m) ((m + 1) * t + 1)
      = tmul m K c (GroupRingFrob.mono K m (ring m).zero (pw K c t)) (xT K m) := by
  show tmul m K c (pw (tring m K c) (xT K m) ((m + 1) * t)) (xT K m) = _
  rw [← TwoPower.pwpow, x_pow_top K m c hm, mono0_pow]

theorem phi_mono (hm : 1 < m + 1) (t : Nat) (hferm : ∀ a, pw K a ((m + 1) * t + 1) = a) (i : Nat) (hi : i < m + 1) (s : R) :
    pw (tring m K c) (GroupRingFrob.mono K m (mk m i) s) ((m + 1) * t + 1)
      = GroupRingFrob.mono K m (mk m i) (K.mul s (pw K (pw K c t) i)) := by
  rw [mono_split K m c i hi s, mono_split K m c i hi (K.mul s (pw K (pw K c t) i))]
  show pw (tring m K c) ((tring m K c).mul _ _) _ = (tring m K c).mul _ _
  rw [Frobenius.pw_mul (tring m K c), mono0_pow, hferm, TwoPower.pwpow, Nat.mul_comm i, ← TwoPower.pwpow, phi_x K m c hm t]
  show (tring m K c).mul (GroupRingFrob.mono K m (ring m).zero s)
      (pw (tring m K c) ((tring m K c).mul (GroupRingFrob.mono K m (ring m).zero (pw K c t)) (xT K m)) i)
    = (tring m K c).mul (GroupRingFrob.mono K m (ring m).zero (K.mul s (pw K (pw K c t) i))) (pw (tring m K c) (xT K m) i)
  rw [Frobenius.pw_mul (tring m K c), mono0_pow]
  show (tring m K c).mul (GroupRingFrob.mono K m (ring m).zero s)
      ((tring m K c).mul (GroupRingFrob.mono K m (ring m).zero (pw K (pw K c t) i)) (pw (tring m K c) (xT K m) i))
    = (tring m K c).mul (GroupRingFrob.mono K m (ring m).zero (K.mul s (pw K (pw K c t) i))) (pw (tring m K c) (xT K m) i)
  rw [← (tring m K c).mul_assoc]
  show (tring m K c).mul (tmul m K c (GroupRingFrob.mono K m (ring m).zero s) (GroupRingFrob.mono K m (ring m).zero (pw K (pw K c t) i))) _ = _
  rw [mono0_mul]
end

end TwistPhi

#print axioms TwistPhi.pow_succ_ex
#print axioms TwistPhi.frob_pk
#print axioms TwistPhi.frob_pk_sum
#print axioms TwistPhi.mono0_mul
#print axioms TwistPhi.one_eq
#print axioms TwistPhi.mono0_pow
#print axioms TwistPhi.mono_split
#print axioms TwistPhi.phi_x
#print axioms TwistPhi.phi_mono
