/-
  lang/TwistIter — T49 (Kummer step): **iterates of the Frobenius Φ(u) = u^Q on K[x]/(x^n − c)** (lang/TwistPhi), when
  K has prime characteristic p, Q = p^e = n t + 1 and a^Q = a on K. With ω = c^t:
    decompT              u = Σ_a u(a) x^a in K[x]/(x^n − c)
    phi_sum, phi_mono'   Φ is additive on finite sums; Φ(s x^a) = s ω^a x^a
    phiN_sum, phiN_mono  the same for Φ^k: Φ^k(s x^a) = s (ω^a)^k x^a
    phiN_gen             Φ^k(u) = Σ_a u(a) (ω^a)^k x^a
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TwistPhi

namespace TwistIter

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius TwistRing TwistFrob TwistPhi

variable {R : Type} (K : CRing R) (m : Nat) (c : R) (t : Nat)

def Phi (u : V R (m + 1)) : V R (m + 1) := pw (tring m K c) u ((m + 1) * t + 1)

def phiN : Nat → V R (m + 1) → V R (m + 1)
  | 0, u => u
  | k + 1, u => Phi K m c t (phiN k u)

theorem decompT (u : V R (m + 1)) :
    u = sumK (tring m K c) (fun a => GroupRingFrob.mono K m a (gt K m u a)) (GroupRing.L m) :=
  GroupRing.ext K m _ _ (fun d => by
    rw [TwistFrob.gt_sum]
    have e : sumK K (fun a => gt K m (GroupRingFrob.mono K m a (gt K m u a)) d) (GroupRing.L m)
        = sumK K (fun a => K.mul (delta K a d) (gt K m u a)) (GroupRing.L m) :=
      sumK_ext K _ _ (fun a => by rw [GroupRingFrob.gt_mono, delta_symm, K.mul_comm]) _
    rw [e]
    exact (pick K _ (CMInert.complete_allZ m K) _ d).symm)

theorem phi_sum (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (m + 1) * t + 1)
    {A : Type} (f : A → V R (m + 1)) (l : List A) :
    Phi K m c t (sumK (tring m K c) f l) = sumK (tring m K c) (fun a => Phi K m c t (f a)) l := by
  unfold Phi
  rw [← hQ]
  exact frob_pk_sum (tring m K c) j hpr (char_T K m c _ hp) f e l

theorem phi_mono' (hm : 1 < m + 1) (hferm : ∀ a, pw K a ((m + 1) * t + 1) = a) (a : Zp m) (s : R) :
    Phi K m c t (GroupRingFrob.mono K m a s) = GroupRingFrob.mono K m a (K.mul s (pw K (pw K c t) a.val)) := by
  have e := phi_mono K m c hm t hferm a.val a.property s
  rw [mk_val] at e
  exact e

theorem phiN_mono (hm : 1 < m + 1) (hferm : ∀ a, pw K a ((m + 1) * t + 1) = a) (a : Zp m) (s : R) :
    ∀ k, phiN K m c t k (GroupRingFrob.mono K m a s) = GroupRingFrob.mono K m a (K.mul s (pw K (pw K (pw K c t) a.val) k))
  | 0 => by
    show GroupRingFrob.mono K m a s = GroupRingFrob.mono K m a (K.mul s K.one)
    rw [K.mul_comm, K.one_mul]
  | k + 1 => by
    show Phi K m c t (phiN K m c t k (GroupRingFrob.mono K m a s)) = _
    rw [phiN_mono hm hferm a s k, phi_mono' K m c t hm hferm, K.mul_assoc]
    rfl

theorem phiN_sum (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (m + 1) * t + 1)
    {A : Type} (f : A → V R (m + 1)) (l : List A) :
    ∀ k, phiN K m c t k (sumK (tring m K c) f l) = sumK (tring m K c) (fun a => phiN K m c t k (f a)) l
  | 0 => rfl
  | k + 1 => by
    show Phi K m c t (phiN K m c t k (sumK (tring m K c) f l)) = _
    rw [phiN_sum j e hpr hp hQ f l k, phi_sum K m c t j e hpr hp hQ]
    rfl

/-- **Φ^k(u) = Σ_a u(a) (ω^a)^k x^a.** -/
theorem phiN_gen (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (m + 1) * t + 1)
    (hm : 1 < m + 1) (hferm : ∀ a, pw K a ((m + 1) * t + 1) = a) (u : V R (m + 1)) (k : Nat) :
    phiN K m c t k u = sumK (tring m K c)
      (fun a => GroupRingFrob.mono K m a (K.mul (gt K m u a) (pw K (pw K (pw K c t) a.val) k))) (GroupRing.L m) := by
  have h := congrArg (phiN K m c t k) (decompT K m c u)
  rw [h, phiN_sum K m c t j e hpr hp hQ]
  exact sumK_ext (tring m K c) _ _ (fun a => phiN_mono K m c t hm hferm a (gt K m u a) k) _

end TwistIter

#print axioms TwistIter.Phi
#print axioms TwistIter.phiN
#print axioms TwistIter.decompT
#print axioms TwistIter.phi_sum
#print axioms TwistIter.phi_mono'
#print axioms TwistIter.phiN_mono
#print axioms TwistIter.phiN_sum
#print axioms TwistIter.phiN_gen
