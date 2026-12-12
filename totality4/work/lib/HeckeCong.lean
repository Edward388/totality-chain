/-
  lib/HeckeCong.lean — T46 shared library (G1466, agent1 T51): Hecke operators preserve congruences; twists with χ(p) = 0.

    hk_cong      a = b + m·e pointwise ⇒ T_p a = T_p b + m·T_p e      (congruences mod m are Hecke-stable)
    eig_cong     two normalized T_p-eigenvectors with a = b + m·e have eigenvalues l_a = l_b + m·e(p)
    tw_up_zero   χ(p·n) = 0 for all n (e.g. p ∣ conductor) ⇒ U_p (χ·a) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeTwist
import lib.HeckeLin
import lib.HeckePowOp

namespace LibHeckeCong
open DetChain LibRing LibMod LibHeckeOp LibHeckeEigen LibHeckeLin LibHeckeTwist LibHeckePowOp

variable {R : Type} (K : CRing R)

theorem hk_cong (p : Nat) (c m : R) (a b e : Nat → R) (h : ∀ n, a n = K.add (b n) (K.mul m (e n))) (n : Nat) :
    hk K p c a n = K.add (hk K p c b n) (K.mul m (hk K p c e n)) := by
  rw [hk_ext K p c a (fun i => K.add (b i) (K.mul m (e i))) h n, hk_add, hk_smul]

theorem eig_cong {p : Nat} (hp1 : 1 < p) (c m la lb : R) (a b e : Nat → R)
    (ha : ∀ n, hk K p c a n = K.mul la (a n)) (hb : ∀ n, hk K p c b n = K.mul lb (b n))
    (ha1 : a 1 = K.one) (hb1 : b 1 = K.one) (h : ∀ n, a n = K.add (b n) (K.mul m (e n))) :
    la = K.add lb (K.mul m (e p)) := by
  rw [← eig_one K hp1 c la a ha ha1, ← eig_one K hp1 c lb b hb hb1]
  exact h p

theorem tw_up_zero (p : Nat) (χ a : Nat → R) (hz : ∀ n, χ (p * n) = K.zero) (n : Nat) :
    up p (tw K χ a) n = K.zero := by
  show K.mul (χ (p * n)) (a (p * n)) = K.zero
  rw [hz n]; lib_ring

end LibHeckeCong

#print axioms LibHeckeCong.hk_cong
#print axioms LibHeckeCong.eig_cong
#print axioms LibHeckeCong.tw_up_zero
