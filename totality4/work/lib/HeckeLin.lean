/-
  lib/HeckeLin.lean — T46 shared library (G1446, agent1 T51): linearity of T_p and the operator U_p (p ∣ level).

    hk_add, hk_smul   T_p (a + b) = T_p a + T_p b,  T_p (s·a) = s·T_p a        (LibHeckeOp.hk)
    up p a n = a(p n)  (U_p on Γ0(N) for p ∣ N),   up_comm: U_p U_q = U_q U_p
    up_eig            U_p a = λ a  ⇒  a(p^r m) = λ^r a(m)                       (p^r = LibHeckeEigen.pp p r)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeEigen

namespace LibHeckeLin
open DetChain LibRing LibMod LibHeckeOp LibHeckeEigen

variable {R : Type} (K : CRing R)

theorem hk_add (p : Nat) (c : R) (a b : Nat → R) (n : Nat) :
    hk K p c (fun i => K.add (a i) (b i)) n = K.add (hk K p c a n) (hk K p c b n) := by
  unfold hk
  cases Nat.beq (md p n) 0
  · show K.add (K.add (a (p * n)) (b (p * n))) K.zero = K.add (K.add (a (p * n)) K.zero) (K.add (b (p * n)) K.zero); lib_ring
  · show K.add (K.add (a (p * n)) (b (p * n))) (K.mul c (K.add (a (dv p n)) (b (dv p n))))
      = K.add (K.add (a (p * n)) (K.mul c (a (dv p n)))) (K.add (b (p * n)) (K.mul c (b (dv p n)))); lib_ring

theorem hk_smul (p : Nat) (c s : R) (a : Nat → R) (n : Nat) :
    hk K p c (fun i => K.mul s (a i)) n = K.mul s (hk K p c a n) := by
  unfold hk
  cases Nat.beq (md p n) 0
  · show K.add (K.mul s (a (p * n))) K.zero = K.mul s (K.add (a (p * n)) K.zero); lib_ring
  · show K.add (K.mul s (a (p * n))) (K.mul c (K.mul s (a (dv p n))))
      = K.mul s (K.add (a (p * n)) (K.mul c (a (dv p n)))); lib_ring

/-- U_p on coefficient sequences. -/
def up (p : Nat) (a : Nat → R) (n : Nat) : R := a (p * n)

theorem up_comm (p q : Nat) (a : Nat → R) (n : Nat) : up p (up q a) n = up q (up p a) n := by
  show a (q * (p * n)) = a (p * (q * n))
  rw [show q * (p * n) = p * (q * n) by lib_nat]

theorem up_eig (p : Nat) (l : R) (a : Nat → R) (heig : ∀ n, up p a n = K.mul l (a n)) (m : Nat) :
    ∀ r, a (pp p r * m) = K.mul (pw K l r) (a m)
  | 0 => by
    show a (1 * m) = K.mul K.one (a m)
    rw [show 1 * m = m by lib_nat]; lib_ring
  | r + 1 => by
    have e := heig (pp p r * m)
    show a (p * pp p r * m) = K.mul (K.mul (pw K l r) l) (a m)
    rw [show p * pp p r * m = p * (pp p r * m) by lib_nat]
    show up p a (pp p r * m) = _
    rw [e, up_eig p l a heig m r]
    lib_ring

end LibHeckeLin

#print axioms LibHeckeLin.hk_add
#print axioms LibHeckeLin.hk_smul
#print axioms LibHeckeLin.up_comm
#print axioms LibHeckeLin.up_eig
