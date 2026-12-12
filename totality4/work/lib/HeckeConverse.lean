/-
  lib/HeckeConverse.lean — T46 shared library (G1467, agent1 T51): converse of LibHeckeEigen.

  If a is multiplicative across p (a(p^r m) = a(p^r)a(m) for p ∤ m), the prime-power recursion
  a(p^(r+2)) = a(p)a(p^(r+1)) − c·a(p^r) holds, and the constant term satisfies a_0 + c·a_0 = a(p)a_0
  (e.g. a_0 = 0 for cusp forms), then a is a T_p-eigenvector with eigenvalue a(p):
    eig_of_mult    hk p c a n = a(p)·a(n) for every n
  (To show a theta series or an Euler product is a Hecke eigenform it suffices to check multiplicativity
  and the prime-power recursion.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeMult

namespace LibHeckeConverse
open DetChain LibRing LibMod LibHeckeOp LibHeckeEigen LibHeckeMult LibVal

variable {R : Type} (K : CRing R)

theorem eig_of_mult {p : Nat} (hp1 : 1 < p) (c : R) (a : Nat → R)
    (hmult : ∀ r m, ¬ p ∣ m → a (pp p r * m) = K.mul (a (pp p r)) (a m))
    (hrec : ∀ r, a (pp p (r + 2)) = K.add (K.mul (a p) (a (pp p (r + 1)))) (K.neg (K.mul c (a (pp p r)))))
    (h0 : K.add (a 0) (K.mul c (a 0)) = K.mul (a p) (a 0)) (n : Nat) :
    hk K p c a n = K.mul (a p) (a n) := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp1
  have hpp1 : pp p 1 = p := by show p * 1 = p; lib_nat
  cases n with
  | zero =>
    have e := hk_mul K hp0 c a 0
    rw [show p * (p * 0) = 0 by lib_nat] at e
    exact e.trans h0
  | succ n0 =>
    obtain ⟨hsp, hnd⟩ := vp_spec hp1 (Nat.zero_lt_succ n0)
    rw [← pp_pow p] at hsp
    generalize vp p (n0 + 1) = e at hsp
    generalize vpRest p (n0 + 1) = m at hsp hnd
    rw [show n0 + 1 = pp p e * m from hsp]
    cases e with
    | zero =>
      obtain ⟨r, hr⟩ := md_ne_of_not_dvd hp0 hnd
      rw [show pp p 0 * m = m by show 1 * m = m; lib_nat, hk_nd K hr]
      have e1 := hmult 1 m hnd
      rw [hpp1] at e1
      rw [e1]
      lib_ring
    | succ r =>
      rw [show pp p (r + 1) * m = p * (pp p r * m) by show p * pp p r * m = _; lib_nat, hk_mul K hp0,
        show p * (p * (pp p r * m)) = pp p (r + 2) * m by show _ = p * (p * pp p r) * m; lib_nat,
        show p * (pp p r * m) = pp p (r + 1) * m by show _ = p * pp p r * m; lib_nat,
        hmult (r + 2) m hnd, hmult r m hnd, hmult (r + 1) m hnd, hrec r]
      generalize a (pp p (r + 1)) = A1
      generalize a (pp p r) = A0
      generalize a m = M
      generalize a p = P
      lib_ring

end LibHeckeConverse

#print axioms LibHeckeConverse.eig_of_mult
