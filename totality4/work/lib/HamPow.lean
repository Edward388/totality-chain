/-
  lib/HamPow.lean — T46 shared library: powers of a quaternion and the characters of SU(2)
  (Hamilton product of lib/HamSplit over any commutative ring; t = 2a, N = N(u)):
    hpow u n          uⁿ
    cayley_ham        u² = t u − N                       (componentwise)
    luc t N n         s_0 = 0, s_1 = 1, s_(n+2) = t s_(n+1) − N s_n
    hpow_luc          u^(n+1) = s_(n+1) u − N s_n
    luc_chU           s_(n+1)(2a, 1) = U_n(a)            (lib/ChebU.chU, the SU(2) characters)
    re_pow_unit       N = 1 ⇒ Re(u^(n+1)) = U_(n+1)(a) − a U_n(a)   (= T_(n+1)(a) by lib/ChebU.T_eq_U)
    hnorm_pow         N(uⁿ) = Nⁿ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HamAxis
import lib.ChebU

namespace LibHamPow
open DetChain LibRing LibHamSplit LibHamSplitInj LibHamSL2

variable {R : Type} (K : CRing R)

def hpow (u : Q4 R) : Nat → Q4 R
  | 0 => hone K
  | n + 1 => hmul K (hpow u n) u

def luc (t N : R) : Nat → R
  | 0 => K.zero
  | 1 => K.one
  | n + 2 => K.add (K.mul t (luc t N (n + 1))) (K.neg (K.mul N (luc t N n)))

theorem cayley_ham : ∀ u : Q4 R, hmul K u u =
    ⟨K.add (K.mul (K.add u.a u.a) u.a) (K.neg (hnorm K u)), K.mul (K.add u.a u.a) u.b,
     K.mul (K.add u.a u.a) u.c, K.mul (K.add u.a u.a) u.d⟩
  | ⟨a, b, c, d⟩ => by
    apply q4_ext <;> (simp only [hmul, hmulG, hnorm]; lib_ring)

theorem hpow_luc (a b c d : R) : ∀ n : Nat,
    hpow K ⟨a, b, c, d⟩ (n + 1) =
      ⟨K.add (K.mul (luc K (K.add a a) (hnorm K ⟨a, b, c, d⟩) (n + 1)) a)
          (K.neg (K.mul (hnorm K ⟨a, b, c, d⟩) (luc K (K.add a a) (hnorm K ⟨a, b, c, d⟩) n))),
       K.mul (luc K (K.add a a) (hnorm K ⟨a, b, c, d⟩) (n + 1)) b,
       K.mul (luc K (K.add a a) (hnorm K ⟨a, b, c, d⟩) (n + 1)) c,
       K.mul (luc K (K.add a a) (hnorm K ⟨a, b, c, d⟩) (n + 1)) d⟩
  | 0 => by
    apply q4_ext <;> (simp only [hpow, hone, hmul, hmulG, luc, hnorm]; lib_ring)
  | n + 1 => by
    show hmul K (hpow K ⟨a, b, c, d⟩ (n + 1)) ⟨a, b, c, d⟩ = _
    rw [hpow_luc a b c d n]
    generalize hN : hnorm K ⟨a, b, c, d⟩ = N
    have hN' : K.add (K.add (K.mul a a) (K.mul b b)) (K.add (K.mul c c) (K.mul d d)) = N := hN
    show _ = (⟨K.add (K.mul (K.add (K.mul (K.add a a) (luc K (K.add a a) N (n + 1))) (K.neg (K.mul N (luc K (K.add a a) N n)))) a)
          (K.neg (K.mul N (luc K (K.add a a) N (n + 1)))),
       K.mul (K.add (K.mul (K.add a a) (luc K (K.add a a) N (n + 1))) (K.neg (K.mul N (luc K (K.add a a) N n)))) b,
       K.mul (K.add (K.mul (K.add a a) (luc K (K.add a a) N (n + 1))) (K.neg (K.mul N (luc K (K.add a a) N n)))) c,
       K.mul (K.add (K.mul (K.add a a) (luc K (K.add a a) N (n + 1))) (K.neg (K.mul N (luc K (K.add a a) N n)))) d⟩ : Q4 R)
    generalize luc K (K.add a a) N (n + 1) = s1
    generalize luc K (K.add a a) N n = s0
    rw [← hN']
    apply q4_ext <;> (simp only [hmul, hmulG]; lib_ring)

theorem luc_chU (a : R) : ∀ n : Nat,
    luc K (K.add a a) K.one (n + 1) = LibPoly.ev K (LibChebU.chU K n) a ∧
    luc K (K.add a a) K.one (n + 2) = LibPoly.ev K (LibChebU.chU K (n + 1)) a
  | 0 => ⟨by show K.one = K.add K.one (K.mul a K.zero); lib_ring,
          by show K.add (K.mul (K.add a a) K.one) (K.neg (K.mul K.one K.zero))
                = K.add K.zero (K.mul a (K.add (K.add K.one K.one) (K.mul a K.zero))); lib_ring⟩
  | n + 1 => match luc_chU a n with
    | ⟨_, h2⟩ => ⟨h2, by
        show K.add (K.mul (K.add a a) (luc K (K.add a a) K.one (n + 2))) (K.neg (K.mul K.one (luc K (K.add a a) K.one (n + 1)))) = _
        rw [LibChebU.ev_U2, h2, (luc_chU a n).1]
        show _ = K.add (K.mul a (K.mul (K.add K.one K.one) _)) _
        generalize LibPoly.ev K (LibChebU.chU K (n + 1)) a = p
        generalize LibPoly.ev K (LibChebU.chU K n) a = q
        lib_ring⟩

theorem re_pow_unit (a b c d : R) (hN : hnorm K ⟨a, b, c, d⟩ = K.one) (n : Nat) :
    (hpow K ⟨a, b, c, d⟩ (n + 1)).a =
      K.add (LibPoly.ev K (LibChebU.chU K (n + 1)) a) (K.neg (K.mul a (LibPoly.ev K (LibChebU.chU K n) a))) := by
  rw [hpow_luc]
  show K.add (K.mul (luc K (K.add a a) (hnorm K ⟨a, b, c, d⟩) (n + 1)) a)
      (K.neg (K.mul (hnorm K ⟨a, b, c, d⟩) (luc K (K.add a a) (hnorm K ⟨a, b, c, d⟩) n))) = _
  rw [hN]
  cases n with
  | zero =>
    show K.add (K.mul K.one a) (K.neg (K.mul K.one K.zero)) =
      K.add (K.add K.zero (K.mul a (K.add (K.add K.one K.one) (K.mul a K.zero)))) (K.neg (K.mul a (K.add K.one (K.mul a K.zero))))
    lib_ring
  | succ m =>
    rw [(luc_chU K a m).2, (luc_chU K a m).1, LibChebU.ev_U2]
    show _ = K.add (K.add (K.mul a (K.mul (K.add K.one K.one) _)) _) _
    generalize LibPoly.ev K (LibChebU.chU K (m + 1)) a = p
    generalize LibPoly.ev K (LibChebU.chU K m) a = q
    lib_ring

theorem hnorm_pow (u : Q4 R) : ∀ n : Nat, hnorm K (hpow K u n) = pw K (hnorm K u) n
  | 0 => by show K.add (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.one; lib_ring
  | n + 1 => by
    show hnorm K (hmul K (hpow K u n) u) = K.mul (pw K (hnorm K u) n) (hnorm K u)
    rw [hnorm_mul, hnorm_pow u n]

end LibHamPow

#print axioms LibHamPow.cayley_ham
#print axioms LibHamPow.hpow_luc
#print axioms LibHamPow.luc_chU
#print axioms LibHamPow.re_pow_unit
#print axioms LibHamPow.hnorm_pow
