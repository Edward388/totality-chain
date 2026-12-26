/-
  lang/WeilPairDet — LGL Shimura step, piece E8 (Poincaré duality on H^1 of a genus one curve fixes det Frobenius).
  On H^1 with basis e_1, e_2 the cup product (Weil pairing) is the symplectic form ω(v, w) = v_1 w_2 − v_2 w_1. For a
  2 × 2 matrix M (lang/FrobTrace2.M2):
      ω(M v, M w) = det M · ω(v, w)                                   (omega_mul)
  so if Frobenius multiplies the pairing by q (duality: H^2 = Q_ℓ(−1), F acts on H^2 by q), det F = q (det_of_pair),
  and then det F^n = q^n (det_pow) and Cayley–Hamilton F² − (tr F) F + (det F) I = 0 (cayley2) gives
  F² − a F + q = 0: the characteristic polynomial X² − a X + q of the Lefschetz count, from duality alone.
    app, omega, omega_mul, det_of_pair, det_mul2, det_pow, cayley2
  Lean 4 core plus lang/FrobTrace2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace WeilPairDet

open DetChain LibRing FrobTrace2

section
variable {R : Type} (K : CRing R)

/-- M (x, y) = (a x + b y, c x + d y). -/
def app (M : M2 R) (x y : R) : R × R := (K.add (K.mul M.a x) (K.mul M.b y), K.add (K.mul M.c x) (K.mul M.d y))

/-- ω(v, w) = v_1 w_2 − v_2 w_1. -/
def omega (v w : R × R) : R := K.add (K.mul v.1 w.2) (K.neg (K.mul v.2 w.1))

/-- **ω(M v, M w) = det M · ω(v, w).** -/
theorem omega_mul (M : M2 R) (x y u t : R) :
    omega K (app K M x y) (app K M u t) = K.mul (det K M) (omega K (x, y) (u, t)) := by
  obtain ⟨a, b, c, d⟩ := M
  show K.add (K.mul (K.add (K.mul a x) (K.mul b y)) (K.add (K.mul c u) (K.mul d t)))
      (K.neg (K.mul (K.add (K.mul c x) (K.mul d y)) (K.add (K.mul a u) (K.mul b t))))
    = K.mul (K.add (K.mul a d) (K.neg (K.mul b c))) (K.add (K.mul x t) (K.neg (K.mul y u)))
  lib_ring

/-- **if F multiplies the pairing by q then det F = q.** -/
theorem det_of_pair (M : M2 R) (q : R)
    (h : omega K (app K M K.one K.zero) (app K M K.zero K.one) = K.mul q (omega K (K.one, K.zero) (K.zero, K.one))) :
    det K M = q := by
  have e1 : omega K (app K M K.one K.zero) (app K M K.zero K.one) = K.mul (det K M) K.one := by
    rw [omega_mul K M]
    show K.mul (det K M) (K.add (K.mul K.one K.one) (K.neg (K.mul K.zero K.zero))) = K.mul (det K M) K.one
    have e : K.add (K.mul K.one K.one) (K.neg (K.mul K.zero K.zero)) = (K.one : R) := by lib_ring
    rw [e]
  have e2 : omega K ((K.one : R), (K.zero : R)) ((K.zero : R), (K.one : R)) = K.one := by
    show K.add (K.mul K.one K.one) (K.neg (K.mul K.zero K.zero)) = K.one
    lib_ring
  rw [e2] at h
  have e3 : det K M = K.mul (det K M) K.one := by lib_ring
  rw [e3, ← e1, h]
  lib_ring

/-- **det (M N) = det M det N.** -/
theorem det_mul2 (M N : M2 R) : det K (mul2 K M N) = K.mul (det K M) (det K N) := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨e, f, g, h⟩ := N
  show K.add (K.mul (K.add (K.mul a e) (K.mul b g)) (K.add (K.mul c f) (K.mul d h)))
      (K.neg (K.mul (K.add (K.mul a f) (K.mul b h)) (K.add (K.mul c e) (K.mul d g))))
    = K.mul (K.add (K.mul a d) (K.neg (K.mul b c))) (K.add (K.mul e h) (K.neg (K.mul f g)))
  lib_ring

/-- **det F^n = q^n when det F = q.** -/
theorem det_pow (M : M2 R) (q : R) (hq : det K M = q) : ∀ n, det K (pow2 K M n) = powR K q n
  | 0 => by
    show K.add (K.mul K.one K.one) (K.neg (K.mul K.zero K.zero)) = K.one
    lib_ring
  | n + 1 => by
    show det K (mul2 K M (pow2 K M n)) = K.mul q (powR K q n)
    rw [det_mul2 K M (pow2 K M n), hq, det_pow M q hq n]

/-- **Cayley–Hamilton: M² − (tr M) M + (det M) I = 0, entrywise.** -/
theorem cayley2 (M : M2 R) :
    K.add (K.add (mul2 K M M).a (K.neg (K.mul (tr K M) M.a))) (det K M) = K.zero
    ∧ K.add (mul2 K M M).b (K.neg (K.mul (tr K M) M.b)) = K.zero
    ∧ K.add (mul2 K M M).c (K.neg (K.mul (tr K M) M.c)) = K.zero
    ∧ K.add (K.add (mul2 K M M).d (K.neg (K.mul (tr K M) M.d))) (det K M) = K.zero := by
  obtain ⟨a, b, c, d⟩ := M
  refine ⟨?_, ?_, ?_, ?_⟩
  · show K.add (K.add (K.add (K.mul a a) (K.mul b c)) (K.neg (K.mul (K.add a d) a))) (K.add (K.mul a d) (K.neg (K.mul b c))) = K.zero
    lib_ring
  · show K.add (K.add (K.mul a b) (K.mul b d)) (K.neg (K.mul (K.add a d) b)) = K.zero
    lib_ring
  · show K.add (K.add (K.mul c a) (K.mul d c)) (K.neg (K.mul (K.add a d) c)) = K.zero
    lib_ring
  · show K.add (K.add (K.add (K.mul c b) (K.mul d d)) (K.neg (K.mul (K.add a d) d))) (K.add (K.mul a d) (K.neg (K.mul b c))) = K.zero
    lib_ring

end

end WeilPairDet

#print axioms WeilPairDet.app
#print axioms WeilPairDet.omega
#print axioms WeilPairDet.omega_mul
#print axioms WeilPairDet.det_of_pair
#print axioms WeilPairDet.det_mul2
#print axioms WeilPairDet.det_pow
#print axioms WeilPairDet.cayley2
