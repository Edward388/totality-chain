/-
  lang/FrobTrace2 — LGL Shimura step, piece E9 (Lefschetz fixed points, curve case, linear-algebra core): for a
  2 × 2 matrix M (the Frobenius on H^1 of an elliptic curve), M^2 N = tr(M) M N − det(M) N on traces (tr_mm), so
  the traces t_n = tr(M^n) satisfy t_(n+2) = tr(M) t_(n+1) − det(M) t_n (tr_rec) and equal the sequence s_n of
  (tr M, det M) with s_0 = 2, s_1 = tr M (sN, tr_pow). Hence every point count of the Lefschetz form
      N_n = 1 + q^n − tr(M^n)                                    (H^0, H^1, H^2 of ranks 1, 2, 1)
  is 1 + q^n − s_n(a, q) with a = tr M, q = det M (lef_count), and two Frobenius matrices with the same trace and
  determinant have the same counts over every F_(q^n) (tr_pow_eq).
    M2, mul2, pow2, tr, det, tr_mm, tr_rec, sN, tr_pow, tr_pow_eq, powR, lef_count
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace FrobTrace2

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- a 2 × 2 matrix (a b; c d). -/
structure M2 (R : Type) where
  a : R
  b : R
  c : R
  d : R

def mul2 (M N : M2 R) : M2 R :=
  ⟨K.add (K.mul M.a N.a) (K.mul M.b N.c), K.add (K.mul M.a N.b) (K.mul M.b N.d),
   K.add (K.mul M.c N.a) (K.mul M.d N.c), K.add (K.mul M.c N.b) (K.mul M.d N.d)⟩

/-- M^n. -/
def pow2 (M : M2 R) : Nat → M2 R
  | 0 => ⟨K.one, K.zero, K.zero, K.one⟩
  | n + 1 => mul2 K M (pow2 M n)

def tr (M : M2 R) : R := K.add M.a M.d

def det (M : M2 R) : R := K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c))

/-- **tr(M M N) = tr(M) tr(M N) − det(M) tr(N) (Cayley–Hamilton on traces).** -/
theorem tr_mm (M N : M2 R) :
    tr K (mul2 K M (mul2 K M N)) = K.add (K.mul (tr K M) (tr K (mul2 K M N))) (K.neg (K.mul (det K M) (tr K N))) := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨e, f, g, h⟩ := N
  show K.add (K.add (K.mul a (K.add (K.mul a e) (K.mul b g))) (K.mul b (K.add (K.mul c e) (K.mul d g))))
      (K.add (K.mul c (K.add (K.mul a f) (K.mul b h))) (K.mul d (K.add (K.mul c f) (K.mul d h))))
    = K.add (K.mul (K.add a d) (K.add (K.add (K.mul a e) (K.mul b g)) (K.add (K.mul c f) (K.mul d h))))
      (K.neg (K.mul (K.add (K.mul a d) (K.neg (K.mul b c))) (K.add e h)))
  lib_ring

theorem tr_rec (M : M2 R) (n : Nat) :
    tr K (pow2 K M (n + 2)) = K.add (K.mul (tr K M) (tr K (pow2 K M (n + 1)))) (K.neg (K.mul (det K M) (tr K (pow2 K M n)))) :=
  tr_mm K M (pow2 K M n)

/-- s_0 = 2, s_1 = a, s_(n+2) = a s_(n+1) − q s_n. -/
def sN (a q : R) : Nat → R
  | 0 => K.add K.one K.one
  | 1 => a
  | n + 2 => K.add (K.mul a (sN a q (n + 1))) (K.neg (K.mul q (sN a q n)))

/-- **tr(M^n) = s_n(tr M, det M).** -/
theorem tr_pow (M : M2 R) : ∀ n, tr K (pow2 K M n) = sN K (tr K M) (det K M) n
  | 0 => rfl
  | 1 => by
    obtain ⟨a, b, c, d⟩ := M
    show K.add (K.add (K.mul a K.one) (K.mul b K.zero)) (K.add (K.mul c K.zero) (K.mul d K.one)) = K.add a d
    lib_ring
  | n + 2 => by
    rw [tr_rec K M n, tr_pow M (n + 1), tr_pow M n]
    rfl

/-- **equal trace and determinant give equal traces of all powers.** -/
theorem tr_pow_eq (M N : M2 R) (ht : tr K M = tr K N) (hd : det K M = det K N) (n : Nat) :
    tr K (pow2 K M n) = tr K (pow2 K N n) := by
  rw [tr_pow K M n, tr_pow K N n, ht, hd]

/-- q^n. -/
def powR (q : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul q (powR q n)

/-- **Lefschetz counts N_n = 1 + q^n − tr(M^n) are 1 + q^n − s_n(tr M, q).** -/
theorem lef_count (M : M2 R) (q : R) (hq : det K M = q) (N : Nat → R)
    (hN : ∀ n, N n = K.add (K.add K.one (powR K q n)) (K.neg (tr K (pow2 K M n)))) (n : Nat) :
    N n = K.add (K.add K.one (powR K q n)) (K.neg (sN K (tr K M) q n)) := by
  rw [hN n, tr_pow K M n, hq]

end

end FrobTrace2

#print axioms FrobTrace2.mul2
#print axioms FrobTrace2.pow2
#print axioms FrobTrace2.tr
#print axioms FrobTrace2.det
#print axioms FrobTrace2.tr_mm
#print axioms FrobTrace2.tr_rec
#print axioms FrobTrace2.sN
#print axioms FrobTrace2.tr_pow
#print axioms FrobTrace2.tr_pow_eq
#print axioms FrobTrace2.powR
#print axioms FrobTrace2.lef_count
