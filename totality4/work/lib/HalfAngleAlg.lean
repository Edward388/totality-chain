/-
  lib/HalfAngleAlg.lean — T46 shared library: the rotation algebra c·I + s·X (X² = −I) over a commutative ring,
  and the exact half-angle point (agent3 T45C-b5c: (C' I + S' X)^8 = C I + S X).
    rmul_comm, rmul_assoc   (c, s)·(c', s') = (cc' − ss', cs' + sc') is commutative and associative
    nrm_mul                 N(pq) = N(p) N(q),  N(c, s) = c² + s²
    rpow_add                p^(m+n) = p^m p^n
    rpow_double             q·q = p ⇒ q^(2n) = p^n
    half_sq                 2h² = 1 + c, c² + s² = 1, h u = 1, 2 w = 1, s' = s u w ⇒ (h, s')² = (c, s)
    half_nrm                same hypotheses ⇒ h² + s'² = 1
    half_pow8               three half-angle points q1² = p, q2² = q1, q3² = q2 ⇒ q3^8 = p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingTac

namespace LibHalfAngleAlg
open DetChain LibRing

variable {R : Type} (K : CRing R)

def two : R := K.add K.one K.one

/-- Product of c I + s X and c' I + s' X when X² = −I. -/
def rmul (p q : R × R) : R × R :=
  (sub K (K.mul p.1 q.1) (K.mul p.2 q.2), K.add (K.mul p.1 q.2) (K.mul p.2 q.1))

def nrm (p : R × R) : R := K.add (K.mul p.1 p.1) (K.mul p.2 p.2)

def rone : R × R := (K.one, K.zero)

def rpow (p : R × R) : Nat → R × R
  | 0 => rone K
  | n + 1 => rmul K (rpow p n) p

theorem pair_eq {a b c d : R} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := h1 ▸ h2 ▸ rfl

theorem rmul_comm (p q : R × R) : rmul K p q = rmul K q p :=
  pair_eq (by unfold sub; lib_ring) (by lib_ring)

theorem rmul_assoc (p q r : R × R) : rmul K (rmul K p q) r = rmul K p (rmul K q r) :=
  pair_eq (by show sub K (K.mul (sub K (K.mul p.1 q.1) (K.mul p.2 q.2)) r.1)
                (K.mul (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) r.2)
              = sub K (K.mul p.1 (sub K (K.mul q.1 r.1) (K.mul q.2 r.2)))
                (K.mul p.2 (K.add (K.mul q.1 r.2) (K.mul q.2 r.1))); unfold sub; lib_ring)
    (by show K.add (K.mul (sub K (K.mul p.1 q.1) (K.mul p.2 q.2)) r.2)
                (K.mul (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) r.1)
              = K.add (K.mul p.1 (K.add (K.mul q.1 r.2) (K.mul q.2 r.1)))
                (K.mul p.2 (sub K (K.mul q.1 r.1) (K.mul q.2 r.2))); unfold sub; lib_ring)

theorem rmul_one (p : R × R) : rmul K p (rone K) = p := by
  cases p with
  | mk a b =>
    exact pair_eq (by show sub K (K.mul a K.one) (K.mul b K.zero) = a; unfold sub; lib_ring)
      (by show K.add (K.mul a K.zero) (K.mul b K.one) = b; lib_ring)

theorem nrm_mul (p q : R × R) : nrm K (rmul K p q) = K.mul (nrm K p) (nrm K q) := by
  show K.add (K.mul (sub K (K.mul p.1 q.1) (K.mul p.2 q.2)) (sub K (K.mul p.1 q.1) (K.mul p.2 q.2)))
      (K.mul (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)))
    = K.mul (K.add (K.mul p.1 p.1) (K.mul p.2 p.2)) (K.add (K.mul q.1 q.1) (K.mul q.2 q.2))
  unfold sub; lib_ring

theorem rpow_add (p : R × R) (m : Nat) : ∀ n, rpow K p (m + n) = rmul K (rpow K p m) (rpow K p n)
  | 0 => (rmul_one K (rpow K p m)).symm
  | n + 1 => by
    show rmul K (rpow K p (m + n)) p = rmul K (rpow K p m) (rmul K (rpow K p n) p)
    rw [rpow_add p m n, rmul_assoc]

theorem rpow_double {p q : R × R} (hq : rmul K q q = p) : ∀ n, rpow K q (n + n) = rpow K p n
  | 0 => rfl
  | n + 1 => by
    show rpow K q ((n + 1 + n) + 1) = rpow K p (n + 1)
    rw [Nat.succ_add n n]
    show rmul K (rmul K (rpow K q (n + n)) q) q = rmul K (rpow K p n) p
    rw [← rpow_double hq n, ← hq]
    exact rmul_assoc K _ q q

section half
variable {c s h u w : R} (h2 : K.mul (two K) (K.mul h h) = K.add K.one c)
  (hcs : K.add (K.mul c c) (K.mul s s) = K.one) (hu : K.mul h u = K.one) (hw : K.mul (two K) w = K.one)

include h2 hw in
theorem hh : K.mul h h = K.mul (K.add K.one c) w :=
  calc K.mul h h = K.mul (K.mul (two K) (K.mul h h)) w := by
          rw [show K.mul (K.mul (two K) (K.mul h h)) w = K.mul (K.mul h h) (K.mul (two K) w) by lib_ring, hw]
          lib_ring
    _ = K.mul (K.add K.one c) w := by rw [h2]

include h2 hcs hu hw in
theorem ss : K.mul (K.mul (K.mul s u) w) (K.mul (K.mul s u) w) = K.mul (sub K K.one c) w := by
  have e1 : K.mul s s = sub K K.one (K.mul c c) := by
    rw [← hcs]; unfold sub; lib_ring
  calc K.mul (K.mul (K.mul s u) w) (K.mul (K.mul s u) w) = K.mul (K.mul (K.mul s s) (K.mul u u)) (K.mul w w) := by
          lib_ring
    _ = K.mul (K.mul (K.mul (sub K K.one c) (K.mul (two K) (K.mul h h))) (K.mul u u)) (K.mul w w) := by
          rw [e1, h2]; unfold sub; lib_ring
    _ = K.mul (K.mul (sub K K.one c) (K.mul (K.mul h u) (K.mul h u))) (K.mul (two K) (K.mul w w)) := by lib_ring
    _ = K.mul (sub K K.one c) w := by
          rw [hu, show K.mul (two K) (K.mul w w) = K.mul (K.mul (two K) w) w by lib_ring, hw]; lib_ring

include h2 hcs hu hw in
theorem half_sq : rmul K (h, K.mul (K.mul s u) w) (h, K.mul (K.mul s u) w) = (c, s) := by
  refine pair_eq ?_ ?_
  · show sub K (K.mul h h) (K.mul (K.mul (K.mul s u) w) (K.mul (K.mul s u) w)) = c
    rw [hh K h2 hw, ss K h2 hcs hu hw]
    calc sub K (K.mul (K.add K.one c) w) (K.mul (sub K K.one c) w) = K.mul c (K.mul (two K) w) := by
            unfold sub two; lib_ring
      _ = c := by rw [hw]; lib_ring
  · show K.add (K.mul h (K.mul (K.mul s u) w)) (K.mul (K.mul (K.mul s u) w) h) = s
    calc K.add (K.mul h (K.mul (K.mul s u) w)) (K.mul (K.mul (K.mul s u) w) h)
          = K.mul s (K.mul (K.mul h u) (K.mul (two K) w)) := by unfold two; lib_ring
      _ = s := by rw [hu, hw]; lib_ring

include h2 hcs hu hw in
theorem half_nrm : nrm K (h, K.mul (K.mul s u) w) = K.one := by
  show K.add (K.mul h h) (K.mul (K.mul (K.mul s u) w) (K.mul (K.mul s u) w)) = K.one
  rw [hh K h2 hw, ss K h2 hcs hu hw]
  calc K.add (K.mul (K.add K.one c) w) (K.mul (sub K K.one c) w) = K.mul (two K) w := by unfold sub two; lib_ring
    _ = K.one := hw

end half

theorem half_pow8 {p q1 q2 q3 : R × R} (e1 : rmul K q1 q1 = p) (e2 : rmul K q2 q2 = q1)
    (e3 : rmul K q3 q3 = q2) : rpow K q3 8 = p := by
  have a3 : rpow K q3 8 = rpow K q2 4 := rpow_double K e3 4
  have a2 : rpow K q2 4 = rpow K q1 2 := rpow_double K e2 2
  have a1 : rpow K q1 2 = rpow K p 1 := rpow_double K e1 1
  rw [a3, a2, a1]
  show rmul K (rone K) p = p
  rw [rmul_comm]; exact rmul_one K p

end LibHalfAngleAlg

#print axioms LibHalfAngleAlg.rmul_assoc
#print axioms LibHalfAngleAlg.nrm_mul
#print axioms LibHalfAngleAlg.rpow_add
#print axioms LibHalfAngleAlg.rpow_double
#print axioms LibHalfAngleAlg.half_sq
#print axioms LibHalfAngleAlg.half_nrm
#print axioms LibHalfAngleAlg.half_pow8

#print axioms LibHalfAngleAlg.pair_eq
#print axioms LibHalfAngleAlg.rmul_comm
#print axioms LibHalfAngleAlg.rmul_one
#print axioms LibHalfAngleAlg.hh
#print axioms LibHalfAngleAlg.ss
