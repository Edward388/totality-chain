/-
  lang/WeierTrans — LGL Shimura step, piece E10 (the discriminant is invariant under x ↦ x + r). For
  y^2 = x^3 + a_2 x^2 + a_4 x + a_6 the cubic discriminant dcub = a_2^2 a_4^2 − 4 a_4^3 − 4 a_2^3 a_6 − 27 a_6^2 + 18 a_2 a_4 a_6
  (Δ = 16 dcub, discG) satisfies, for a_2' = a_2 + 3 r, a_4' = a_4 + 2 a_2 r + 3 r^2, a_6' = a_6 + a_4 r + a_2 r^2 + r^3,
      dcub(a_2', a_4', a_6') = dcub(a_2, a_4, a_6),   Δ' = Δ                                  (disc_trans_r, disc_trans)
  Proof (avoiding one large identity with numerals, which exhausted the kernel): the numerals 3 and 2 are kept as
  atoms h, w; the expansion in r is a polynomial identity in h, w (exp_gen, 58 monomials, coefficients at most 6), and each
  coefficient polynomial cf_k_j(h, w) of a_2^i a_4^j a_6^l r^k vanishes at h = 3, w = 2 (cf_k_j_zero, small).
    dcubH, trA2H, trA4H, trA6, cf_k_j, exp_gen, cf_k_j_zero, dcub, discG, disc_trans_r, disc_trans
  Lean 4 core plus lang/WeierC4; proofs by hand (lib_ring), no axioms.
-/
import lang.WeierC4

namespace WeierTrans

open DetChain LibRing WeierC4

section
variable {R : Type} (K : CRing R)

/-- the cubic discriminant with the numerals 3, 2 as parameters h, w. -/
def dcubH (h w a2 a4 a6 : R) : R :=
  K.add (K.add (K.add (K.add (K.neg (K.mul (K.mul w w) (K.mul (K.mul a2 (K.mul a2 a2)) a6)))
      (K.mul (K.mul a2 a2) (K.mul a4 a4))) (K.mul (K.mul w (K.mul h h)) (K.mul a2 (K.mul a4 a6))))
      (K.neg (K.mul (K.mul w w) (K.mul a4 (K.mul a4 a4)))))
    (K.neg (K.mul (K.mul h (K.mul h h)) (K.mul a6 a6)))

def trA2H (h r a2 : R) : R := K.add a2 (K.mul h r)
def trA4H (h w r a2 a4 : R) : R := K.add (K.add a4 (K.mul (K.mul w a2) r)) (K.mul h (K.mul r r))
def trA6 (r a2 a4 a6 : R) : R :=
  K.add (K.add (K.add a6 (K.mul a4 r)) (K.mul a2 (K.mul r r))) (K.mul r (K.mul r r))

def cf1_0 (h w : R) : R :=
  K.add (K.neg (K.mul (K.add (K.one) K.one) (K.mul (K.mul (h) h) h))) (K.mul (K.mul (K.mul (h) h) h) w)

def cf1_1 (h w : R) : R :=
  K.add (K.add (K.neg (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (w) w) w))) (K.mul (K.add (K.one) K.one) (h))) (K.mul (K.mul (h) h) w)

def cf1_2 (h w : R) : R :=
  K.add (K.neg (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (h) w) w))) (K.mul (K.mul (K.mul (h) h) w) w)

def cf1_3 (_h w : R) : R :=
  K.add (K.mul (K.add (K.one) K.one) (w)) (K.neg (K.mul (w) w))

def cf2_0 (h w : R) : R :=
  K.add (K.add (K.add (K.neg (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (h) w) w))) (K.mul (h) h)) (K.neg (K.mul (K.mul (h) h) h))) (K.mul (K.mul (K.mul (h) h) h) w)

def cf2_1 (h w : R) : R :=
  K.add (K.add (K.add (K.neg (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (K.mul (h) h) w) w))) (K.neg (K.mul (K.add (K.one) K.one) (K.mul (K.mul (h) h) h)))) (K.mul (K.mul (K.mul (h) h) h) w)) (K.mul (K.mul (K.mul (K.mul (h) h) h) w) w)

def cf2_2 (h w : R) : R :=
  K.add (K.add (K.add (K.add (K.add (K.neg (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (K.mul (w) w) w) w))) (K.mul (K.add (K.one) K.one) (h))) (K.mul (K.add (K.add (K.add (K.one) K.one) K.one) K.one) (K.mul (h) w))) (K.neg (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (h) w) w)))) (K.mul (K.mul (h) h) w)) (K.mul (K.mul (K.mul (h) h) w) w)

def cf3_0 (h w : R) : R :=
  K.add (K.add (K.neg (K.mul (K.add (K.one) K.one) (K.mul (K.mul (h) h) h))) (K.neg (K.mul (K.mul (K.mul (K.mul (h) h) h) w) w))) (K.mul (K.mul (K.mul (K.mul (h) h) h) h) w)

def cf3_1 (h w : R) : R :=
  K.add (K.add (K.add (K.add (K.add (K.add (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add (K.one) K.one) K.one) K.one) K.one) K.one) (K.mul (K.mul (K.mul (h) w) w) w))) (K.mul (K.add (K.add (K.add (K.one) K.one) K.one) K.one) (K.mul (h) h))) (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (h) h) w))) (K.neg (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (K.mul (h) h) w) w)))) (K.neg (K.mul (K.add (K.one) K.one) (K.mul (K.mul (h) h) h)))) (K.mul (K.add (K.one) K.one) (K.mul (K.mul (K.mul (h) h) h) w))) (K.mul (K.mul (K.mul (K.mul (h) h) h) w) w)

def cf3_2 (h w : R) : R :=
  K.add (K.add (K.add (K.add (K.neg (K.mul (w) w)) (K.neg (K.mul (K.mul (K.mul (K.mul (w) w) w) w) w))) (K.mul (K.add (K.one) K.one) (K.mul (h) w))) (K.neg (K.mul (K.mul (h) w) w))) (K.mul (K.mul (K.mul (h) h) w) w)

def cf4_0 (h w : R) : R :=
  K.add (K.add (K.add (K.neg (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (K.mul (h) h) w) w))) (K.mul (K.mul (K.mul (h) h) h) w)) (K.neg (K.mul (K.mul (K.mul (K.mul (h) h) h) w) w))) (K.mul (K.mul (K.mul (K.mul (h) h) h) h) w)

def cf4_1 (h w : R) : R :=
  K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.neg (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (h) w) w))) (K.neg (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (K.mul (K.mul (h) w) w) w) w)))) (K.mul (h) h)) (K.mul (K.add (K.add (K.add (K.one) K.one) K.one) K.one) (K.mul (K.mul (h) h) w))) (K.neg (K.mul (K.mul (K.mul (h) h) w) w))) (K.neg (K.mul (K.mul (h) h) h))) (K.mul (K.mul (K.mul (h) h) h) w)) (K.mul (K.mul (K.mul (K.mul (h) h) h) w) w)

def cf5_0 (h w : R) : R :=
  K.add (K.add (K.add (K.neg (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (K.mul (h) h) w) w))) (K.neg (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (K.mul (K.mul (h) h) w) w) w)))) (K.mul (K.add (K.add (K.one) K.one) K.one) (K.mul (K.mul (K.mul (h) h) h) w))) (K.mul (K.mul (K.mul (K.mul (h) h) h) h) w)

def cf6_0 (h w : R) : R :=
  K.add (K.add (K.add (K.neg (K.mul (K.mul (h) h) h)) (K.neg (K.mul (K.add (K.one) K.one) (K.mul (K.mul (K.mul (K.mul (h) h) h) w) w)))) (K.mul (K.mul (K.mul (h) h) h) h)) (K.mul (K.mul (K.mul (K.mul (h) h) h) h) w)

/-- the expansion in r with h, w as atoms. -/
theorem exp_gen (h w r a2 a4 a6 : R) :
    dcubH K h w (trA2H K h r a2) (trA4H K h w r a2 a4) (trA6 K r a2 a4 a6)
      = K.add (dcubH K h w a2 a4 a6) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (cf1_0 K h w) (K.mul (K.mul (a4) a6) r)) (K.mul (cf1_1 K h w) (K.mul (K.mul (K.mul (a2) a4) a4) r))) (K.mul (cf1_2 K h w) (K.mul (K.mul (K.mul (a2) a2) a6) r))) (K.mul (cf1_3 K h w) (K.mul (K.mul (K.mul (K.mul (a2) a2) a2) a4) r))) (K.mul (cf2_0 K h w) (K.mul (K.mul (K.mul (a4) a4) r) r))) (K.mul (cf2_1 K h w) (K.mul (K.mul (K.mul (a2) a6) r) r))) (K.mul (cf2_2 K h w) (K.mul (K.mul (K.mul (K.mul (a2) a2) a4) r) r))) (K.mul (cf3_0 K h w) (K.mul (K.mul (K.mul (a6) r) r) r))) (K.mul (cf3_1 K h w) (K.mul (K.mul (K.mul (K.mul (a2) a4) r) r) r))) (K.mul (cf3_2 K h w) (K.mul (K.mul (K.mul (K.mul (K.mul (a2) a2) a2) r) r) r))) (K.mul (cf4_0 K h w) (K.mul (K.mul (K.mul (K.mul (a4) r) r) r) r))) (K.mul (cf4_1 K h w) (K.mul (K.mul (K.mul (K.mul (K.mul (a2) a2) r) r) r) r))) (K.mul (cf5_0 K h w) (K.mul (K.mul (K.mul (K.mul (K.mul (a2) r) r) r) r) r))) (K.mul (cf6_0 K h w) (K.mul (K.mul (K.mul (K.mul (K.mul (r) r) r) r) r) r))) := by
  unfold dcubH trA2H trA4H trA6 cf1_0 cf1_1 cf1_2 cf1_3 cf2_0 cf2_1 cf2_2 cf3_0 cf3_1 cf3_2 cf4_0 cf4_1 cf5_0 cf6_0
  lib_ring

theorem cf1_0_zero : cf1_0 K (three K) (two K) = K.zero := by
  unfold cf1_0 three two
  lib_ring

theorem cf1_1_zero : cf1_1 K (three K) (two K) = K.zero := by
  unfold cf1_1 three two
  lib_ring

theorem cf1_2_zero : cf1_2 K (three K) (two K) = K.zero := by
  unfold cf1_2 three two
  lib_ring

theorem cf1_3_zero : cf1_3 K (three K) (two K) = K.zero := by
  unfold cf1_3 two
  lib_ring

theorem cf2_0_zero : cf2_0 K (three K) (two K) = K.zero := by
  unfold cf2_0 three two
  lib_ring

theorem cf2_1_zero : cf2_1 K (three K) (two K) = K.zero := by
  unfold cf2_1 three two
  lib_ring

theorem cf2_2_zero : cf2_2 K (three K) (two K) = K.zero := by
  unfold cf2_2 three two
  lib_ring

theorem cf3_0_zero : cf3_0 K (three K) (two K) = K.zero := by
  unfold cf3_0 three two
  lib_ring

theorem cf3_1_zero : cf3_1 K (three K) (two K) = K.zero := by
  unfold cf3_1 three two
  lib_ring

theorem cf3_2_zero : cf3_2 K (three K) (two K) = K.zero := by
  unfold cf3_2 three two
  lib_ring

theorem cf4_0_zero : cf4_0 K (three K) (two K) = K.zero := by
  unfold cf4_0 three two
  lib_ring

theorem cf4_1_zero : cf4_1 K (three K) (two K) = K.zero := by
  unfold cf4_1 three two
  lib_ring

theorem cf5_0_zero : cf5_0 K (three K) (two K) = K.zero := by
  unfold cf5_0 three two
  lib_ring

theorem cf6_0_zero : cf6_0 K (three K) (two K) = K.zero := by
  unfold cf6_0 three two
  lib_ring

/-- the cubic discriminant. -/
def dcub (a2 a4 a6 : R) : R := dcubH K (three K) (two K) a2 a4 a6

/-- Δ = 16 · dcub. -/
def discG (a2 a4 a6 : R) : R := K.mul (K.mul (K.mul (two K) (two K)) (K.mul (two K) (two K))) (dcub K a2 a4 a6)

/-- **the cubic discriminant is invariant under x ↦ x + r.** -/
theorem disc_trans_r (r a2 a4 a6 : R) :
    dcub K (trA2 K r a2) (trA4 K r a2 a4) (trA6 K r a2 a4 a6) = dcub K a2 a4 a6 := by
  show dcubH K (three K) (two K) (trA2H K (three K) r a2) (trA4H K (three K) (two K) r a2 a4) (trA6 K r a2 a4 a6)
    = dcubH K (three K) (two K) a2 a4 a6
  rw [exp_gen K (three K) (two K) r a2 a4 a6, cf1_0_zero K, cf1_1_zero K, cf1_2_zero K, cf1_3_zero K, cf2_0_zero K, cf2_1_zero K, cf2_2_zero K, cf3_0_zero K, cf3_1_zero K, cf3_2_zero K, cf4_0_zero K, cf4_1_zero K, cf5_0_zero K, cf6_0_zero K]
  lib_ring

/-- **Δ is invariant under x ↦ x + r.** -/
theorem disc_trans (r a2 a4 a6 : R) :
    discG K (trA2 K r a2) (trA4 K r a2 a4) (trA6 K r a2 a4 a6) = discG K a2 a4 a6 := by
  show K.mul (K.mul (K.mul (two K) (two K)) (K.mul (two K) (two K))) (dcub K (trA2 K r a2) (trA4 K r a2 a4) (trA6 K r a2 a4 a6))
    = K.mul (K.mul (K.mul (two K) (two K)) (K.mul (two K) (two K))) (dcub K a2 a4 a6)
  rw [disc_trans_r K r a2 a4 a6]

end

end WeierTrans

#print axioms WeierTrans.dcubH
#print axioms WeierTrans.trA2H
#print axioms WeierTrans.trA4H
#print axioms WeierTrans.trA6
#print axioms WeierTrans.cf1_0
#print axioms WeierTrans.cf1_1
#print axioms WeierTrans.cf1_2
#print axioms WeierTrans.cf1_3
#print axioms WeierTrans.cf2_0
#print axioms WeierTrans.cf2_1
#print axioms WeierTrans.cf2_2
#print axioms WeierTrans.cf3_0
#print axioms WeierTrans.cf3_1
#print axioms WeierTrans.cf3_2
#print axioms WeierTrans.cf4_0
#print axioms WeierTrans.cf4_1
#print axioms WeierTrans.cf5_0
#print axioms WeierTrans.cf6_0
#print axioms WeierTrans.exp_gen
#print axioms WeierTrans.cf1_0_zero
#print axioms WeierTrans.cf1_1_zero
#print axioms WeierTrans.cf1_2_zero
#print axioms WeierTrans.cf1_3_zero
#print axioms WeierTrans.cf2_0_zero
#print axioms WeierTrans.cf2_1_zero
#print axioms WeierTrans.cf2_2_zero
#print axioms WeierTrans.cf3_0_zero
#print axioms WeierTrans.cf3_1_zero
#print axioms WeierTrans.cf3_2_zero
#print axioms WeierTrans.cf4_0_zero
#print axioms WeierTrans.cf4_1_zero
#print axioms WeierTrans.cf5_0_zero
#print axioms WeierTrans.cf6_0_zero
#print axioms WeierTrans.dcub
#print axioms WeierTrans.discG
#print axioms WeierTrans.disc_trans_r
#print axioms WeierTrans.disc_trans
