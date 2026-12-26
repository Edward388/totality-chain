/-
  lang/FrobDetN — LGL Shimura step, piece E9 (the Lefschetz count as a determinant). For a 2 × 2 matrix M,
      det (I − M) = 1 − tr M + det M                                        (det_one_sub)
  and for the Frobenius F with tr F = a, det F = q this gives over every extension F_(q^n)
      det (I − F^n) = 1 − s_n(a, q) + q^n                                   (det_count_n)
  which is the Lefschetz count N_n of lang/FrobTrace2.lef_count: the point count is the degree of 1 − F^n
  (count_is_det), the form in which the Grothendieck–Lefschetz trace formula is compared with the isogeny 1 − π^n.
    one2, sub2, det_one_sub, det_count_n, count_is_det
  Lean 4 core plus lang/FrobCharN; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobCharN

namespace FrobDetN

open DetChain LibRing FrobTrace2 WeilPairDet FrobCharN

section
variable {R : Type} (K : CRing R)

/-- the identity matrix. -/
def one2 : M2 R := ⟨K.one, K.zero, K.zero, K.one⟩

/-- I − M. -/
def sub2 (M : M2 R) : M2 R := ⟨K.add K.one (K.neg M.a), K.neg M.b, K.neg M.c, K.add K.one (K.neg M.d)⟩

/-- **det (I − M) = 1 − tr M + det M.** -/
theorem det_one_sub (M : M2 R) : det K (sub2 K M) = K.add (K.add K.one (K.neg (tr K M))) (det K M) := by
  show K.add (K.mul (K.add K.one (K.neg M.a)) (K.add K.one (K.neg M.d))) (K.neg (K.mul (K.neg M.b) (K.neg M.c)))
    = K.add (K.add K.one (K.neg (K.add M.a M.d))) (K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c)))
  lib_ring

/-- **det (I − F^n) = 1 − s_n + q^n.** -/
theorem det_count_n (M : M2 R) (a q : R) (ha : tr K M = a) (hq : det K M = q) (n : Nat) :
    det K (sub2 K (pow2 K M n)) = K.add (K.add K.one (K.neg (sN K a q n))) (powR K q n) := by
  rw [det_one_sub K (pow2 K M n), tr_n K M a ha q hq n, det_n K M q hq n]

/-- **the Lefschetz count N_n = 1 + q^n − tr F^n equals det (I − F^n).** -/
theorem count_is_det (M : M2 R) (q : R) (hq : det K M = q) (N : Nat → R)
    (hN : ∀ n, N n = K.add (K.add K.one (powR K q n)) (K.neg (tr K (pow2 K M n)))) (n : Nat) :
    N n = det K (sub2 K (pow2 K M n)) := by
  rw [lef_count K M q hq N hN n, det_count_n K M (tr K M) q rfl hq n]
  lib_ring

end

end FrobDetN

#print axioms FrobDetN.one2
#print axioms FrobDetN.sub2
#print axioms FrobDetN.det_one_sub
#print axioms FrobDetN.det_count_n
#print axioms FrobDetN.count_is_det
