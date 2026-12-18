/-
  ns/ProjDiv.lean — T37 goal NS-CN1c-9e4j (3j1) (the Leray projection of ns/GalerkinQ is divergence free): for an
  integer mode k with |k|^2 = k . k nonzero (every box mode, ns/HalfBasis.k_nz) and every complex 3-vector w,
      k . proj k w = 0,
  since k . (w - k (k . w)/|k|^2) = (k . w)(1 - |k|^2 / |k|^2). Same identity as ns/Leray.div_free, written for
  the Gaussian-rational vectors of the scheme.
    cx_ext       equality of Gaussian rationals by parts
    gen          the ring identity
    k2_nz        k . k nonzero gives |k|^2 nonzero in Q
    proj_div     the statement
    proj_div_box the statement on box modes
  Lean 4 core plus ns/ModeBesselZ, ns/HalfBasis. Proofs by hand.
-/
import ns.ModeBesselZ
import ns.HalfBasis

namespace ProjDiv
open LibRat LibRing GalerkinQ CrossBasis ModeBesselZ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem cx_ext {a b : Cx} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a with
  | mk ar ai =>
    cases b with
    | mk br bi =>
      cases h1
      cases h2
      rfl

/-- **The ring identity behind the divergence of the projection.** -/
theorem gen (a b c u1 u2 u3 ι : Q) (h : M (A (A (M a a) (M b b)) (M c c)) ι = ratR.one) :
    A (A (M a (A u1 (M (N ratR.one) (M a (M ι (A (A (M a u1) (M b u2)) (M c u3)))))))
         (M b (A u2 (M (N ratR.one) (M b (M ι (A (A (M a u1) (M b u2)) (M c u3))))))))
      (M c (A u3 (M (N ratR.one) (M c (M ι (A (A (M a u1) (M b u2)) (M c u3))))))) = ratR.zero := by
  calc A (A (M a (A u1 (M (N ratR.one) (M a (M ι (A (A (M a u1) (M b u2)) (M c u3)))))))
           (M b (A u2 (M (N ratR.one) (M b (M ι (A (A (M a u1) (M b u2)) (M c u3))))))))
        (M c (A u3 (M (N ratR.one) (M c (M ι (A (A (M a u1) (M b u2)) (M c u3)))))))
      = M (A (A (M a u1) (M b u2)) (M c u3)) (A ratR.one (N (M (A (A (M a a) (M b b)) (M c c)) ι))) := by lib_ring
    _ = M (A (A (M a u1) (M b u2)) (M c u3)) (A ratR.one (N ratR.one)) := by rw [h]
    _ = ratR.zero := by lib_ring

theorem k2_nz (k : K3) (hk : dot3 k k ≠ 0) : k2 k ≠ zeroQ := by
  intro h
  have h0 : qI (dot3 k k) = qI 0 := h
  have e : dot3 k k * 1 = 0 * 1 := (normQ_eq_iff _ _ _ _ _ _).1 h0
  apply hk
  calc dot3 k k = dot3 k k * 1 := by lib_int
    _ = 0 * 1 := e
    _ = 0 := by lib_int

theorem hX (k : K3) (hk : dot3 k k ≠ 0) :
    M (A (A (M (qI k.1) (qI k.1)) (M (qI k.2.1) (qI k.2.1))) (M (qI k.2.2) (qI k.2.2))) (invQ (k2 k)) = ratR.one := by
  rw [← qI_dot k k]
  exact mul_invQ (k2 k) (k2_nz k hk)

/-- **The projection is divergence free.** -/
theorem proj_div (k : K3) (w : V) (hk : dot3 k k ≠ 0) : kdot k (proj k w) = cz :=
  cx_ext (gen (qI k.1) (qI k.2.1) (qI k.2.2) w.x.re w.y.re w.z.re (invQ (k2 k)) (hX k hk))
    (gen (qI k.1) (qI k.2.1) (qI k.2.2) w.x.im w.y.im w.z.im (invQ (k2 k)) (hX k hk))

theorem proj_div_box (R : Nat) (k : K3) (hb : inBox R k = true) (w : V) : kdot k (proj k w) = cz :=
  proj_div k w (HalfBasis.k_nz R k hb)

end ProjDiv

#print axioms ProjDiv.cx_ext
#print axioms ProjDiv.gen
#print axioms ProjDiv.k2_nz
#print axioms ProjDiv.hX
#print axioms ProjDiv.proj_div
#print axioms ProjDiv.proj_div_box
