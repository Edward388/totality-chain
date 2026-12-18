/-
  ns/NonlinReal.lean — T37 goal NS-CN1c-9e4j (3j2) (reality of the nonlinear term): if u is real
  (u(-k) = conj u(k)) then so is the Galerkin nonlinearity of ns/GalerkinQ:
      nonlin R u (-k) = conj (nonlin R u k).
  The convolution is reindexed by p to -p (ns/VsumNeg.vsum_neg); the summand at (-k, -p) is the conjugate of the
  summand at (k, p), because q = k - p goes to -q and conj (i (q . u_p) u_q) = i ((-q) . conj u_p) conj u_q;
  the projection commutes with conjugation (ns/ProjReal.proj_real).
    hre, him        the ring identities of one coordinate of the summand
    term_conj       conj (i (q . w) v) = i ((-q) . conj w) conj v
    vconj_vneg, vconj_vz
    ksub_neg        (-k) - (-p) = -(k - p)
    term_neg        the summand at (-k, -p) is the conjugate of the summand at (k, p)
    nonlin_real     the statement
  Lean 4 core plus ns/VsumNeg, ns/ProjReal. Proofs by hand.
-/
import ns.VsumNeg
import ns.ProjReal

namespace NonlinReal
open LibRat LibRing GalerkinQ FlatV TriZero VsumNeg ProjReal

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem hre (a b c a' b' c' w1 w2 w3 x1 x2 x3 vr vi : Q) (ha : a' = N a) (hb : b' = N b) (hc : c' = N c) :
    A (M (N (A (A (M a x1) (M b x2)) (M c x3))) vr) (N (M (A (A (M a w1) (M b w2)) (M c w3)) vi))
      = A (M (N (A (A (M a' (N x1)) (M b' (N x2))) (M c' (N x3)))) vr)
          (N (M (A (A (M a' w1) (M b' w2)) (M c' w3)) (N vi))) := by
  rw [ha, hb, hc]
  lib_ring

theorem him (a b c a' b' c' w1 w2 w3 x1 x2 x3 vr vi : Q) (ha : a' = N a) (hb : b' = N b) (hc : c' = N c) :
    N (A (M (N (A (A (M a x1) (M b x2)) (M c x3))) vi) (M (A (A (M a w1) (M b w2)) (M c w3)) vr))
      = A (M (N (A (A (M a' (N x1)) (M b' (N x2))) (M c' (N x3)))) (N vi))
          (M (A (A (M a' w1) (M b' w2)) (M c' w3)) vr) := by
  rw [ha, hb, hc]
  lib_ring

/-- **Conjugate of one summand.** -/
theorem term_conj (q : K3) (w v : V) :
    vconj (vcm (cI (kdot q w)) v) = vcm (cI (kdot (kneg q) (vconj w))) (vconj v) := by
  have n1 : qI (-q.1) = N (qI q.1) := Triad.qI_neg q.1
  have n2 : qI (-q.2.1) = N (qI q.2.1) := Triad.qI_neg q.2.1
  have n3 : qI (-q.2.2) = N (qI q.2.2) := Triad.qI_neg q.2.2
  exact CNZero.v_ext _ _
    (hre _ _ _ _ _ _ w.x.re w.y.re w.z.re w.x.im w.y.im w.z.im v.x.re v.x.im n1 n2 n3)
    (him _ _ _ _ _ _ w.x.re w.y.re w.z.re w.x.im w.y.im w.z.im v.x.re v.x.im n1 n2 n3)
    (hre _ _ _ _ _ _ w.x.re w.y.re w.z.re w.x.im w.y.im w.z.im v.y.re v.y.im n1 n2 n3)
    (him _ _ _ _ _ _ w.x.re w.y.re w.z.re w.x.im w.y.im w.z.im v.y.re v.y.im n1 n2 n3)
    (hre _ _ _ _ _ _ w.x.re w.y.re w.z.re w.x.im w.y.im w.z.im v.z.re v.z.im n1 n2 n3)
    (him _ _ _ _ _ _ w.x.re w.y.re w.z.re w.x.im w.y.im w.z.im v.z.re v.z.im n1 n2 n3)

theorem g2 (r x : Q) : N (M r x) = M r (N x) := by lib_ring

theorem vconj_vneg (a : V) : vconj (vneg a) = vneg (vconj a) :=
  CNZero.v_ext _ _ rfl (g2 _ _) rfl (g2 _ _) rfl (g2 _ _)

theorem nz0 : N ratR.zero = ratR.zero := by lib_ring

theorem vconj_vz : vconj vz = vz :=
  CNZero.v_ext _ _ rfl nz0 rfl nz0 rfl nz0

theorem ksub_neg (k p : K3) : ksub (kneg k) (kneg p) = kneg (ksub k p) :=
  k_ext (by show -k.1 - -p.1 = -(k.1 - p.1); lib_int) (by show -k.2.1 - -p.2.1 = -(k.2.1 - p.2.1); lib_int)
    (by show -k.2.2 - -p.2.2 = -(k.2.2 - p.2.2); lib_int)

/-- **The summand at (-k, -p) is the conjugate of the summand at (k, p).** -/
theorem term_neg (R : Nat) (u : K3 → V) (hreal : ∀ k, vconj (u k) = u (kneg k)) (k p : K3) :
    (if inBox R (ksub (kneg k) (kneg p)) = true then
        vcm (cI (kdot (ksub (kneg k) (kneg p)) (u (kneg p)))) (u (ksub (kneg k) (kneg p))) else vz)
      = vconj (if inBox R (ksub k p) = true then vcm (cI (kdot (ksub k p) (u p))) (u (ksub k p)) else vz) := by
  rw [ksub_neg, nbox]
  cases hb : inBox R (ksub k p) with
  | true =>
    rw [FlatU.ite_t _ _ rfl, FlatU.ite_t _ _ rfl, ← hreal p, ← hreal (ksub k p)]
    exact (term_conj (ksub k p) (u p) (u (ksub k p))).symm
  | false =>
    rw [FlatU.ite_f _ _ (fun h => Bool.noConfusion h), FlatU.ite_f _ _ (fun h => Bool.noConfusion h)]
    exact vconj_vz.symm

/-- **The nonlinear term of a real field is real.** -/
theorem nonlin_real (R : Nat) (u : K3 → V) (hreal : ∀ k, vconj (u k) = u (kneg k)) (k : K3) :
    nonlin R u (kneg k) = vconj (nonlin R u k) := by
  have s1 : vsum (box R) (fun p => if inBox R (ksub (kneg k) p) = true then
        vcm (cI (kdot (ksub (kneg k) p) (u p))) (u (ksub (kneg k) p)) else vz)
      = vsum (box R) (fun p => vconj (if inBox R (ksub k p) = true then
        vcm (cI (kdot (ksub k p) (u p))) (u (ksub k p)) else vz)) :=
    (vsum_neg R (fun p => if inBox R (ksub (kneg k) p) = true then
        vcm (cI (kdot (ksub (kneg k) p) (u p))) (u (ksub (kneg k) p)) else vz)).symm.trans
      (CNZero.vsum_congr _ _ _ (fun p => term_neg R u hreal k p))
  show vneg (proj (kneg k) (vsum (box R) (fun p => if inBox R (ksub (kneg k) p) = true then
        vcm (cI (kdot (ksub (kneg k) p) (u p))) (u (ksub (kneg k) p)) else vz)))
    = vconj (vneg (proj k (vsum (box R) (fun p => if inBox R (ksub k p) = true then
        vcm (cI (kdot (ksub k p) (u p))) (u (ksub k p)) else vz))))
  rw [s1, ← vsum_conj, ← proj_real, vconj_vneg]

end NonlinReal

#print axioms NonlinReal.hre
#print axioms NonlinReal.him
#print axioms NonlinReal.term_conj
#print axioms NonlinReal.g2
#print axioms NonlinReal.vconj_vneg
#print axioms NonlinReal.nz0
#print axioms NonlinReal.vconj_vz
#print axioms NonlinReal.ksub_neg
#print axioms NonlinReal.term_neg
#print axioms NonlinReal.nonlin_real
