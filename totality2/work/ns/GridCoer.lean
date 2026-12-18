/-
  ns/GridCoer.lean — T37 goal NS-CN1c-9e4e (the acute bound inside the box): for the dual coordinates
  P_i(c) = <mfield(s), E_i> of the Crank–Nicolson midpoint field at s = Σ c_i E_i (ns/DualSum, ns/CNZero), with s
  real and divergence free, E orthonormal on the box (Σ_k |s_k|² = Σ c_i²), ν >= 0 and h >= 0:
    2 Σ P_i c_i − Σ c_i² + |a|² >= 0.
  Proof: Σ P_i c_i = |s|² − <a, s> + (h/2) Σ ν k² |s_k|² (ns/MfieldDot.mfield_sum, the nonlinear term is orthogonal),
  so the left side is |s − a|² + h Σ ν k² |s_k|². This is hypothesis hbox of ns/GridAcP.ext_hacP with Asq0 = |a|².
    lsum_nn, vdot_nn, k2_nn, sq_dev, lsum_lin3    helpers
    coer                                          the statement
    coer_le                                       the same with Σ c_i² <= |s|² (orthogonal basis, norms >= 1)
  Lean 4 core plus ns/DualM, ns/MfieldDot, ns/CrossBasis. Proofs by hand.
-/
import ns.DualM
import ns.MfieldDot
import ns.CrossBasis
import ns.AcuteSum

namespace GridCoer
open LibRat LibRing GalerkinQ FlatV GalerkinCN CNZero DualSum AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem lsum_nn (f : K3 → Q) (h : ∀ k, ratPos.nn (f k)) : ∀ l : List K3, ratPos.nn (lsumK f l)
  | [] => ratPos.nn_zero
  | k :: l => ratPos.nn_add _ _ (h k) (lsum_nn f h l)

theorem vdot_nn (a : V) : ratPos.nn (vdot a a) := by
  unfold vdot
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
    (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_sq _)) (ratPos.nn_sq _)) (ratPos.nn_sq _)) (ratPos.nn_sq _)

theorem k2_nn (k : K3) : ratPos.nn (k2 k) := by
  show ratPos.nn (qI (k.1 * k.1 + k.2.1 * k.2.1 + k.2.2 * k.2.2))
  rw [← CrossBasis.qI_add, ← CrossBasis.qI_add, ← CrossBasis.qI_mul, ← CrossBasis.qI_mul, ← CrossBasis.qI_mul]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_sq _)

/-- |s − a|² >= 0 written out: |s|² − 2 <a, s> + |a|² >= 0. -/
theorem sq_dev (s a : V) : ratPos.nn (A (A (vdot s s) (N (A (vdot a s) (vdot a s)))) (vdot a a)) := by
  have e : A (A (vdot s s) (N (A (vdot a s) (vdot a s)))) (vdot a a)
      = A (A (A (A (A (M (A s.x.re (N a.x.re)) (A s.x.re (N a.x.re))) (M (A s.x.im (N a.x.im)) (A s.x.im (N a.x.im))))
          (M (A s.y.re (N a.y.re)) (A s.y.re (N a.y.re)))) (M (A s.y.im (N a.y.im)) (A s.y.im (N a.y.im))))
          (M (A s.z.re (N a.z.re)) (A s.z.re (N a.z.re)))) (M (A s.z.im (N a.z.im)) (A s.z.im (N a.z.im))) := by
    unfold vdot
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
    (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_sq _)) (ratPos.nn_sq _)) (ratPos.nn_sq _)) (ratPos.nn_sq _)

theorem lsum_lin3 (f g w : K3 → Q) : ∀ l : List K3,
    lsumK (fun k => A (A (f k) (N (A (g k) (g k)))) (w k)) l
      = A (A (lsumK f l) (N (A (lsumK g l) (lsumK g l)))) (lsumK w l)
  | [] => by
    show ratR.zero = A (A ratR.zero (N (A ratR.zero ratR.zero))) ratR.zero
    lib_ring
  | k :: l => by
    show A (A (A (f k) (N (A (g k) (g k)))) (w k)) (lsumK (fun k => A (A (f k) (N (A (g k) (g k)))) (w k)) l)
      = A (A (A (f k) (lsumK f l)) (N (A (A (g k) (lsumK g l)) (A (g k) (lsumK g l))))) (A (w k) (lsumK w l))
    rw [lsum_lin3 f g w l]
    lib_ring

/-- **The acute bound inside the box.** -/
theorem coer (R n : Nat) (ν h : Q) (hν : ratPos.nn ν) (hh : ratPos.nn h) (a : K3 → V) (E : Nat → K3 → V)
    (c : Nat → Q)
    (hR : ∀ k, vconj (sfield E c n k) = sfield E c n (kneg k))
    (hdiv : ∀ k, kdot k (sfield E c n k) = cz)
    (hG : lsumK (fun k => vdot (sfield E c n k) (sfield E c n k)) (box R) = sumQ (fun i => M (c i) (c i)) n) :
    ratPos.nn (A (A (A (sumQ (fun i => M (dual (box R) (mfield R ν h a (sfield E c n)) E i) (c i)) n)
        (sumQ (fun i => M (dual (box R) (mfield R ν h a (sfield E c n)) E i) (c i)) n))
        (N (sumQ (fun i => M (c i) (c i)) n)))
      (lsumK (fun k => vdot (a k) (a k)) (box R))) := by
  have e1 : sumQ (fun i => M (dual (box R) (mfield R ν h a (sfield E c n)) E i) (c i)) n
      = sumQ (fun i => M (c i) (dual (box R) (mfield R ν h a (sfield E c n)) E i)) n :=
    BdLip.sum_congr _ _ (fun i => by lib_ring) n
  rw [e1, dual_sum (box R) (mfield R ν h a (sfield E c n)) E c n,
    MfieldDot.mfield_sum R ν h a (sfield E c n) hR hdiv, ← hG]
  have hV : ratPos.nn (lsumK (fun k => M (mulQ ν (k2 k)) (vdot (sfield E c n k) (sfield E c n k))) (box R)) :=
    lsum_nn _ (fun k => ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hν (k2_nn k)) (vdot_nn _)) (box R)
  have hc : ratPos.nn (mulQ halfQ h) := ratPos.nn_mul _ _ BdLip.half_nn hh
  have hD := lsum_nn _ (fun k => sq_dev (sfield E c n k) (a k)) (box R)
  rw [lsum_lin3 (fun k => vdot (sfield E c n k) (sfield E c n k)) (fun k => vdot (a k) (sfield E c n k))
    (fun k => vdot (a k) (a k))] at hD
  generalize lsumK (fun k => M (mulQ ν (k2 k)) (vdot (sfield E c n k) (sfield E c n k))) (box R) = Vs at hV ⊢
  generalize lsumK (fun k => vdot (sfield E c n k) (sfield E c n k)) (box R) = S at hD ⊢
  generalize lsumK (fun k => vdot (a k) (sfield E c n k)) (box R) = P at hD ⊢
  generalize lsumK (fun k => vdot (a k) (a k)) (box R) = Aa at hD ⊢
  generalize mulQ halfQ h = cc at hc ⊢
  have e : A (A (A (A (A S (N P)) (M cc Vs)) (A (A S (N P)) (M cc Vs))) (N S)) Aa
      = A (A (A S (N (A P P))) Aa) (A (M cc Vs) (M cc Vs)) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ hD (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hc hV) (ratPos.nn_mul _ _ hc hV))

/-- **The acute bound with an orthogonal basis of norms >= 1**: only Σ c_i² <= Σ_k |s_k|² is needed. -/
theorem coer_le (R n : Nat) (ν h : Q) (hν : ratPos.nn ν) (hh : ratPos.nn h) (a : K3 → V) (E : Nat → K3 → V)
    (c : Nat → Q)
    (hR : ∀ k, vconj (sfield E c n k) = sfield E c n (kneg k))
    (hdiv : ∀ k, kdot k (sfield E c n k) = cz)
    (hG : ratPos.nn (A (lsumK (fun k => vdot (sfield E c n k) (sfield E c n k)) (box R))
      (N (sumQ (fun i => M (c i) (c i)) n)))) :
    ratPos.nn (A (A (A (sumQ (fun i => M (dual (box R) (mfield R ν h a (sfield E c n)) E i) (c i)) n)
        (sumQ (fun i => M (dual (box R) (mfield R ν h a (sfield E c n)) E i) (c i)) n))
        (N (sumQ (fun i => M (c i) (c i)) n)))
      (lsumK (fun k => vdot (a k) (a k)) (box R))) := by
  have e1 : sumQ (fun i => M (dual (box R) (mfield R ν h a (sfield E c n)) E i) (c i)) n
      = sumQ (fun i => M (c i) (dual (box R) (mfield R ν h a (sfield E c n)) E i)) n :=
    BdLip.sum_congr _ _ (fun i => by lib_ring) n
  rw [e1, dual_sum (box R) (mfield R ν h a (sfield E c n)) E c n,
    MfieldDot.mfield_sum R ν h a (sfield E c n) hR hdiv]
  have hV : ratPos.nn (lsumK (fun k => M (mulQ ν (k2 k)) (vdot (sfield E c n k) (sfield E c n k))) (box R)) :=
    lsum_nn _ (fun k => ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hν (k2_nn k)) (vdot_nn _)) (box R)
  have hc : ratPos.nn (mulQ halfQ h) := ratPos.nn_mul _ _ BdLip.half_nn hh
  have hD := lsum_nn _ (fun k => sq_dev (sfield E c n k) (a k)) (box R)
  rw [lsum_lin3 (fun k => vdot (sfield E c n k) (sfield E c n k)) (fun k => vdot (a k) (sfield E c n k))
    (fun k => vdot (a k) (a k))] at hD
  generalize lsumK (fun k => M (mulQ ν (k2 k)) (vdot (sfield E c n k) (sfield E c n k))) (box R) = Vs at hV ⊢
  generalize lsumK (fun k => vdot (sfield E c n k) (sfield E c n k)) (box R) = S at hD hG ⊢
  generalize lsumK (fun k => vdot (a k) (sfield E c n k)) (box R) = P at hD ⊢
  generalize lsumK (fun k => vdot (a k) (a k)) (box R) = Aa at hD ⊢
  generalize sumQ (fun i => M (c i) (c i)) n = C at hG ⊢
  generalize mulQ halfQ h = cc at hc ⊢
  have e : A (A (A (A (A S (N P)) (M cc Vs)) (A (A S (N P)) (M cc Vs))) (N C)) Aa
      = A (A (A (A S (N (A P P))) Aa) (A S (N C))) (A (M cc Vs) (M cc Vs)) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ hD hG) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hc hV) (ratPos.nn_mul _ _ hc hV))

end GridCoer

#print axioms GridCoer.lsum_nn
#print axioms GridCoer.vdot_nn
#print axioms GridCoer.k2_nn
#print axioms GridCoer.sq_dev
#print axioms GridCoer.lsum_lin3
#print axioms GridCoer.coer
#print axioms GridCoer.coer_le
