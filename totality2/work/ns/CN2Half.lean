/-
  ns/CN2Half.lean — T37 goal G795cnB2-c5 (iv) (the epsilon-step of ns/GridStepEIn.cn_step_in on the planar basis):
  with E = ns/Basis2D.bE2 (H2 R) (two fields per planar half-box mode, ns/Half2GB.H2) and n = nb2 (H2 R) the basis
  hypotheses are hR_bE2, hdiv_bE2, hs_bE2 (ns/Basis2D), the Gram bound hG2 (ns/Half2GB) and the Bessel bound hpar2
  (ns/Mfield2D, for two-dimensional data a); the coefficient bounds are absolute values (hodge/LoClamp.abs_ge), as
  ns/CNHalfIn for the three-dimensional basis.
    bB2, bBl2        the bounds |bM|, |lM|
    cn_step_2d_in    the statement
  Lean 4 core plus ns/CNHalfIn, ns/Mfield2D. Proofs by hand.
-/
import ns.CNHalfIn
import ns.Mfield2D

namespace CN2Half
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr GridExt GridHP GalerkinQ FlatV GalerkinCN CNZero DualSum
  DualM GridCN Open.NS AcuteSum HalfE HalfGram HalfGB MfieldReal Open.RQ Basis2D Half2GB Mfield2D Plane2DS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The bound of the quadratic coefficients. -/
def bB2 (R : Nat) (τ : Q) (q i j : Nat) : Q := absQ (bM R τ (box R) (bE2 (H2 R)) q i j)

/-- The bound of the linear coefficients. -/
def bBl2 (R : Nat) (ν τ : Q) (q i : Nat) : Q := absQ (lM ν τ (box R) (bE2 (H2 R)) q i)

/-- **An epsilon-step of the Crank-Nicolson scheme from the planar basis** (two-dimensional data a). -/
theorem cn_step_2d_in (dec : DecidableEq Kuhn10.Cfg) (cc K : Nat) (hc : cc + 1 = K + K) (h L Lp lam e : Q)
    (hh : ratPos.nn h) (hLp : ratPos.nn Lp) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (he : ratPos.nn e) (hne : e ≠ zeroQ)
    (R : Nat) (ν τ ε : Q) (hν : ratPos.nn ν) (hτ : ratPos.nn τ) (a : K3 → V)
    (hLq : ∀ q, q < (nb2 (H2 R)) → ratPos.nn (A Lp (N (A (GridPq.Lq (nb2 (H2 R)) (bB2 R τ q) (bBl2 R ν τ q) h (M h (castN ratR K))) (A h h)))))
    (hL : ratPos.nn (A (A L (N (A h (M lam Lp)))) (N h)))
    (hρL : ratPos.nn (A (M h (castN ratR K)) (N L)))
    (hgap : ratPos.nn (A (A (A
      (M lam (M (A (M h (castN ratR K)) (N L)) (A (M h (castN ratR K)) (N L))))
        (N (M lam (lsumK (fun k => vdot (a k) (a k)) (box R)))))
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) (nb2 (H2 R))) (sumQ (fun _ => M L (M h (castN ratR K))) (nb2 (H2 R)))))) (N e)))
    (ha : ∀ k, inBox R k = false → a k = vz)
    (haR : ∀ k, vconj (a k) = a (kneg k)) (haD : ∀ k, inBox R k = true → kdot k (a k) = cz)
    (ψa : K3 → Cx) (haT : TwoD a ψa)
    (hε : ratPos.nn (A ε (N (M (M (GalerkinQ.qI 2) (GalerkinQ.qI 2)) (sumQ (fun _ => M (M L (invQ lam)) (M L (invQ lam))) (nb2 (H2 R))))))) :
    ∃ c : Nat → Q, CNStepE R ν τ ε a (aNext a (sfield (bE2 (H2 R)) c (nb2 (H2 R)))) :=
  GridStepEIn.cn_step_in dec cc K (nb2 (H2 R)) hc h L Lp lam e hh hLp hLn hlam hl0 he hne R ν τ ε hν hτ a (bE2 (H2 R))
    (hR_bE2 (H2 R) (h2_neg R) (nb2 (H2 R))) (hdiv_bE2 (H2 R) (nb2 (H2 R))) (hG2 R) (bB2 R τ) (bBl2 R ν τ)
    (fun q i j _ _ _ => LoClamp.abs_ge (bM R τ (box R) (bE2 (H2 R)) q i j))
    (fun q i _ _ => LoClamp.abs_ge (lM ν τ (box R) (bE2 (H2 R)) q i)) hLq hL hρL hgap ha
    (hs_bE2 R (H2 R) (fun h hh => (h2_mem R h hh).1) (nb2 (H2 R))) (hpar2 R ν τ a ψa haR haD haT) hε

end CN2Half

#print axioms CNHalfIn.bB
#print axioms CNHalfIn.bBl
#print axioms CNHalfIn.cn_step_half_in

#print axioms CN2Half.bB2
#print axioms CN2Half.bBl2
#print axioms CN2Half.cn_step_2d_in
