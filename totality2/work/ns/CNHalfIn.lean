/-
  ns/CNHalfIn.lean — T37 goal NS-CN1c-9e4j (3m) (the epsilon-step of ns/GridStepEIn.cn_step_in on the half-box
  basis): with E = ns/HalfE.bE (HB R) and n = nb (HB R) the basis hypotheses are discharged as in ns/CNHalf (hR_half,
  hdiv_half, hs_half, hG_half, hpar_half) and the coefficient bounds hb, hl are the absolute values of the
  coefficients (hodge/LoClamp.abs_ge). What remains: the parameter conditions (hLq, hL, hrhoL, hgap with loss |a|^2
  only, heps) and the data hypotheses (a vanishes off the box, is real and divergence free on the box).
    bB, bBl           the bounds |bM|, |lM|
    cn_step_half_in   the statement
  Lean 4 core plus ns/GridStepEIn, ns/MfieldReal, hodge/LoClamp. Proofs by hand.
-/
import ns.GridStepEIn
import hodge.LoClamp
import ns.MfieldReal

namespace CNHalfIn
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr GridExt GridHP GalerkinQ FlatV GalerkinCN CNZero DualSum
  DualM GridCN Open.NS AcuteSum HalfE HalfGram HalfGB MfieldReal Open.RQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The bound of the quadratic coefficients. -/
def bB (R : Nat) (τ : Q) (q i j : Nat) : Q := absQ (bM R τ (box R) (bE (HB R)) q i j)

/-- The bound of the linear coefficients. -/
def bBl (R : Nat) (ν τ : Q) (q i : Nat) : Q := absQ (lM ν τ (box R) (bE (HB R)) q i)

/-- **An epsilon-step of the Crank-Nicolson scheme from the half-box basis.** -/
theorem cn_step_half_in (dec : DecidableEq Kuhn10.Cfg) (cc K : Nat) (hc : cc + 1 = K + K) (h L Lp lam e : Q)
    (hh : ratPos.nn h) (hLp : ratPos.nn Lp) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (he : ratPos.nn e) (hne : e ≠ zeroQ)
    (R : Nat) (ν τ ε : Q) (hν : ratPos.nn ν) (hτ : ratPos.nn τ) (a : K3 → V)
    (hLq : ∀ q, q < (nb (HB R)) → ratPos.nn (A Lp (N (A (GridPq.Lq (nb (HB R)) (bB R τ q) (bBl R ν τ q) h (M h (castN ratR K))) (A h h)))))
    (hL : ratPos.nn (A (A L (N (A h (M lam Lp)))) (N h)))
    (hρL : ratPos.nn (A (M h (castN ratR K)) (N L)))
    (hgap : ratPos.nn (A (A (A
      (M lam (M (A (M h (castN ratR K)) (N L)) (A (M h (castN ratR K)) (N L))))
        (N (M lam (lsumK (fun k => vdot (a k) (a k)) (box R)))))
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) (nb (HB R))) (sumQ (fun _ => M L (M h (castN ratR K))) (nb (HB R)))))) (N e)))
    (ha : ∀ k, inBox R k = false → a k = vz)
    (haR : ∀ k, vconj (a k) = a (kneg k)) (haD : ∀ k, inBox R k = true → kdot k (a k) = cz)
    (hε : ratPos.nn (A ε (N (M (M (GalerkinQ.qI 2) (GalerkinQ.qI 2)) (sumQ (fun _ => M (M L (invQ lam)) (M L (invQ lam))) (nb (HB R))))))) :
    ∃ c : Nat → Q, CNStepE R ν τ ε a (aNext a (sfield (bE (HB R)) c (nb (HB R)))) :=
  GridStepEIn.cn_step_in dec cc K (nb (HB R)) hc h L Lp lam e hh hLp hLn hlam hl0 he hne R ν τ ε hν hτ a (bE (HB R))
    (hR_half R (nb (HB R))) (hdiv_half R (nb (HB R))) (hG_half R) (bB R τ) (bBl R ν τ)
    (fun q i j _ _ _ => LoClamp.abs_ge (bM R τ (box R) (bE (HB R)) q i j))
    (fun q i _ _ => LoClamp.abs_ge (lM ν τ (box R) (bE (HB R)) q i)) hLq hL hρL hgap ha
    (hs_half R (nb (HB R))) (hpar_half R ν τ a haR haD) hε

end CNHalfIn

#print axioms CNHalfIn.bB
#print axioms CNHalfIn.bBl
#print axioms CNHalfIn.cn_step_half_in
