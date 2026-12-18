/-
  ns/CNHalf.lean — T37 goal NS-CN1c-9e4j (3k) (the epsilon-step of ns/GridStepE.cn_step on the half-box basis):
  with E = ns/HalfE.bE (HB R) and n = nb (HB R) the basis hypotheses of cn_step are all discharged —
  hR (ns/HalfGB.hR_half), hdiv (hdiv_half), hs (hs_half), hG (hG_half), hPar (ns/MfieldReal.hpar_half, for data a
  that is real and divergence free on the box). What remains are the bound hypotheses of the grid argument
  (hb, hl, hk, hLq, hL, hrhoL, hgap, heps) and the data hypotheses (a vanishes off the box, is real and divergence
  free).
    cn_step_half   the statement
  Lean 4 core plus ns/GridStepE, ns/MfieldReal. Proofs by hand.
-/
import ns.GridStepE
import ns.MfieldReal

namespace CNHalf
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr GridExt GridHP GalerkinQ FlatV GalerkinCN CNZero DualSum
  DualM GridCN Open.NS AcuteSum HalfE HalfGram HalfGB MfieldReal

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **An epsilon-step of the Crank-Nicolson scheme from the half-box basis.** -/
theorem cn_step_half (dec : DecidableEq Kuhn10.Cfg) (cc K : Nat) (hc : cc + 1 = K + K) (h L Lp lam e : Q)
    (hh : ratPos.nn h) (hLp : ratPos.nn Lp) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (he : ratPos.nn e) (hne : e ≠ zeroQ)
    (R : Nat) (ν τ ε : Q) (hν : ratPos.nn ν) (hτ : ratPos.nn τ) (a : K3 → V)
    (B : Nat → Nat → Nat → Q) (Bl : Nat → Nat → Q) (Bk : Nat → Q)
    (hb : ∀ q i j, q < (nb (HB R)) → i < (nb (HB R)) → j < (nb (HB R)) → Bd (bM R τ (box R) (bE (HB R)) q i j) (B q i j))
    (hl : ∀ q i, q < (nb (HB R)) → i < (nb (HB R)) → Bd (lM ν τ (box R) (bE (HB R)) q i) (Bl q i))
    (hk : ∀ q, q < (nb (HB R)) → Bd (dual (box R) a (bE (HB R)) q) (Bk q))
    (hLq : ∀ q, q < (nb (HB R)) → ratPos.nn (A Lp (N (A (GridPq.Lq (nb (HB R)) (B q) (Bl q) h (M h (castN ratR K))) (A h h)))))
    (hL : ratPos.nn (A (A L (N (A h (M lam Lp)))) (N h)))
    (hρL : ratPos.nn (A (M h (castN ratR K)) (N L)))
    (hgap : ratPos.nn (A (A (A
      (M lam (M (A (M h (castN ratR K)) (N L)) (A (M h (castN ratR K)) (N L))))
        (N (M lam (A (lsumK (fun k => vdot (a k) (a k)) (box R))
          (sumQ (fun i => M (Bq (nb (HB R)) B Bl Bk (M h (castN ratR K)) i) (Bq (nb (HB R)) B Bl Bk (M h (castN ratR K)) i)) (nb (HB R)))))))
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) (nb (HB R))) (sumQ (fun _ => M L (M h (castN ratR K))) (nb (HB R)))))) (N e)))
    (ha : ∀ k, inBox R k = false → a k = vz)
    (haR : ∀ k, vconj (a k) = a (kneg k)) (haD : ∀ k, inBox R k = true → kdot k (a k) = cz)
    (hε : ratPos.nn (A ε (N (M (M (qI 2) (qI 2)) (sumQ (fun _ => M (M L (invQ lam)) (M L (invQ lam))) (nb (HB R))))))) :
    ∃ c : Nat → Q, CNStepE R ν τ ε a (aNext a (sfield (bE (HB R)) c (nb (HB R)))) :=
  GridStepE.cn_step dec cc K (nb (HB R)) hc h L Lp lam e hh hLp hLn hlam hl0 he hne R ν τ ε hν hτ a (bE (HB R))
    (hR_half R (nb (HB R))) (hdiv_half R (nb (HB R))) (hG_half R) B Bl Bk hb hl hk hLq hL hρL hgap ha
    (hs_half R (nb (HB R))) (hpar_half R ν τ a haR haD) hε

end CNHalf

#print axioms CNHalf.cn_step_half
