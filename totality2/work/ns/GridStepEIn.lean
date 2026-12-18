/-
  ns/GridStepEIn.lean — T37 goal NS-CN1c-9e4j (3m): ns/GridStepE.cn_step from ns/GridCNIn.cn_grid_fq_in, so the
  gap condition loses only |a|^2 (no bounds of the constant terms, no sum of squared box bounds). Original
  description: an epsilon-step of G795cnR from the lattice: with the hypotheses of ns/GridCN.cn_grid_fq, the coefficients c of the grid point give s = Σ c_i E_i whose midpoint field has all dual
  coordinates within L/lam. If moreover the midpoint field at every s = Σ c_i E_i is recovered from its dual
  coordinates (Bessel-type bound on the box: Σ_box |mfield|² <= Σ_q P'_q², true for an orthogonal basis of norms >= 1 spanning the field), the data a and the basis fields vanish off the
  box, and 4 n (L/lam)² <= ε, then a' = 2s − a is an ε-step of the Crank–Nicolson scheme (Open.NS.CNStepE, via
  ns/CNStepRes.step_e).
    cn_step_in   the statement
  Lean 4 core plus ns/GridCNIn, ns/CNStepRes, hodge/QLe. Proofs by hand.
-/
import ns.GridCNIn
import ns.CNStepRes
import hodge.QLe

namespace GridStepEIn
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr GridExt GridHP GalerkinQ FlatV GalerkinCN CNZero DualSum
  DualM GridCN GridCNIn Open.NS AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **An epsilon-step of the Crank–Nicolson scheme from the lattice.** -/
theorem cn_step_in (dec : DecidableEq Kuhn10.Cfg) (cc K n : Nat) (hc : cc + 1 = K + K) (h L Lp lam e : Q)
    (hh : ratPos.nn h) (hLp : ratPos.nn Lp) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (he : ratPos.nn e) (hne : e ≠ zeroQ)
    (R : Nat) (ν τ ε : Q) (hν : ratPos.nn ν) (hτ : ratPos.nn τ) (a : K3 → V) (E : Nat → K3 → V)
    (hR : ∀ c k, vconj (sfield E c n k) = sfield E c n (kneg k))
    (hdiv : ∀ c k, kdot k (sfield E c n k) = cz)
    (hG : ∀ c, ratPos.nn (A (lsumK (fun k => vdot (sfield E c n k) (sfield E c n k)) (box R))
      (N (sumQ (fun i => M (c i) (c i)) n))))
    (B : Nat → Nat → Nat → Q) (Bl : Nat → Nat → Q)
    (hb : ∀ q i j, q < n → i < n → j < n → Bd (bM R τ (box R) E q i j) (B q i j))
    (hl : ∀ q i, q < n → i < n → Bd (lM ν τ (box R) E q i) (Bl q i))
    (hLq : ∀ q, q < n → ratPos.nn (A Lp (N (A (GridPq.Lq n (B q) (Bl q) h (M h (castN ratR K))) (A h h)))))
    (hL : ratPos.nn (A (A L (N (A h (M lam Lp)))) (N h)))
    (hρL : ratPos.nn (A (M h (castN ratR K)) (N L)))
    (hgap : ratPos.nn (A (A (A
      (M lam (M (A (M h (castN ratR K)) (N L)) (A (M h (castN ratR K)) (N L))))
        (N (M lam (lsumK (fun k => vdot (a k) (a k)) (box R)))))
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) n) (sumQ (fun _ => M L (M h (castN ratR K))) n)))) (N e)))
    (ha : ∀ k, inBox R k = false → a k = vz)
    (hs : ∀ c k, inBox R k = false → sfield E c n k = vz)
    (hPar : ∀ c, ratPos.nn (A (sumQ (fun q => M (dual (box R) (mfield R ν τ a (sfield E c n)) E q)
          (dual (box R) (mfield R ν τ a (sfield E c n)) E q)) n)
      (N (qsum (box R) (fun k => vnorm2 (mfield R ν τ a (sfield E c n) k))))))
    (hε : ratPos.nn (A ε (N (M (M (qI 2) (qI 2)) (sumQ (fun _ => M (M L (invQ lam)) (M L (invQ lam))) n))))) :
    ∃ c : Nat → Q, CNStepE R ν τ ε a (aNext a (sfield E c n)) := by
  obtain ⟨v, _, _, hv⟩ := cn_grid_fq_in dec cc K n hc h L Lp lam e hh hLp hLn hlam hl0 he hne R ν τ hν hτ a E hR hdiv
    hG B Bl hb hl hLq hL hρL hgap
  refine ⟨fun i => gs h K (clv (K + K) v) i, ?_⟩
  apply CNStepRes.step_e R ν τ ε a _ ha (hs _)
  apply QLe.le_of_nn_sub
  have hp := hPar (fun i => gs h K (clv (K + K) v) i)
  have hq : ∀ q, q < n → Bd (dual (box R) (mfield R ν τ a (sfield E (fun i => gs h K (clv (K + K) v) i) n)) E q)
      (M L (invQ lam)) := fun q hq => by
    rw [dual_mfield]
    exact hv q hq
  have S := GridAcP.sum_sq_le (fun q => dual (box R) (mfield R ν τ a (sfield E (fun i => gs h K (clv (K + K) v) i) n)) E q)
    (fun _ => M L (invQ lam)) n hq
  generalize sumQ (fun q => M (dual (box R) (mfield R ν τ a (sfield E (fun i => gs h K (clv (K + K) v) i) n)) E q)
    (dual (box R) (mfield R ν τ a (sfield E (fun i => gs h K (clv (K + K) v) i) n)) E q)) n = W at S hp
  generalize qsum (box R) (fun k => vnorm2 (mfield R ν τ a (sfield E (fun i => gs h K (clv (K + K) v) i) n) k)) = Ms
    at hp ⊢
  generalize sumQ (fun _ => M (M L (invQ lam)) (M L (invQ lam))) n = Bs at S hε
  have e2 : A ε (N (M (M (qI 2) (qI 2)) Ms))
      = A (A ε (N (M (M (qI 2) (qI 2)) Bs))) (M (M (qI 2) (qI 2)) (A (A Bs (N W)) (A W (N Ms)))) := by lib_ring
  show ratPos.nn (A ε (N (M (M (qI 2) (qI 2)) Ms)))
  rw [e2]
  exact ratPos.nn_add _ _ hε (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ ⟨2, rfl⟩ ⟨2, rfl⟩) (ratPos.nn_add _ _ S hp))

end GridStepEIn

#print axioms GridStepEIn.cn_step_in
