/-
  ns/GridCNIn.lean — T37 goal NS-CN1c-9e4j (3m) (the lattice existence step with the acute condition only on the
  grid): ns/GridCN.cn_grid with the acute hypothesis taken from ns/GridStepBIn, so that it is needed only at grid
  points, where the extension Pg has no overshoot (ns/GridCN.over_zero) and the box coercivity ns/GridCoer.coer_le
  applies directly. The loss in the gap condition is then |a|^2 alone (the sum of the squared box bounds Bq of
  ns/GridCN is gone, and with it the bounds Bk of the constant terms).
    cOf         the coefficients of a grid point
    cn_grid_in     the statement
    cn_grid_fq_in  the approximate solution in the box (as ns/GridCN.cn_grid_fq)
  Lean 4 core plus ns/GridCN, ns/GridStepBIn. Proofs by hand.
-/
import ns.GridCN
import ns.GridStepBIn

namespace GridCNIn
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr GridExt GridHP GalerkinQ FlatV GalerkinCN CNZero DualSum
  DualM GridCN AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The coefficients of the (clamped) grid point v. -/
abbrev cOf (h : Q) (K : Nat) (v : List Nat) : Nat → Q := fun j => gs h K (clv (K + K) v) j

/-- **Lattice existence step for the midpoint equation, acute condition on the grid only.** -/
theorem cn_grid_in (dec : DecidableEq Kuhn10.Cfg) (cc K n : Nat) (hc : cc + 1 = K + K) (h L Lp lam e : Q)
    (hh : ratPos.nn h) (hLp : ratPos.nn Lp) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (he : ratPos.nn e) (hne : e ≠ zeroQ)
    (R : Nat) (ν τ : Q) (hν : ratPos.nn ν) (hτ : ratPos.nn τ) (a : K3 → V) (E : Nat → K3 → V)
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
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) n) (sumQ (fun _ => M L (M h (castN ratR K))) n)))) (N e))) :
    ∃ v : List Nat, v.length = n ∧ (∀ q, q < n → atN v q ≤ K + K) ∧ ∀ q, q < n →
      ratPos.nn (A (M L (invQ lam)) (N (Pg R ν τ a E n h K v q))) ∧
      ratPos.nn (A (M L (invQ lam)) (Pg R ν τ a E n h K v q)) := by
  refine GridStepBIn.grid_step_abi dec cc K n hc h L Lp lam e (lsumK (fun k => vdot (a k) (a k)) (box R))
    hh hLp hLn hlam hl0 he hne (Pg R ν τ a E n h K) ?_ hL hρL ?_ hgap
  · intro v w _ _ hn q hq
    have b := GridPq.qc_hP n (bM R τ (box R) E q) (lM ν τ (box R) E q) (N (dual (box R) a E q)) (B q) (Bl q) h K hh
      (fun i j hi hj => hb q i j hq hi hj) (fun i hi => hl q i hq hi) v w hn q hq
    exact bd_mono _ _ _ b (hLq q hq)
  · intro v _ hvb
    have eg : ∀ i, i < n → gs h K v i = cOf h K v i := fun i hi => by
      show M h (A (castN ratR (atN v i)) (N (castN ratR K))) = gs h K (clv (K + K) v) i
      rw [gs_cl, cl_of_le _ _ (hvb i hi)]
    have eP : ∀ i, i < n → M (Pg R ν τ a E n h K v i) (gs h K v i)
        = M (dual (box R) (mfield R ν τ a (sfield E (cOf h K v) n)) E i) (cOf h K v i) := fun i hi => by
      have e1 : Pg R ν τ a E n h K v i = dual (box R) (mfield R ν τ a (sfield E (cOf h K v) n)) E i := by
        show A (Fq R ν τ a E n i (cOf h K v)) (over h K (K + K) v i) = _
        rw [over_zero h K v i (hvb i hi), dual_mfield R ν τ a (box R) E (cOf h K v) n i]
        show A (A (quadF n (bM R τ (box R) E i) (lM ν τ (box R) E i) (cOf h K v)) (N (dual (box R) a E i)))
          ratR.zero = _
        lib_ring
      rw [e1, eg i hi]
    have eT : ∀ i, i < n → M (gs h K v i) (gs h K v i) = M (cOf h K v i) (cOf h K v i) := fun i hi => by
      rw [eg i hi]
    rw [AcuteP.sum_congr' _ _ n eP, AcuteP.sum_congr' _ _ n eT]
    exact GridCoer.coer_le R n ν τ hν hτ a E (cOf h K v) (hR (cOf h K v)) (hdiv (cOf h K v)) (hG (cOf h K v))

/-- **The midpoint equation has an approximate solution in the box**: the coefficients c of the grid point satisfy
|P'_q(c)| <= L / lam for every q. -/
theorem cn_grid_fq_in (dec : DecidableEq Kuhn10.Cfg) (cc K n : Nat) (hc : cc + 1 = K + K) (h L Lp lam e : Q)
    (hh : ratPos.nn h) (hLp : ratPos.nn Lp) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (he : ratPos.nn e) (hne : e ≠ zeroQ)
    (R : Nat) (ν τ : Q) (hν : ratPos.nn ν) (hτ : ratPos.nn τ) (a : K3 → V) (E : Nat → K3 → V)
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
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) n) (sumQ (fun _ => M L (M h (castN ratR K))) n)))) (N e))) :
    ∃ v : List Nat, v.length = n ∧ (∀ q, q < n → atN v q ≤ K + K) ∧ ∀ q, q < n →
      Bd (Fq R ν τ a E n q (fun i => gs h K (clv (K + K) v) i)) (M L (invQ lam)) := by
  obtain ⟨v, hvl, hvb, hv⟩ := cn_grid_in dec cc K n hc h L Lp lam e hh hLp hLn hlam hl0 he hne R ν τ hν hτ a E hR hdiv hG
    B Bl hb hl hLq hL hρL hgap
  refine ⟨v, hvl, hvb, fun q hq => ?_⟩
  have e0 : Pg R ν τ a E n h K v q = Fq R ν τ a E n q (fun i => gs h K (clv (K + K) v) i) := by
    show A (Fq R ν τ a E n q (fun i => gs h K (clv (K + K) v) i)) (over h K (K + K) v q) = _
    rw [over_zero h K v q (hvb q hq)]
    lib_ring
  have b := hv q hq
  rw [e0] at b
  exact b

end GridCNIn

#print axioms GridCNIn.cOf
#print axioms GridCNIn.cn_grid_in
#print axioms GridCNIn.cn_grid_fq_in
