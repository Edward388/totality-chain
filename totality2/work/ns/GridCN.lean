/-
  ns/GridCN.lean — T37 goal NS-CN1c-9e4f (the lattice existence step for the Crank–Nicolson midpoint equation): the
  dual coordinates of the midpoint field, P'_q(c) = <mfield(Σ c_i E_i), E_q> = quadF + const (ns/DualM), extended
  off the box by clamping plus overshoot (ns/GridHP.Pext), satisfy both hypotheses of the lattice step
  ns/GridStepA.grid_step_a: the neighbour bound (ns/GridPq.qc_hP) and the acute bound (ns/GridAcP.ext_hacP with the
  box coercivity ns/GridCoer.coer and the box bound ns/QuadBd.quad_bd). Hence, under the numeric conditions of
  grid_step_a, some grid vertex v has |P_q(v)| <= L / lam for every q.
    Fq, Pg       the coordinate function and its extension
    bd_mono      a larger bound
    cn_grid      the statement (with the grid point in the box)
    over_zero    no overshoot inside the box
    cn_grid_fq   an approximate solution c of the midpoint equation in the box: |P'_q(c)| <= L / lam
  Lean 4 core plus ns/GridStepB, ns/GridPq, ns/GridAcP, ns/GridCoer, ns/QuadBd. Proofs by hand.
-/
import ns.GridStepB
import ns.GridPq
import ns.GridAcP
import ns.GridCoer
import ns.QuadBd

namespace GridCN
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr GridExt GridHP GalerkinQ FlatV GalerkinCN CNZero DualSum
  DualM AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The q-th dual coordinate of the midpoint field, as a quadratic function of the coefficients. -/
def Fq (R : Nat) (ν τ : Q) (a : K3 → V) (E : Nat → K3 → V) (n q : Nat) (c : Nat → Q) : Q :=
  A (quadF n (bM R τ (box R) E q) (lM ν τ (box R) E q) c) (N (dual (box R) a E q))

/-- Its extension to all grid lists. -/
def Pg (R : Nat) (ν τ : Q) (a : K3 → V) (E : Nat → K3 → V) (n : Nat) (h : Q) (K : Nat) (v : List Nat) (q : Nat) : Q :=
  Pext (Fq R ν τ a E n q) h K v q

/-- The box bound of the q-th coordinate. -/
def Bq (n : Nat) (B : Nat → Nat → Nat → Q) (Bl : Nat → Nat → Q) (Bk : Nat → Q) (ρ : Q) (q : Nat) : Q :=
  A (A (sumQ (fun i => sumQ (fun j => M (B q i j) (M ρ ρ)) n) n) (sumQ (fun i => M (Bl q i) ρ) n)) (Bk q)

theorem bd_mono (x L L' : Q) (h : Bd x L) (hL : ratPos.nn (A L' (N L))) : Bd x L' := by
  have e1 : A L' (N x) = A (A L' (N L)) (A L (N x)) := by lib_ring
  have e2 : A L' x = A (A L' (N L)) (A L x) := by lib_ring
  constructor
  · rw [e1]
    exact ratPos.nn_add _ _ hL h.1
  · rw [e2]
    exact ratPos.nn_add _ _ hL h.2

/-- **Lattice existence step for the midpoint equation.** -/
theorem cn_grid (dec : DecidableEq Kuhn10.Cfg) (cc K n : Nat) (hc : cc + 1 = K + K) (h L Lp lam e : Q)
    (hh : ratPos.nn h) (hLp : ratPos.nn Lp) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (he : ratPos.nn e) (hne : e ≠ zeroQ)
    (R : Nat) (ν τ : Q) (hν : ratPos.nn ν) (hτ : ratPos.nn τ) (a : K3 → V) (E : Nat → K3 → V)
    (hR : ∀ c k, vconj (sfield E c n k) = sfield E c n (kneg k))
    (hdiv : ∀ c k, kdot k (sfield E c n k) = cz)
    (hG : ∀ c, ratPos.nn (A (lsumK (fun k => vdot (sfield E c n k) (sfield E c n k)) (box R))
      (N (sumQ (fun i => M (c i) (c i)) n))))
    (B : Nat → Nat → Nat → Q) (Bl : Nat → Nat → Q) (Bk : Nat → Q)
    (hb : ∀ q i j, q < n → i < n → j < n → Bd (bM R τ (box R) E q i j) (B q i j))
    (hl : ∀ q i, q < n → i < n → Bd (lM ν τ (box R) E q i) (Bl q i))
    (hk : ∀ q, q < n → Bd (dual (box R) a E q) (Bk q))
    (hLq : ∀ q, q < n → ratPos.nn (A Lp (N (A (GridPq.Lq n (B q) (Bl q) h (M h (castN ratR K))) (A h h)))))
    (hL : ratPos.nn (A (A L (N (A h (M lam Lp)))) (N h)))
    (hρL : ratPos.nn (A (M h (castN ratR K)) (N L)))
    (hgap : ratPos.nn (A (A (A
      (M lam (M (A (M h (castN ratR K)) (N L)) (A (M h (castN ratR K)) (N L))))
        (N (M lam (A (lsumK (fun k => vdot (a k) (a k)) (box R))
          (sumQ (fun i => M (Bq n B Bl Bk (M h (castN ratR K)) i) (Bq n B Bl Bk (M h (castN ratR K)) i)) n)))))
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) n) (sumQ (fun _ => M L (M h (castN ratR K))) n)))) (N e))) :
    ∃ v : List Nat, v.length = n ∧ (∀ q, q < n → atN v q ≤ K + K) ∧ ∀ q, q < n →
      ratPos.nn (A (M L (invQ lam)) (N (Pg R ν τ a E n h K v q))) ∧
      ratPos.nn (A (M L (invQ lam)) (Pg R ν τ a E n h K v q)) := by
  refine GridStepB.grid_step_ab dec cc K n hc h L Lp lam e
    (A (lsumK (fun k => vdot (a k) (a k)) (box R))
      (sumQ (fun i => M (Bq n B Bl Bk (M h (castN ratR K)) i) (Bq n B Bl Bk (M h (castN ratR K)) i)) n))
    hh hLp hLn hlam hl0 he hne (Pg R ν τ a E n h K) ?_ hL hρL ?_ hgap
  · intro v w _ _ hn q hq
    have b := GridPq.qc_hP n (bM R τ (box R) E q) (lM ν τ (box R) E q) (N (dual (box R) a E q)) (B q) (Bl q) h K hh
      (fun i j hi hj => hb q i j hq hi hj) (fun i hi => hl q i hq hi) v w hn q hq
    exact bd_mono _ _ _ b (hLq q hq)
  · intro v
    refine GridAcP.ext_hacP n (fun i => Fq R ν τ a E n i) h K hh (lsumK (fun k => vdot (a k) (a k)) (box R))
      (fun i => Bq n B Bl Bk (M h (castN ratR K)) i) ?_ ?_ v
    · intro c _
      have es : sumQ (fun i => M (Fq R ν τ a E n i c) (c i)) n
          = sumQ (fun i => M (dual (box R) (mfield R ν τ a (sfield E c n)) E i) (c i)) n :=
        sum_congr _ _ (fun i => (congrArg (fun x => M x (c i)) (dual_mfield R ν τ a (box R) E c n i)).symm) n
      rw [es]
      exact GridCoer.coer_le R n ν τ hν hτ a E c (hR c) (hdiv c) (hG c)
    · intro c hc i hi
      exact bd_add _ _ _ _ (QuadBd.quad_bd n (bM R τ (box R) E i) (lM ν τ (box R) E i) c (B i) (Bl i)
        (M h (castN ratR K)) (fun j k hj hk' => hb i j k hi hj hk') (fun j hj => hl i j hi hj) hc)
        (bd_neg _ _ (hk i hi))

/-- Inside the grid box the overshoot vanishes. -/
theorem over_zero (h : Q) (K : Nat) (v : List Nat) (i : Nat) (hv : atN v i ≤ K + K) :
    over h K (K + K) v i = ratR.zero := by
  show A (M h (A (castN ratR (atN v i)) (N (castN ratR K))))
      (N (M h (A (castN ratR (atN (clv (K + K) v) i)) (N (castN ratR K))))) = ratR.zero
  rw [at_clv, cl_of_le _ _ hv]
  lib_ring

/-- **The midpoint equation has an approximate solution in the box**: the coefficients c of the grid point satisfy
|P'_q(c)| <= L / lam for every q. -/
theorem cn_grid_fq (dec : DecidableEq Kuhn10.Cfg) (cc K n : Nat) (hc : cc + 1 = K + K) (h L Lp lam e : Q)
    (hh : ratPos.nn h) (hLp : ratPos.nn Lp) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (he : ratPos.nn e) (hne : e ≠ zeroQ)
    (R : Nat) (ν τ : Q) (hν : ratPos.nn ν) (hτ : ratPos.nn τ) (a : K3 → V) (E : Nat → K3 → V)
    (hR : ∀ c k, vconj (sfield E c n k) = sfield E c n (kneg k))
    (hdiv : ∀ c k, kdot k (sfield E c n k) = cz)
    (hG : ∀ c, ratPos.nn (A (lsumK (fun k => vdot (sfield E c n k) (sfield E c n k)) (box R))
      (N (sumQ (fun i => M (c i) (c i)) n))))
    (B : Nat → Nat → Nat → Q) (Bl : Nat → Nat → Q) (Bk : Nat → Q)
    (hb : ∀ q i j, q < n → i < n → j < n → Bd (bM R τ (box R) E q i j) (B q i j))
    (hl : ∀ q i, q < n → i < n → Bd (lM ν τ (box R) E q i) (Bl q i))
    (hk : ∀ q, q < n → Bd (dual (box R) a E q) (Bk q))
    (hLq : ∀ q, q < n → ratPos.nn (A Lp (N (A (GridPq.Lq n (B q) (Bl q) h (M h (castN ratR K))) (A h h)))))
    (hL : ratPos.nn (A (A L (N (A h (M lam Lp)))) (N h)))
    (hρL : ratPos.nn (A (M h (castN ratR K)) (N L)))
    (hgap : ratPos.nn (A (A (A
      (M lam (M (A (M h (castN ratR K)) (N L)) (A (M h (castN ratR K)) (N L))))
        (N (M lam (A (lsumK (fun k => vdot (a k) (a k)) (box R))
          (sumQ (fun i => M (Bq n B Bl Bk (M h (castN ratR K)) i) (Bq n B Bl Bk (M h (castN ratR K)) i)) n)))))
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) n) (sumQ (fun _ => M L (M h (castN ratR K))) n)))) (N e))) :
    ∃ v : List Nat, v.length = n ∧ (∀ q, q < n → atN v q ≤ K + K) ∧ ∀ q, q < n →
      Bd (Fq R ν τ a E n q (fun i => gs h K (clv (K + K) v) i)) (M L (invQ lam)) := by
  obtain ⟨v, hvl, hvb, hv⟩ := cn_grid dec cc K n hc h L Lp lam e hh hLp hLn hlam hl0 he hne R ν τ hν hτ a E hR hdiv hG
    B Bl Bk hb hl hk hLq hL hρL hgap
  refine ⟨v, hvl, hvb, fun q hq => ?_⟩
  have e0 : Pg R ν τ a E n h K v q = Fq R ν τ a E n q (fun i => gs h K (clv (K + K) v) i) := by
    show A (Fq R ν τ a E n q (fun i => gs h K (clv (K + K) v) i)) (over h K (K + K) v q) = _
    rw [over_zero h K v q (hvb q hq)]
    lib_ring
  have b := hv q hq
  rw [e0] at b
  exact b

end GridCN

#print axioms GridCN.Fq
#print axioms GridCN.Pg
#print axioms GridCN.Bq
#print axioms GridCN.bd_mono
#print axioms GridCN.cn_grid
#print axioms GridCN.over_zero
#print axioms GridCN.cn_grid_fq
