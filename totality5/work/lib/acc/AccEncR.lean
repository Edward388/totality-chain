/-
  lib/acc/AccEncR.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the concatenated code on R outer
  points. Evaluating the Reed–Solomon outer code only at x < R (R ≤ K+1, e.g. R = 2^r) keeps the distance — two
  different coefficient lists of length kk agree at fewer than kk of these points (design_neR) — and makes the code
  length R·2^t (a power of two when R is). encR_agr2: 2·agr ≤ 2^t·(R + #{x < R : p(x) = p'(x)}); encR_ne: different
  coefficient lists agree in fewer than 2^t·(R + kk) places of encR K R (t+1).
    design_neR, encR, len_encR, encR_agr2, encR_ne
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAmpParam

namespace LibAccEncR
open LibMod LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwParity LibAccPrgLink LibAccNWGen LibAccNWSeed
open LibAccNWPolys LibAccNWDesSeed LibAccHadAgree LibAccConcatPos LibZp LibFFInst LibAccConcatAgr LibAccJohnson1 LibAccEncW
open LibAccNWDesignQ LibAccNWFq LibEulerCrit DetChain LibRing LibPoly LibAccNWDesign

/-- **Distance of the outer code on the first R points.** -/
theorem design_neR (m : Nat) (hp : Prime1 (k m)) (kk R : Nat) (hR : R ≤ k m + 1) (pi pj : List Nat) (hl : pi.length = kk)
    (hl' : pj.length = kk) (hc : ∀ c, c ∈ pi → c < k m + 1) (hc' : ∀ c, c ∈ pj → c < k m + 1) (hne : pj ≠ pi) :
    (agrQ (k m) pi pj (rng R)).length < kk := by
  rw [agrQ_eq]
  have hlen : ∀ q : List Nat, (liftP m q).length = q.length := by
    intro q; induction q with
    | nil => rfl
    | cons _ q ih => exact congrArg (· + 1) ih
  have hpq : ¬ AllZ (znR (k m)) (diffP (znR (k m)) (liftP m pj) (liftP m pi)) :=
    fun hz => hne (allz_eq m pj pi (hl'.trans hl.symm) hc' hc hz)
  have h := nw_design (znR (k m)) (zp_noZD (k m) hp) kk (liftP m pj) (liftP m pi) ((rng R).map (mk (k m)))
    (dist_map_mk m _ (dist_rng _) (fun x hx => Nat.lt_of_lt_of_le (mem_rng R x hx) hR)) ((hlen pj).trans hl') ((hlen pi).trans hl) hpq
  rw [← len_agr_map]
  exact h

def encR (K R t : Nat) (p : List Nat) : List Bool := bindB (fun x => mpN (fun w => bitC K t p x w) (cube t)) (rng R)

theorem len_encR (K R t : Nat) (p : List Nat) : (encR K R t p).length = R * 2 ^ t := by
  unfold encR
  rw [len_bindB _ (2 ^ t) (fun x => by rw [len_mpN, LibAccEwAvg.len_cube]), len_rng]

theorem encR_agr2 (K R t : Nat) (hT : K + 1 ≤ 2 ^ t) (p p' : List Nat) :
    2 * agr (encR K R t p) (encR K R t p') ≤ 2 ^ t * (R + (agrQ K p p' (rng R)).length) := by
  show 2 * agr (bindB (fun x => mpN (fun w => bitC K t p x w) (cube t)) (rng R))
    (bindB (fun x => mpN (fun w => bitC K t p' x w) (cube t)) (rng R)) ≤ _
  rw [agr_bindB, ← LibAccNWAdv.sum_mul_l]
  refine Nat.le_trans (sum_le _ _ _ (fun x _ => had_x K t hT p p' x)) ?_
  rw [sum_mul_one, sum_eqB, len_rng]
  exact Nat.le_refl _

/-- **Different coefficient lists agree in fewer than 2^t·(R + kk) places.** -/
theorem encR_ne (m : Nat) (hp : Prime1 (k m)) (kk R t : Nat) (hR : R ≤ k m + 1) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (pi pj : List Nat) (hl : pi.length = kk) (hl' : pj.length = kk)
    (hc : ∀ c, c ∈ pi → c < k m + 1) (hc' : ∀ c, c ∈ pj → c < k m + 1) (hne : pj ≠ pi) :
    agr (encR (k m) R (t + 1) pi) (encR (k m) R (t + 1) pj) + 1 ≤ 2 ^ t * (R + kk) := by
  have hA := design_neR m hp kk R hR pi pj hl hl' hc hc' hne
  have h2 := encR_agr2 (k m) R (t + 1) hT pi pj
  generalize agr (encR (k m) R (t + 1) pi) (encR (k m) R (t + 1) pj) = L at h2 ⊢
  generalize (agrQ (k m) pi pj (rng R)).length = A at h2 hA
  have hc1 : 1 ≤ 2 ^ t := LibAccEwParam.one_le_pow 2 (by decide) t
  have e2 : 2 ^ (t + 1) * (R + A) = 2 * (2 ^ t * (R + A)) := by
    show 2 ^ t * 2 * (R + A) = _
    generalize 2 ^ t = c; lib_nat
  rw [e2] at h2
  have h3 : L ≤ 2 ^ t * (R + A) := LibAccJohnson2.cancel_mul 2 _ _ (Nat.le_succ 1) h2
  have h4 : 2 ^ t * (R + A) + 1 ≤ 2 ^ t * (R + A) + 2 ^ t := Nat.add_le_add_left hc1 _
  have h5 : 2 ^ t * (R + A) + 2 ^ t = 2 ^ t * (R + (A + 1)) := by generalize 2 ^ t = c; lib_nat
  exact Nat.le_trans (Nat.add_le_add_right h3 1) (Nat.le_trans h4 (Nat.le_trans (Nat.le_of_eq h5)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hA _))))

end LibAccEncR

#print axioms LibAccEncR.design_neR
#print axioms LibAccEncR.len_encR
#print axioms LibAccEncR.encR_agr2
#print axioms LibAccEncR.encR_ne
