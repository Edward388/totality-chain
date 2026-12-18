/-
  ym/IrrSet — T45C-CL1-G-e, IrrSearch assembled: for every gauge group and every finite list of candidate polynomials
  p_0 … p_{M−1} (for instance characters of representations, or traces of tensor powers) the integer combinations of
  norm one form a finite set up to null polynomials.  There are a scale D > 0 and a bound b such that every integer
  combination f = Σ z_j p_j with h(f f) = 1 has an integer label w(f) in the explicit list box b L, and two such
  combinations with the same label differ by a polynomial of norm zero.  No hypothesis beyond the Haar integral.
    candL, mem_candL   the candidates as a list
    zn_ne              D > 0 ⇒ D ≠ 0 in ℚ
    scale_inj          D x = D y ⇒ x = y
    irr_set            **finiteness of the norm-one vectors of a character lattice, up to null polynomials**
  Lean 4 core only, no axioms.
-/
import ym.LatDep

namespace IrrSet

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP IntBox LatList
  DualFam

/-- p_0 … p_{M−1} as a list -/
def candL (p : Nat → MP) : Nat → List MP
  | 0 => []
  | M + 1 => p M :: candL p M

theorem mem_candL (p : Nat → MP) : ∀ M j : Nat, j < M → p j ∈ candL p M
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | M + 1, j, h => by
    cases GSIter.lt_succ_cases j M h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr hl => exact List.Mem.tail _ (mem_candL p M j hl)

theorem only_candL (G : GG) (p : Nat → MP) (hp : ∀ j, OnlyX G.N (p j)) : ∀ (M : Nat) (q : MP), q ∈ candL p M →
    OnlyX G.N q
  | M + 1, q, hq => by
    change q ∈ p M :: candL p M at hq
    cases hq with
    | head => exact hp M
    | tail _ h' => exact only_candL G p hp M q h'

theorem zn_ne : ∀ D : Nat, 0 < D → zn (Int.ofNat D) ≠ ratR.zero
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | D + 1, _, e => by
    rw [zn_nat (D + 1)] at e
    have n : ratPos.nn (Indep.natR ratR D) := by
      have m : ratPos.nn (sub ratR (Indep.natR ratR D) ratR.zero) := Geom.natR_nn ratR ratO one_nn' D
      exact nn_of_eq (by unfold sub; lib_ring) m
    exact GSNull.a1_ne (Indep.natR ratR D) n e

theorem scale_inj (d x y : Q) (hd : d ≠ ratR.zero) (e : ratR.mul d x = ratR.mul d y) : x = y := by
  have i := ratOF.mul_inv d hd
  have r : ∀ t, t = ratR.mul (ratOF.inv d) (ratR.mul d t) := fun t => by
    have r1 : ratR.mul (ratOF.inv d) (ratR.mul d t) = ratR.mul (ratR.mul d (ratOF.inv d)) t := by
      generalize ratOF.inv d = j
      lib_ring
    rw [r1, i]
    lib_ring
  rw [r x, e, ← r y]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the norm-one integer combinations of finitely many candidates are finitely many up to null polynomials** -/
theorem irr_set (p : Nat → MP) (hp : ∀ j, OnlyX G.N (p j)) (M : Nat) :
    ∃ (L b : Nat) (Lab : (Nat → Int) → (Nat → Int) → Prop),
      (∀ z : Nat → Int,
        h (mpMul (GCharP.wsum (fun j => zQ (z j)) p M) (GCharP.wsum (fun j => zQ (z j)) p M)) = ratR.one →
        ∃ w, vec w L ∈ box b L ∧ Lab z w) ∧
      (∀ z z' w w' : Nat → Int, Lab z w → Lab z' w' → (∀ k, k < L → w k = w' k) →
        h (mpMul (GCharP.wsum (fun j => ratR.add (zQ (z j)) (ratR.neg (zQ (z' j)))) p M)
          (GCharP.wsum (fun j => ratR.add (zQ (z j)) (ratR.neg (zQ (z' j)))) p M)) = ratR.zero) := by
  have hl := only_candL G p hp M
  have hi := drun_inv G h hh (candL p M) d0 (d0_inv G h) hl
  have hdep := LatDep.dep_run G h hh (candL p M) d0 (d0_inv G h) hl
  generalize drun h d0 (candL p M) = s at hi hdep
  obtain ⟨D, b, hD, hb⟩ := lat_list G h hh p s.θ hp hi.1.2 M s.L
  refine ⟨s.L, b, fun z w => ∀ k, k < s.L →
    ratR.mul (zn (Int.ofNat D)) (h (mpMul (GCharP.wsum (fun j => zQ (z j)) p M) (s.θ k))) = zQ (w k), hb, ?_⟩
  intro z z' w w' e e' hw
  refine LatDep.vec_inj G h hh s hi.1 (fun j => zQ (z j)) (fun j => zQ (z' j)) p hp M
    (fun j hj => hdep (p j) (mem_candL p M j hj)) (fun k hk => ?_)
  refine scale_inj (zn (Int.ofNat D)) _ _ (zn_ne D hD) ?_
  rw [e k hk, e' k hk, hw k hk]

end

end IrrSet

#print axioms IrrSet.mem_candL
#print axioms IrrSet.only_candL
#print axioms IrrSet.zn_ne
#print axioms IrrSet.scale_inj
#print axioms IrrSet.irr_set
