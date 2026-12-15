/-
  ym/ClassPars — T45C-CL1-G-e step (e6): the Parseval identity on the represented polynomials.  If p is represented by
  the orthogonal family u_0 … u_{L−1} of a Gram–Schmidt state (ym/GSRep.Rep; for class polynomials this is
  ym/CandPoly.class_rep_cand), the coefficients are the Fourier coefficients h(p u_i)/n_i and
      h(p q) = Σ_{i<L} (h(p u_i)/n_i) h(q u_i)        for every polynomial q in the first matrix.
  So a represented polynomial orthogonal to the whole family is orthogonal to every polynomial, and two represented
  polynomials with the same Fourier coefficients have the same integrals against every polynomial.
    sum_pick     Σ b_i [i = k] n_i = b_k n_k
    rep_coef     the coefficients of a representation satisfy h(p u_k) = b_k n_k
    coef_div     x = b n, n ≠ 0 ⇒ b = x/n
    pars         the Parseval identity
    pars_null    zero Fourier coefficients ⇒ h(p q) = 0 for every q
    pars_eq      equal Fourier coefficients ⇒ equal integrals
  Lean 4 core only, no axioms.
-/
import ym.GSRep

namespace ClassPars

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP GSRun GSRep

theorem sum_pick (b n : Nat → Q) (k L : Nat) (hk : k < L) :
    ExpProdE.sumR ratR (fun i => ratR.mul (b i) (cond (Nat.beq i k) (n i) ratR.zero)) L = ratR.mul (b k) (n k) := by
  have e : ∀ i, i < L → ratR.mul (b i) (cond (Nat.beq i k) (n i) ratR.zero) =
      ratR.mul (ratR.mul (b i) (n i)) (cond (Nat.beq i k) ratR.one ratR.zero) := fun i _ => by
    cases Nat.beq i k with
    | true => show ratR.mul (b i) (n i) = ratR.mul (ratR.mul (b i) (n i)) ratR.one; lib_ring
    | false => show ratR.mul (b i) ratR.zero = ratR.mul (ratR.mul (b i) (n i)) ratR.zero; lib_ring
  exact (GChar.sumR_congr_lt ratR _ _ L e).trans (GChar.sum_delta ratR (fun i => ratR.mul (b i) (n i)) k L hk)

theorem coef_div (x b n : Q) (hn : n ≠ ratR.zero) (e : x = ratR.mul b n) : b = ratR.mul x (invQ n) := by
  have hi : ratR.mul n (invQ n) = ratR.one := ratOF.mul_inv _ hn
  rw [e]
  generalize invQ n = j at hi ⊢
  have q : ratR.mul (ratR.mul b n) j = ratR.mul b (ratR.mul n j) := by lib_ring
  rw [q, hi]
  lib_ring

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem inv_and (s : St) (hs : Inv G h s) : (∀ i, OnlyX G.N (s.us i)) ∧
    (∀ i j, i < s.L → j < s.L → h (mpMul (s.us i) (s.us j)) = cond (Nat.beq i j) (s.n i) ratR.zero) ∧
    (∀ i, i < s.L → s.n i ≠ ratR.zero) := hs

/-- the coefficients of a representation are determined by the integrals against the family -/
theorem rep_coef (s : St) (hs : Inv G h s) (p : MP) (b : Nat → Q)
    (hb : ∀ q, OnlyX G.N q → h (mpMul p q) = ExpProdE.sumR ratR (fun i => ratR.mul (b i) (h (mpMul (s.us i) q))) s.L)
    (k : Nat) (hk : k < s.L) : h (mpMul p (s.us k)) = ratR.mul (b k) (s.n k) := by
  have hs3 := inv_and G h s hs
  rw [hb (s.us k) (hs3.1 k)]
  refine Eq.trans ?_ (sum_pick b s.n k s.L hk)
  exact GChar.sumR_congr_lt ratR _ _ s.L (fun i hi => by rw [hs3.2.1 i k hi hk])

include hh in
/-- **the Parseval identity on the represented polynomials** -/
theorem pars (s : St) (hs : Inv G h s) (p : MP) (hr : Rep G h s p) (q : MP) (hq : OnlyX G.N q) :
    h (mpMul p q) = ExpProdE.sumR ratR
      (fun i => ratR.mul (ratR.mul (h (mpMul p (s.us i))) (invQ (s.n i))) (h (mpMul q (s.us i)))) s.L := by
  obtain ⟨b, hb⟩ := hr
  have hs3 := inv_and G h s hs
  rw [hb q hq]
  exact GChar.sumR_congr_lt ratR _ _ s.L (fun i hi => by
    rw [← coef_div _ (b i) (s.n i) (hs3.2.2 i hi) (rep_coef G h s hs p b hb i hi),
      GSIter.h_comm G h hh (s.us i) q (hs3.1 i) hq])

include hh in
/-- a represented polynomial orthogonal to the family is orthogonal to every polynomial -/
theorem pars_null (s : St) (hs : Inv G h s) (p : MP) (hr : Rep G h s p)
    (h0 : ∀ i, i < s.L → h (mpMul p (s.us i)) = ratR.zero) (q : MP) (hq : OnlyX G.N q) : h (mpMul p q) = ratR.zero := by
  rw [pars G h hh s hs p hr q hq]
  exact GSBessel.sum_zero _ s.L (fun i hi => by
    show ratR.mul (ratR.mul (h (mpMul p (s.us i))) (invQ (s.n i))) (h (mpMul q (s.us i))) = ratR.zero
    rw [h0 i hi]
    lib_ring)

include hh in
/-- represented polynomials with the same integrals against the family have the same integrals against every
    polynomial -/
theorem pars_eq (s : St) (hs : Inv G h s) (p p' : MP) (hr : Rep G h s p) (hr' : Rep G h s p')
    (he : ∀ i, i < s.L → h (mpMul p (s.us i)) = h (mpMul p' (s.us i))) (q : MP) (hq : OnlyX G.N q) :
    h (mpMul p q) = h (mpMul p' q) := by
  rw [pars G h hh s hs p hr q hq, pars G h hh s hs p' hr' q hq]
  exact GChar.sumR_congr_lt ratR _ _ s.L (fun i hi => by rw [he i hi])

end

end ClassPars

#print axioms ClassPars.sum_pick
#print axioms ClassPars.coef_div
#print axioms ClassPars.rep_coef
#print axioms ClassPars.pars
#print axioms ClassPars.pars_null
#print axioms ClassPars.pars_eq
