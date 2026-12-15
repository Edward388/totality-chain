/-
  ym/GSNull — T45C-CL1-G-e step 5: a residual of norm zero is orthogonal to everything.  If h(v v) = 0 for the
  Haar integral h (positive: h(x x) ≥ 0), then h(v q)² = 0 for every polynomial q.  Proof: for every rational t,
  0 ≤ h((v + t q)²) = 2 t h(v q) + t² h(q q) ≤ 2 t h(v q) + t² (h(q q) + 1), and the discriminant of the right side
  (lib/OField.discriminant, leading coefficient h(q q) + 1 ≠ 0) gives −h(v q)² ≥ 0.  So the candidates skipped by
  the Gram–Schmidt run (ym/GSRun, keep flag false when h(v v) = 0) are null: they add nothing to any coefficient.
    pd_sq      h((v + t q)²) = h(v v) + (t + t) h(v q) + t (t h(q q))
    a1_ne      h(q q) + 1 ≠ 0
    null_orth  h(v v) = 0 ⇒ h(v q) h(v q) = 0
    sq_zero    b b = 0 ⇒ b = 0 (ℚ is decidable: HaarGenS.q_dec)
    complete   h(v v) = 0 ⇒ h(p q) = Σ_{i<L} (h(p u_i)/n_i) h(u_i q) for every q
  Lean 4 core only, no axioms.
-/
import ym.GSBessel

namespace GSNull

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem pd_sq (v q : MP) (hv : OnlyX G.N v) (hq : OnlyX G.N q) (t : Q) :
    h (mpMul (mpAdd v (mpScale t [] q)) (mpAdd v (mpScale t [] q))) =
      ratR.add (ratR.add (h (mpMul v v)) (ratR.mul (ratR.add t t) (h (mpMul v q)))) (ratR.mul t (ratR.mul t (h (mpMul q q)))) := by
  have pe : PEq (mpMul (mpAdd v (mpScale t [] q)) (mpAdd v (mpScale t [] q)))
      (mpAdd (mpAdd (mpMul v v) (mpScale (ratR.add t t) [] (mpMul v q))) (mpScale t [] (mpScale t [] (mpMul q q)))) :=
    fun ρ => by
      repeat (first | rw [evP_mul] | rw [evP_add] | rw [evP_scale])
      generalize evP ρ v = V; generalize evP ρ q = U; generalize evMono ρ [] = M
      q_ring
  have hx : OnlyX G.N (mpAdd v (mpScale t [] q)) := HaarGenS.onlyX_app G.N _ _ hv (HaarGenI.only_scale G t q hq)
  have o1 := HaarGenS.onlyX_mul G.N _ _ hx hx
  have o2 := HaarGenS.onlyX_app G.N
    (mpAdd (mpMul v v) (mpScale (ratR.add t t) [] (mpMul v q))) (mpScale t [] (mpScale t [] (mpMul q q)))
    (HaarGenS.onlyX_app G.N (mpMul v v) (mpScale (ratR.add t t) [] (mpMul v q)) (HaarGenS.onlyX_mul G.N v v hv hv)
      (HaarGenI.only_scale G (ratR.add t t) (mpMul v q) (HaarGenS.onlyX_mul G.N v q hv hq)))
    (HaarGenI.only_scale G t (mpScale t [] (mpMul q q))
      (HaarGenI.only_scale G t (mpMul q q) (HaarGenS.onlyX_mul G.N q q hq hq)))
  rw [hh.congr _ _ o1 o2 pe, hh.add, hh.add, hh.smul, hh.smul, hh.smul]
  q_ring

theorem a1_ne (a : Q) (ha : ratPos.nn a) : ratR.add a ratR.one ≠ ratR.zero := fun e => by
  have m1 : ratPos.nn (ratR.neg ratR.one) := nn_of_eq (by
    have e' : a = ratR.add (ratR.add a ratR.one) (ratR.neg ratR.one) := by lib_ring
    rw [e', e]; lib_ring) ha
  exact HaarGenS.one_ne (ratOF.antisymm _ (LibOF.nn_one ratR ratPos) m1)

include hh in
/-- **a null residual is orthogonal to every polynomial** -/
theorem null_orth (v q : MP) (hv : OnlyX G.N v) (hq : OnlyX G.N q) (h0 : h (mpMul v v) = ratR.zero) :
    ratR.mul (h (mpMul v q)) (h (mpMul v q)) = ratR.zero := by
  have hqq : ratPos.nn (h (mpMul q q)) := by
    have p := GSIter.norm_nn G h hh q hq
    exact nn_of_eq (by unfold sub; q_ring) p
  have hall : ∀ t, ratPos.nn (ratR.add (ratR.add (ratR.mul (ratR.add (h (mpMul q q)) ratR.one) (ratR.mul t t))
      (ratR.mul (castZ ratR 2) (ratR.mul (h (mpMul v q)) t))) ratR.zero) := fun t => by
    have p := GSIter.norm_nn G h hh _ (HaarGenS.onlyX_app G.N _ _ hv (HaarGenI.only_scale G t q hq))
    rw [pd_sq G h hh v q hv hq t, h0] at p
    have p' : ratPos.nn (ratR.add (ratR.add ratR.zero (ratR.mul (ratR.add t t) (h (mpMul v q))))
        (ratR.mul t (ratR.mul t (h (mpMul q q))))) := nn_of_eq (by unfold sub; q_ring) p
    exact nn_of_eq (by lib_ring) (ratPos.nn_add _ _ p' (ratPos.nn_sq t))
  have d := LibOF.discriminant ratR ratPos ratOF _ _ _ (ratPos.nn_add _ _ hqq (LibOF.nn_one ratR ratPos))
    (a1_ne _ hqq) hall
  have n : ratPos.nn (ratR.neg (ratR.mul (h (mpMul v q)) (h (mpMul v q)))) := nn_of_eq (by unfold sub; q_ring) d
  exact ratOF.antisymm _ (ratPos.nn_sq _) n

theorem sq_zero (b : Q) (e : ratR.mul b b = ratR.zero) : b = ratR.zero := by
  cases HaarGenS.q_dec b with
  | inl z => exact z
  | inr ne =>
    have i := ratOF.mul_inv b ne
    have r : b = ratR.mul (ratR.mul b b) (ratOF.inv b) := by
      have r1 : ratR.mul (ratR.mul b b) (ratOF.inv b) = ratR.mul b (ratR.mul b (ratOF.inv b)) := by lib_ring
      rw [r1, i]; lib_ring
    rw [r, e]; lib_ring

include hh in
/-- **completeness test**: if the Gram–Schmidt residual of p has norm zero, then p acts on every q as its
    expansion: h(p q) + Σ_{i<L} A_i h(u_i q) = 0, A_i = −h(p u_i)/n_i -/
theorem complete (p : MP) (hp : OnlyX G.N p) (us : Nat → MP) (hu : ∀ i, OnlyX G.N (us i)) (n : Nat → Q) (L : Nat)
    (h0 : h (mpMul (mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L)) (mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L)))
      = ratR.zero) (q : MP) (hq : OnlyX G.N q) :
    ratR.add (h (mpMul p q)) (ExpProdE.sumR ratR (fun i => ratR.mul (GSStep.gsA h p us n i) (h (mpMul (us i) q))) L)
      = ratR.zero := by
  have ow := GCharP.only_wsum G (GSStep.gsA h p us n) us hu L
  have hv : OnlyX G.N (mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L)) := HaarGenS.onlyX_app G.N _ _ hp ow
  have z := sq_zero _ (null_orth G h hh _ q hv hq h0)
  have hW := GSBessel.h_wsumQ G h hh (GSStep.gsA h p us n) us hu q hq L
  have pe : PEq (mpMul (mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L)) q)
      (mpAdd (mpMul p q) (mpMul (GCharP.wsum (GSStep.gsA h p us n) us L) q)) := fun ρ => by
    repeat (first | rw [evP_mul] | rw [evP_add])
    generalize evP ρ p = P; generalize evP ρ q = U; generalize evP ρ (GCharP.wsum (GSStep.gsA h p us n) us L) = W
    q_ring
  have o1 := HaarGenS.onlyX_mul G.N _ _ hv hq
  have o2 := HaarGenS.onlyX_app G.N _ _ (HaarGenS.onlyX_mul G.N _ _ hp hq) (HaarGenS.onlyX_mul G.N _ _ ow hq)
  rw [hh.congr _ _ o1 o2 pe, hh.add, hW] at z
  rw [← z]; q_ring

end

end GSNull

#print axioms GSNull.pd_sq
#print axioms GSNull.a1_ne
#print axioms GSNull.null_orth
#print axioms GSNull.sq_zero
#print axioms GSNull.complete
