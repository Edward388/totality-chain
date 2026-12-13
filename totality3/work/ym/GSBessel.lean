/-
  ym/GSBessel — T45C-CL1-G-e step 4: Bessel's identity and inequality for the Gram–Schmidt residual.  For an
  orthogonal family u_i (h(u_i u_j) = δ_ij n_i, n_i ≠ 0, i, j < L) and v = p + Σ_{i<L} A_i u_i with
  A_i = −h(p u_i)/n_i (ym/GSStep.gs_list):
      h(v v) = h(p p) + Σ_{i<L} A_i h(p u_i)          (= h(p p) − Σ h(p u_i)²/n_i),
  so by positivity of h:  0 ≤ h(p p) + Σ_{i<L} A_i h(p u_i).  Equality h(v v) = 0 is the completeness test used
  to skip dependent candidates (ym/GSRun) and, for a class function p, the Parseval form of Peter–Weyl.
    wsum_congr   the weighted sum depends only on the members below n
    sum_zero     a sum of zeros
    h_wsumQ      h(W q) = Σ_{i<L} a_i h(u_i q) for any q (W = Σ a_i u_i)
    bessel_eq    the identity above
    bessel_le    the inequality above
    parseval     h(W W) = Σ_{i<L} a_i (a_i n_i) for W = Σ_{i<L} a_i u_i
  Lean 4 core only, no axioms.
-/
import ym.GSRun

namespace GSBessel

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP

theorem wsum_congr (a : Nat → Q) (χ χ' : Nat → MP) : ∀ n, (∀ i, i < n → χ i = χ' i) →
    GCharP.wsum a χ n = GCharP.wsum a χ' n
  | 0, _ => rfl
  | n + 1, hc => by
    show mpAdd (GCharP.wsum a χ n) (mpScale (a n) [] (χ n)) = mpAdd (GCharP.wsum a χ' n) (mpScale (a n) [] (χ' n))
    rw [wsum_congr a χ χ' n (fun i hi => hc i (Nat.lt_trans hi (Nat.lt_succ_self n))), hc n (Nat.lt_succ_self n)]

theorem sum_zero (f : Nat → Q) : ∀ n, (∀ i, i < n → f i = ratR.zero) → ExpProdE.sumR ratR f n = ratR.zero
  | 0, _ => rfl
  | n + 1, hf => by
    show ratR.add (ExpProdE.sumR ratR f n) (f n) = ratR.zero
    rw [sum_zero f n (fun i hi => hf i (Nat.lt_trans hi (Nat.lt_succ_self n))), hf n (Nat.lt_succ_self n)]
    lib_ring

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- h(W q) = Σ_{i<L} a_i h(u_i q) for any q -/
theorem h_wsumQ (a : Nat → Q) (us : Nat → MP) (hu : ∀ i, OnlyX G.N (us i)) (q : MP) (hq : OnlyX G.N q) (L : Nat) :
    h (mpMul (GCharP.wsum a us L) q) = ExpProdE.sumR ratR (fun i => ratR.mul (a i) (h (mpMul (us i) q))) L := by
  have e := wsum_congr a us (GSIter.upd us L q) L (fun i hi => (GSIter.upd_lt us L q i hi).symm)
  have k := GCharP.h_wsum G h hh a (GSIter.upd us L q) (GSRun.only_upd G us hu L q hq) L L
  rw [GSIter.upd_eq us L q, ← e] at k
  rw [k]
  exact GChar.sumR_congr_lt ratR _ _ L (fun i hi => by rw [GSIter.upd_lt us L q i hi])

include hh in
/-- **Bessel's identity** -/
theorem bessel_eq (p : MP) (hp : OnlyX G.N p) (us : Nat → MP) (hu : ∀ i, OnlyX G.N (us i)) (n : Nat → Q) (L : Nat)
    (horth : ∀ i j, i < L → j < L → h (mpMul (us i) (us j)) = cond (Nat.beq i j) (n i) ratR.zero)
    (hn : ∀ i, i < L → n i ≠ ratR.zero) :
    h (mpMul (mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L)) (mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L))) =
      ratR.add (h (mpMul p p)) (ExpProdE.sumR ratR (fun i => ratR.mul (GSStep.gsA h p us n i) (h (mpMul p (us i)))) L) := by
  have ow := GCharP.only_wsum G (GSStep.gsA h p us n) us hu L
  have hv : OnlyX G.N (mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L)) := HaarGenS.onlyX_app G.N _ _ hp ow
  have hWv := h_wsumQ G h hh (GSStep.gsA h p us n) us hu _ hv L
  have hWp := h_wsumQ G h hh (GSStep.gsA h p us n) us hu p hp L
  have z : ExpProdE.sumR ratR (fun i => ratR.mul (GSStep.gsA h p us n i)
      (h (mpMul (us i) (mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L))))) L = ratR.zero :=
    sum_zero _ L (fun i hi => by
      rw [GSIter.h_comm G h hh _ _ (hu i) hv, GSStep.gs_list G h hh p hp us hu n L horth hn i hi]
      lib_ring)
  have c : ExpProdE.sumR ratR (fun i => ratR.mul (GSStep.gsA h p us n i) (h (mpMul (us i) p))) L =
      ExpProdE.sumR ratR (fun i => ratR.mul (GSStep.gsA h p us n i) (h (mpMul p (us i)))) L :=
    GChar.sumR_congr_lt ratR _ _ L (fun i _ => by rw [GSIter.h_comm G h hh _ _ (hu i) hp])
  rw [z] at hWv
  rw [c] at hWp
  generalize eW : GCharP.wsum (GSStep.gsA h p us n) us L = W at ow hv hWv hWp ⊢
  have pe : PEq (mpMul (mpAdd p W) (mpAdd p W)) (mpAdd (mpAdd (mpMul p p) (mpMul W p)) (mpMul W (mpAdd p W))) :=
    fun ρ => by
      repeat (first | rw [evP_mul] | rw [evP_add])
      generalize evP ρ p = P; generalize evP ρ W = V
      q_ring
  have o1 := HaarGenS.onlyX_mul G.N _ _ hv hv
  have o2 := HaarGenS.onlyX_app G.N _ _ (HaarGenS.onlyX_app G.N _ _ (HaarGenS.onlyX_mul G.N _ _ hp hp)
    (HaarGenS.onlyX_mul G.N _ _ ow hp)) (HaarGenS.onlyX_mul G.N _ _ ow hv)
  rw [hh.congr _ _ o1 o2 pe, hh.add, hh.add, hWp, hWv]
  generalize h (mpMul p p) = a
  generalize ExpProdE.sumR ratR (fun i => ratR.mul (GSStep.gsA h p us n i) (h (mpMul p (us i)))) L = s
  q_ring

include hh in
/-- **Bessel's inequality**: Σ_{i<L} h(p u_i)²/n_i ≤ h(p p), in the form 0 ≤ h(p p) + Σ A_i h(p u_i) -/
theorem bessel_le (p : MP) (hp : OnlyX G.N p) (us : Nat → MP) (hu : ∀ i, OnlyX G.N (us i)) (n : Nat → Q) (L : Nat)
    (horth : ∀ i j, i < L → j < L → h (mpMul (us i) (us j)) = cond (Nat.beq i j) (n i) ratR.zero)
    (hn : ∀ i, i < L → n i ≠ ratR.zero) :
    qle zeroQ
      (ratR.add (h (mpMul p p)) (ExpProdE.sumR ratR (fun i => ratR.mul (GSStep.gsA h p us n i) (h (mpMul p (us i)))) L)) := by
  have hv : OnlyX G.N (mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L)) :=
    HaarGenS.onlyX_app G.N _ _ hp (GCharP.only_wsum G (GSStep.gsA h p us n) us hu L)
  have b := GSIter.norm_nn G h hh _ hv
  rw [bessel_eq G h hh p hp us hu n L horth hn] at b
  exact b

include hh in
/-- **Parseval for a finite expansion**: h(W W) = Σ_{i<L} a_i (a_i n_i) for W = Σ_{i<L} a_i u_i -/
theorem parseval (a : Nat → Q) (us : Nat → MP) (hu : ∀ i, OnlyX G.N (us i)) (n : Nat → Q) (L : Nat)
    (horth : ∀ i j, i < L → j < L → h (mpMul (us i) (us j)) = cond (Nat.beq i j) (n i) ratR.zero) :
    h (mpMul (GCharP.wsum a us L) (GCharP.wsum a us L)) =
      ExpProdE.sumR ratR (fun i => ratR.mul (a i) (ratR.mul (a i) (n i))) L := by
  have ow := GCharP.only_wsum G a us hu L
  rw [h_wsumQ G h hh a us hu _ ow L]
  exact GChar.sumR_congr_lt ratR _ _ L (fun i hi => by
    rw [GSIter.h_comm G h hh _ _ (hu i) ow, GCharP.coef_h G h hh a n us hu L horth i hi])

end

end GSBessel

#print axioms GSBessel.wsum_congr
#print axioms GSBessel.sum_zero
#print axioms GSBessel.h_wsumQ
#print axioms GSBessel.bessel_eq
#print axioms GSBessel.bessel_le
#print axioms GSBessel.parseval
