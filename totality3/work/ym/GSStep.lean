/-
  ym/GSStep — T45C-CL1-G-e step 1: one Gram–Schmidt step under the Haar integral h of a gauge group G
  (stmt/clay/GaugeGrp.HaarOK).  For polynomials p, u in the matrix coordinates with n = h(u u) ≠ 0,
      v = p − (h(p u)/n) u    satisfies    h(v u) = 0,
  exactly over Q (no square roots: the family is orthogonal, not normalised).  Repeating the step along a list
  (skipping the members with h(v v) = 0, which are dependent) gives the orthogonal families of ym/GCharP; checked
  numerically on SU(2), SU(3), SU(4) (YM_MAP, CL1-G-e).
    gs_v      v
    only_gs   v involves only the matrix coordinates
    gs_orth   h(v u) = 0
    gs_list   v = p − Σ_{i<L} (h(p u_i)/n_i) u_i is orthogonal to every u_k of an orthogonal family (ym/GCharP.coef_h)
  Lean 4 core only, no axioms.
-/
import ym.GCharP

namespace GSStep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP

/-- v = p − (h(pu)/h(uu)) u -/
def gs_v (h : MP → Q) (p u : MP) : MP :=
  mpAdd p (mpScale (ratR.neg (ratR.mul (h (mpMul p u)) (invQ (h (mpMul u u))))) [] u)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem only_gs (p u : MP) (hp : OnlyX G.N p) (hu : OnlyX G.N u) : OnlyX G.N (gs_v h p u) :=
  HaarGenS.onlyX_app G.N _ _ hp (HaarGenI.only_scale G _ u hu)

include hh in
/-- **one Gram–Schmidt step**: h(v u) = 0 -/
theorem gs_orth (p u : MP) (hp : OnlyX G.N p) (hu : OnlyX G.N u) (hn : h (mpMul u u) ≠ ratR.zero) :
    h (mpMul (gs_v h p u) u) = ratR.zero := by
  unfold gs_v
  generalize ec : ratR.neg (ratR.mul (h (mpMul p u)) (invQ (h (mpMul u u)))) = c
  have pe : PEq (mpMul (mpAdd p (mpScale c [] u)) u) (mpAdd (mpMul p u) (mpScale c [] (mpMul u u))) := fun ρ => by
    repeat (first | rw [evP_mul] | rw [evP_add] | rw [evP_scale])
    generalize evP ρ p = P; generalize evP ρ u = U; generalize evMono ρ [] = M
    q_ring
  have o1 := HaarGenS.onlyX_mul G.N _ _ (HaarGenS.onlyX_app G.N _ _ hp (HaarGenI.only_scale G c u hu)) hu
  have o2 := HaarGenS.onlyX_app G.N _ _ (HaarGenS.onlyX_mul G.N _ _ hp hu)
    (HaarGenI.only_scale G c _ (HaarGenS.onlyX_mul G.N _ _ hu hu))
  show h (mpMul (mpAdd p (mpScale c [] u)) u) = ratR.zero
  rw [hh.congr _ _ o1 o2 pe, hh.add, hh.smul, ← ec]
  have hi : ratR.mul (h (mpMul u u)) (invQ (h (mpMul u u))) = ratR.one := ratOF.mul_inv _ hn
  generalize h (mpMul p u) = a at hi ⊢
  generalize h (mpMul u u) = n at hi ⊢
  generalize invQ n = j at hi ⊢
  show ratR.add a (ratR.mul (ratR.neg (ratR.mul a j)) n) = ratR.zero
  have q : ratR.add a (ratR.mul (ratR.neg (ratR.mul a j)) n) = ratR.mul a (ratR.add ratR.one (ratR.neg (ratR.mul n j))) := by
    lib_ring
  rw [q, hi]; lib_ring

/-- the Gram–Schmidt coefficients against an orthogonal family u_i with norms n_i -/
def gsA (h : MP → Q) (p : MP) (us : Nat → MP) (n : Nat → Q) (i : Nat) : Q :=
  ratR.neg (ratR.mul (h (mpMul p (us i))) (invQ (n i)))

include hh in
/-- **Gram–Schmidt against a whole orthogonal family**: v = p − Σ_{i<L} (h(p u_i)/n_i) u_i is orthogonal to
    every u_k, k < L -/
theorem gs_list (p : MP) (hp : OnlyX G.N p) (us : Nat → MP) (hu : ∀ i, OnlyX G.N (us i)) (n : Nat → Q) (L : Nat)
    (horth : ∀ i j, i < L → j < L → h (mpMul (us i) (us j)) = cond (Nat.beq i j) (n i) ratR.zero)
    (hn : ∀ i, i < L → n i ≠ ratR.zero) (k : Nat) (hk : k < L) :
    h (mpMul (mpAdd p (GCharP.wsum (gsA h p us n) us L)) (us k)) = ratR.zero := by
  have ow := GCharP.only_wsum G (gsA h p us n) us hu L
  have pe : PEq (mpMul (mpAdd p (GCharP.wsum (gsA h p us n) us L)) (us k))
      (mpAdd (mpMul p (us k)) (mpMul (GCharP.wsum (gsA h p us n) us L) (us k))) := fun ρ => by
    repeat (first | rw [evP_mul] | rw [evP_add])
    generalize evP ρ p = P; generalize evP ρ (us k) = U; generalize evP ρ (GCharP.wsum (gsA h p us n) us L) = W
    q_ring
  have o1 := HaarGenS.onlyX_mul G.N _ _ (HaarGenS.onlyX_app G.N _ _ hp ow) (hu k)
  have o2 := HaarGenS.onlyX_app G.N _ _ (HaarGenS.onlyX_mul G.N _ _ hp (hu k)) (HaarGenS.onlyX_mul G.N _ _ ow (hu k))
  rw [hh.congr _ _ o1 o2 pe, hh.add, GCharP.coef_h G h hh (gsA h p us n) n us hu L horth k hk]
  have hi : ratR.mul (n k) (invQ (n k)) = ratR.one := ratOF.mul_inv _ (hn k hk)
  unfold gsA
  generalize h (mpMul p (us k)) = a
  generalize n k = m at hi ⊢
  generalize invQ m = j at hi ⊢
  show ratR.add a (ratR.mul (ratR.neg (ratR.mul a j)) m) = ratR.zero
  have q : ratR.add a (ratR.mul (ratR.neg (ratR.mul a j)) m) = ratR.mul a (ratR.add ratR.one (ratR.neg (ratR.mul m j))) := by
    lib_ring
  rw [q, hi]; lib_ring

end

end GSStep

#print axioms GSStep.only_gs
#print axioms GSStep.gs_orth
#print axioms GSStep.gs_list
