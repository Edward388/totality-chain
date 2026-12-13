/-
  ym/GSIter — T45C-CL1-G-e step 2: extending an orthogonal family by one Gram–Schmidt step.  If u_0, …, u_{L−1}
  are orthogonal under the Haar integral h (h(u_i u_j) = δ_ij n_i, n_i ≠ 0) and v = p − Σ_{i<L} (h(p u_i)/n_i) u_i
  (ym/GSStep.gs_list), then the family extended by u_L := v is orthogonal below L + 1, with n_L := h(v v).
  Iterating (and dropping the members with h(v v) = 0) builds the orthogonal character families of CL1-G-e.
    upd       f with the value at L replaced
    h_comm    h(p q) = h(q p)
    gs_ext    the extension step
    norm_nn   h(v v) ≥ 0 (positivity of h)
  Lean 4 core only, no axioms.
-/
import ym.GSStep

namespace GSIter

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP

def upd {α : Type} (f : Nat → α) (L : Nat) (x : α) (i : Nat) : α := cond (Nat.beq i L) x (f i)

theorem upd_lt {α : Type} (f : Nat → α) (L : Nat) (x : α) (i : Nat) (hi : i < L) : upd f L x i = f i := by
  unfold upd; rw [GChar.beq_lt i L hi]; rfl

theorem upd_eq {α : Type} (f : Nat → α) (L : Nat) (x : α) : upd f L x L = x := by
  unfold upd; rw [GChar.beq_self L]; rfl

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem h_comm (p q : MP) (hp : OnlyX G.N p) (hq : OnlyX G.N q) : h (mpMul p q) = h (mpMul q p) := by
  have pe : PEq (mpMul p q) (mpMul q p) := fun ρ => by
    rw [evP_mul, evP_mul]
    generalize evP ρ p = P; generalize evP ρ q = U
    q_ring
  exact hh.congr _ _ (HaarGenS.onlyX_mul G.N _ _ hp hq) (HaarGenS.onlyX_mul G.N _ _ hq hp) pe

theorem lt_succ_cases (i L : Nat) (hi : i < L + 1) : i = L ∨ i < L :=
  GChar.le_cases i L (Nat.le_of_lt_succ hi)

include hh in
/-- **one more member**: the extended family is orthogonal below L + 1 -/
theorem gs_ext (p : MP) (hp : OnlyX G.N p) (us : Nat → MP) (hu : ∀ i, OnlyX G.N (us i)) (n : Nat → Q) (L : Nat)
    (horth : ∀ i j, i < L → j < L → h (mpMul (us i) (us j)) = cond (Nat.beq i j) (n i) ratR.zero)
    (hn : ∀ i, i < L → n i ≠ ratR.zero) :
    ∀ i j, i < L + 1 → j < L + 1 →
      h (mpMul (upd us L (mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L)) i)
        (upd us L (mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L)) j)) =
      cond (Nat.beq i j) (upd n L (h (mpMul (mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L))
        (mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L)))) i) ratR.zero := by
  generalize ev : mpAdd p (GCharP.wsum (GSStep.gsA h p us n) us L) = v
  have hv : OnlyX G.N v := by
    rw [← ev]; exact HaarGenS.onlyX_app G.N _ _ hp (GCharP.only_wsum G _ us hu L)
  have hvk : ∀ k, k < L → h (mpMul v (us k)) = ratR.zero := fun k hk => by
    rw [← ev]; exact GSStep.gs_list G h hh p hp us hu n L horth hn k hk
  intro i j hi hj
  cases lt_succ_cases i L hi with
  | inl ei =>
    cases lt_succ_cases j L hj with
    | inl ej =>
      rw [ei, ej, upd_eq us L v, upd_eq n L, GChar.beq_self L]; rfl
    | inr lj =>
      rw [ei, upd_eq us L v, upd_lt us L v j lj, GChar.beq_gt L j lj, hvk j lj]; rfl
  | inr li =>
    cases lt_succ_cases j L hj with
    | inl ej =>
      rw [ej, upd_lt us L v i li, upd_eq us L v, GChar.beq_lt i L li, h_comm G h hh _ _ (hu i) hv, hvk i li]; rfl
    | inr lj =>
      rw [upd_lt us L v i li, upd_lt us L v j lj, upd_lt n L _ i li]
      exact horth i j li lj

theorem app_nil {α : Type} : ∀ l : List α, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (app_nil l)

include hh in
/-- the norms are nonnegative: h(v v) ≥ 0 (HaarOK.pos), so a member is kept exactly when h(v v) ≠ 0 -/
theorem norm_nn (v : MP) (hv : OnlyX G.N v) : qle zeroQ (h (mpMul v v)) := by
  have p := hh.pos v [] hv (fun _ ht => nomatch ht)
  have e : mpAdd (mpMul v v) (mpMul [] []) = mpMul v v := app_nil _
  rw [e] at p; exact p

end

end GSIter

#print axioms GSIter.upd_lt
#print axioms GSIter.upd_eq
#print axioms GSIter.h_comm
#print axioms GSIter.lt_succ_cases
#print axioms GSIter.gs_ext
#print axioms GSIter.app_nil
#print axioms GSIter.norm_nn
