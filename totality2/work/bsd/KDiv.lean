/-
  bsd/KDiv.lean — BSD goal T39F-E1c-2 (second piece): division with remainder by any nonzero polynomial b. The
  monic multiple monicOf b = c⁻¹·pnorm b (c the top coefficient of b) has length m + 1 and top coefficient 1, so
  the remainder pmod (monicOf b) x of bsd/KRem is short and normalized, and
      x ≡ r + q·b   (coefficientwise)
  for some q (div_spec).
    top_ne, monic_len, monic_top, monic_mul, div_spec
  Lean 4 core plus bsd/PolyRing.
-/
import bsd.PolyRing

namespace KDiv
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing PolyRing

/-- The monic multiple of b. -/
def monicOf (b : QP) : QP := pscale (invQ (lastD (pnorm b) zeroQ)) (pnorm b)

theorem lastD_coef (b : QP) (m : Nat) (h : (pnorm b).length = m + 1) : lastD (pnorm b) zeroQ = coef b m := by
  cases hp : pnorm b with
  | nil => rw [hp] at h; exact Nat.noConfusion h
  | cons x l =>
    rw [hp] at h
    have hl : l.length = m := Nat.succ.inj h
    rw [coef_last, hl, ← hp, coef_pnorm]

theorem top_ne (b : QP) (m : Nat) (h : (pnorm b).length = m + 1) : lastD (pnorm b) zeroQ ≠ zeroQ := by
  rw [lastD_coef b m h]
  intro e
  exact (top_of_len b m h).1 (by rw [e]; rfl)

theorem len_map'' {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map'' f l)

theorem monic_len (b : QP) (m : Nat) (h : (pnorm b).length = m + 1) : (monicOf b).length = m + 1 :=
  (len_map'' _ (pnorm b)).trans h

theorem inv_mul (c : Q) (hc : c ≠ zeroQ) : mulQ (invQ c) c = oneQ := by
  have e : mulQ (invQ c) c = mulQ c (invQ c) := by
    show ratR.mul (invQ c) c = ratR.mul c (invQ c)
    generalize invQ c = d
    lib_ring
  rw [e]
  exact mul_invQ c hc

theorem monic_top (b : QP) (m : Nat) (h : (pnorm b).length = m + 1) : coef (monicOf b) m = oneQ := by
  show coef (pscale (invQ (lastD (pnorm b) zeroQ)) (pnorm b)) m = oneQ
  rw [coef_pscale, coef_pnorm, ← lastD_coef b m h]
  exact inv_mul _ (top_ne b m h)

/-- u·(monicOf b) has the coefficients of (c⁻¹u)·b. -/
theorem monic_mul (b u : QP) : CEq (pmul u (monicOf b)) (pmul (pscale (invQ (lastD (pnorm b) zeroQ)) u) b) := by
  show CEq (pmul u (pscale (invQ (lastD (pnorm b) zeroQ)) (pnorm b))) (pmul (pscale (invQ (lastD (pnorm b) zeroQ)) u) b)
  generalize invQ (lastD (pnorm b) zeroQ) = k
  exact ceq_trans (pmul_comm (pscale k (pnorm b)) u)
    (ceq_trans (pmul_pscale k u (pnorm b))
      (ceq_trans (pscale_congr k (ceq_trans (pmul_comm u (pnorm b)) (pmul_congrR (cpn b) u)))
        (ceq_symm (pmul_pscale k b u))))

/-- **Division with remainder by a nonzero b.** -/
theorem div_spec (b : QP) (m : Nat) (h : (pnorm b).length = m + 1) (x : QP) :
    (∃ q, CEq x (padd (pmod (monicOf b) x) (pmul q b))) ∧
    (pmod (monicOf b) x).length < m + 1 ∧ pnorm (pmod (monicOf b) x) = pmod (monicOf b) x := by
  have hl := monic_len b m h
  have ht := monic_top b m h
  have sp := pmod_spec (monicOf b) m hl ht x
  refine ⟨?_, by rw [hl] at sp; exact sp.1, sp.2⟩
  obtain ⟨u, hu⟩ := pmod_cong (monicOf b) x
  exact ⟨pscale (invQ (lastD (pnorm b) zeroQ)) u, ceq_trans hu (padd_congr (ceq_refl _) (monic_mul b u))⟩

end KDiv

#print axioms KDiv.lastD_coef
#print axioms KDiv.top_ne
#print axioms KDiv.monic_len
#print axioms KDiv.inv_mul
#print axioms KDiv.monic_top
#print axioms KDiv.monic_mul
#print axioms KDiv.div_spec
