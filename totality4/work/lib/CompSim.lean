/-
  lib/CompSim.lean — T46 shared library: the companion matrix of f(x + t) plus t I is similar to that of f.
  For f monic of degree m = m' + 1 (any commutative ring), f_t = taylor t f, C = comp (row-form companion),
  P_ik = [x^k](x − t)^i (lib/PowShift, det P = 1):
    P · C_f = (C_(f_t) + t I) · P          (entries i, k < m)
  Rows i < m': both sides are the coefficients of x (x − t)^i; row m': both are those of x (x − t)^(m') − f,
  using f_t(x − t) = f (lib/TaylorLin.taylor_inv).
    beq_self, beq_lt, comp_lo, comp_hi   the two kinds of companion rows
    sum_shift_idM                        Σ_j F_j [j + 1 = k] = [x^k](0 :: F)
    comp_sim                             the identity
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PowShift
import lib.EvMShift

namespace LibCompSim
open DetChain LibRing LibSum LibSemi LibMat LibDet LibPoly LibSylvRes LibSylvScal LibCfMul LibTaylorShift LibResCoprime
  LibTaylorLin LibPowShift LibDetCompanion

variable {R : Type} (K : CRing R)

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem beq_lt : ∀ j m : Nat, j < m → Nat.beq j m = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, m + 1, h => beq_lt j m (Nat.lt_of_succ_lt_succ h)

theorem comp_lo (m' : Nat) (a : Nat → R) (j k : Nat) (hj : j < m') : comp K (m' + 1) a j k = idM K (j + 1) k := by
  show cond (Nat.beq (j + 1) (m' + 1)) _ _ = _
  rw [show Nat.beq (j + 1) (m' + 1) = Nat.beq j m' from rfl, beq_lt j m' hj]; rfl

theorem comp_hi (m' : Nat) (a : Nat → R) (k : Nat) : comp K (m' + 1) a m' k = K.neg (a k) := by
  show cond (Nat.beq (m' + 1) (m' + 1)) _ _ = _
  rw [beq_self]; rfl

/-- Σ_(j<N) F_j [j + 1 = k] is F_(k−1) (0 when k = 0), for k ≤ N. -/
theorem sum_shift_idM (N : Nat) (F : Nat → R) (L : List R) (hF : ∀ j, F j = cf K L j) (k : Nat) (hk : k ≤ N) :
    sum (toSemi K) (fun j => K.mul (F j) (idM K (j + 1) k)) (rng N) = cf K (K.zero :: L) k := by
  cases k with
  | zero =>
    exact LibResMulB.sum_none K _ N (fun j _ => by
      show K.mul (F j) K.zero = K.zero
      lib_ring)
  | succ k =>
    have e := mmul_ident_r (toSemi K) N (fun _ j => F j) 0 (j := k) hk
    show sum (toSemi K) (fun j => K.mul (F j) (idM K j k)) (rng N) = cf K L k
    rw [← hF k]
    refine Eq.trans ?_ e
    exact sum_ext (toSemi K) _ _ (fun j => rfl) _

/-- **P C_f = (C_(f_t) + t I) P**, P_ik = [x^k](x − t)^i, entries i, k < m' + 1. -/
theorem comp_sim (m' : Nat) (f : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one) (t : R)
    (i k : Nat) (hi : i < m' + 1) (hk : k < m' + 1) :
    mmul (toSemi K) (m' + 1) (fun a b => cf K (powX K (K.neg t) a) b) (comp K (m' + 1) (cf K f)) i k
      = mmul (toSemi K) (m' + 1) (fun a b => K.add (comp K (m' + 1) (cf K (taylor K t f)) a b) (K.mul t (idM K a b)))
          (fun a b => cf K (powX K (K.neg t) a) b) i k := by
  -- left side
  have hL : mmul (toSemi K) (m' + 1) (fun a b => cf K (powX K (K.neg t) a) b) (comp K (m' + 1) (cf K f)) i k
      = K.add (cf K (K.zero :: powX K (K.neg t) i) k) (K.mul (cf K (powX K (K.neg t) i) m') (K.neg (cf K f k))) := by
    show sum (toSemi K) (fun j => K.mul (cf K (powX K (K.neg t) i) j) (comp K (m' + 1) (cf K f) j k)) (rng (m' + 1)) = _
    rw [sum_rng_succ]
    show K.add _ (K.mul _ (comp K (m' + 1) (cf K f) m' k)) = _
    rw [comp_hi, sum_ext_mem (toSemi K) _ (fun j => K.mul (cf K (powX K (K.neg t) i) j) (idM K (j + 1) k)) _
      (fun j hj => by
        show K.mul _ (comp K (m' + 1) (cf K f) j k) = _
        rw [comp_lo K m' _ j k (LibBinom.mem_rng hj)]),
      sum_shift_idM K m' _ (powX K (K.neg t) i) (fun _ => rfl) k (Nat.le_of_lt_succ hk)]
  rw [hL, LibEvMShift.mmul_shift_l K (m' + 1) _ _ t i k hi]
  cases Nat.lt_or_ge i m' with
  | inl him =>
    have hR : mmul (toSemi K) (m' + 1) (comp K (m' + 1) (cf K (taylor K t f))) (fun a b => cf K (powX K (K.neg t) a) b) i k
        = cf K (powX K (K.neg t) (i + 1)) k := by
      refine (sum_ext_mem (toSemi K) _ (fun l => K.mul (idM K (i + 1) l) (cf K (powX K (K.neg t) l) k)) _ (fun l _ => by
        show K.mul (comp K (m' + 1) _ i l) _ = _
        rw [comp_lo K m' _ i l him])).trans ?_
      exact mmul_ident_l (toSemi K) (m' + 1) (fun a b => cf K (powX K (K.neg t) a) b) (Nat.succ_lt_succ him) k
    rw [hR, powX_upper K _ i m' him, powX_succ K (K.neg t) i k, cf_addP, cf_mulC]
    lib_ring
  | inr him =>
    have hie : m' = i := by
      obtain ⟨u, hu⟩ := Nat.le.dest him
      cases u with
      | zero => exact hu
      | succ u => exact absurd hi (Nat.not_lt_of_le (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le u)) m') (Nat.le_of_eq hu)))
    subst hie
    have hlen : (taylor K t f).length = m' + 2 := (len_taylor K t f).trans hf
    have htop : cf K (taylor K t f) (m' + 1) = K.one := (cf_taylor_top K t f (m' + 1) hf).trans hm
    have hsum := taylor_sum K (K.neg t) (taylor K t f) (m' + 1 + 1) (Nat.le_of_eq hlen) k
    rw [taylor_inv, sum_rng_succ, htop] at hsum
    have hR : mmul (toSemi K) (m' + 1) (comp K (m' + 1) (cf K (taylor K t f))) (fun a b => cf K (powX K (K.neg t) a) b) m' k
        = K.neg (sum (toSemi K) (fun l => K.mul (cf K (taylor K t f) l) (cf K (powX K (K.neg t) l) k)) (rng (m' + 1))) := by
      refine (sum_ext (toSemi K) _ (fun l => K.neg (K.mul (cf K (taylor K t f) l) (cf K (powX K (K.neg t) l) k))) (fun l => by
        show K.mul (comp K (m' + 1) (cf K (taylor K t f)) m' l) (cf K (powX K (K.neg t) l) k) = K.neg (K.mul (cf K (taylor K t f) l) (cf K (powX K (K.neg t) l) k))
        rw [comp_hi]; lib_ring) _).trans ?_
      exact LibSum.sum_neg K _ _
    rw [hR, powX_diag]
    have hs := powX_succ K (K.neg t) m' k
    rw [cf_addP, cf_mulC] at hs
    generalize sum (toSemi K) (fun l => K.mul (cf K (taylor K t f) l) (cf K (powX K (K.neg t) l) k)) (rng (m' + 1)) = S at hsum ⊢
    rw [hs] at hsum
    have hsum' : cf K f k = K.add S (K.mul K.one (K.add (cf K (K.zero :: powX K (K.neg t) m') k)
        (K.mul (K.neg t) (cf K (powX K (K.neg t) m') k)))) := hsum
    rw [hsum']
    lib_ring

end LibCompSim

#print axioms LibCompSim.beq_self
#print axioms LibCompSim.beq_lt
#print axioms LibCompSim.comp_lo
#print axioms LibCompSim.comp_hi
#print axioms LibCompSim.sum_shift_idM
#print axioms LibCompSim.comp_sim
