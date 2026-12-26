/-
  ym/StepIns — T45, CL1-b3 step 4b and CL3, route (1), step 13: the kernel of one time step with a time plaquette inserted.
  The step kernel of ym/LatKer is V(x, y) = ∫ dt exp(action), truncated at an even order; τ is a plaquette between the slices x and y.
    tw_val    the inserted function is Re tr/2 of the plaquette τ in the blocks t, x, y
    kw_sy     **the kernel V_τ with τ inserted is symmetric**
    kw_dom    **|V_τ(x, y)| ≤ V(x, y)**, since the truncated exponential of even order is positive
    kw_pow    so for every polynomial Φ in a slice and r more links the form of V_τ satisfies
              (m2 Φ Φ V_τ)^(2^j) ≤ (∬ Φ²)^(2^j) tr V^(2^j), j ≥ 1 (ym/OpPow)
  For any lists of plaquettes and any coupling, with no constant depending on the slice.  Lean 4 core only, no axioms.
-/
import ym.OpPow
import ym.TrBox
import ym.BoxIter

namespace StepIns

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer LatKer TrunProd TrBox
open TwistGap UnitAct IntStar
open TwistBox (YL)
open RadMom (ab)
open OpPow (evm Dom int_dom m2 ip sqk pow_dom)
open TimeDecay (pw)

section
variable (M S N : Nat) (g : Q) (Ps : List Pq) (Ts : List (Nat × Nat × Nat))

/-- the plaquette τ in the blocks t, x, y -/
def tw (M S : Nat) (τ : Nat × Nat × Nat) : MP := YL 2 ratR.one [(ratR.one, M + τ.1, τ.2.2, M + S + τ.1, τ.2.1)]

/-- the step kernel with τ inserted -/
def kw (τ : Nat × Nat × Nat) : MP := iL M (mpMul (tw M S τ) (Fk M S N g Ps Ts))

/-- the action of the step -/
def Ac (t x y : Cf) : Q := ratR.add (ss (tm g (lq x)) Ps) (ratR.add (ss (tm g (lq y)) Ps) (ss (ta g t x y) Ts))

theorem tw_val (τ : Nat × Nat × Nat) (hτ : τ.1 < S ∧ τ.2.1 < M ∧ τ.2.2 < M) (t x y : Cf) (ht : t.length = M) (hx : x.length = S) (hy : y.length = S) (ut : UC t) (ux : UC x) (uy : UC y) :
    evC SU2.N (tw M S τ) (t ++ (x ++ y)) = ratR.mul (ratR.mul ratR.one ratR.one) (re4 (lq x τ.1) (lq t τ.2.2) (lq y τ.1) (lq t τ.2.1)) := by
  obtain ⟨h1, h2, h3⟩ := hτ
  have l3 : (t ++ (x ++ y)).length = M + (S + S) := by rw [LinkSign.len_app, LinkSign.len_app, ht, hx, hy]
  have qx : lq (t ++ (x ++ y)) (M + τ.1) = lq x τ.1 := by
    have q := lq_hi t (x ++ y) τ.1
    rw [ht] at q
    exact q.trans (lq_lo x y _ (by rw [hx]; exact h1))
  have qy : lq (t ++ (x ++ y)) (M + S + τ.1) = lq y τ.1 := by
    have q := lq_hi t (x ++ y) (S + τ.1)
    have q2 := lq_hi x y τ.1
    rw [ht] at q
    rw [hx] at q2
    rw [Nat.add_assoc]
    exact q.trans q2
  have qt : ∀ i, i < M → lq (t ++ (x ++ y)) i = lq t i := fun i hi => lq_lo t (x ++ y) i (by rw [ht]; exact hi)
  have v : evC SU2.N (tw M S τ) (t ++ (x ++ y)) = ss (tm ratR.one (lq (t ++ (x ++ y)))) [(ratR.one, M + τ.1, τ.2.2, M + S + τ.1, τ.2.1)] :=
    yl_val ratR.one _ (uc_app t _ ut (uc_app x y ux uy)) _ (fun e he => by
      rw [l3]
      cases he with
      | head => exact ⟨Nat.add_lt_add_left (Nat.lt_of_lt_of_le h1 (Nat.le_add_right S S)) M, Nat.lt_of_lt_of_le h3 (Nat.le_add_right M (S + S)), (by
          show M + S + τ.1 < M + (S + S)
          rw [Nat.add_assoc]
          exact Nat.add_lt_add_left (Nat.add_lt_add_left h1 S) M), Nat.lt_of_lt_of_le h2 (Nat.le_add_right M (S + S))⟩
      | tail _ h' => exact nomatch h')
  rw [v, GBox.ss_one]
  show ratR.mul (ratR.mul ratR.one ratR.one) (re4 (lq (t ++ (x ++ y)) (M + τ.1)) (lq (t ++ (x ++ y)) τ.2.2) (lq (t ++ (x ++ y)) (M + S + τ.1)) (lq (t ++ (x ++ y)) τ.2.1)) = _
  rw [qx, qy, qt _ h3, qt _ h2]

variable (hP : ∀ e, e ∈ Ps → Lt S e) (hT : ∀ τ, τ ∈ Ts → τ.1 < S ∧ τ.2.1 < M ∧ τ.2.2 < M)
include hP hT

/-- **the kernel with the insertion is symmetric** -/
theorem kw_sy (τ : Nat × Nat × Nat) (hτ : τ.1 < S ∧ τ.2.1 < M ∧ τ.2.2 < M) : Sy S (kw M S N g Ps Ts τ) := fun x y hx hy ux uy => by
  show evC SU2.N (iL M (mpMul (tw M S τ) (Fk M S N g Ps Ts))) (x ++ (y ++ [])) = evC SU2.N (iL M (mpMul (tw M S τ) (Fk M S N g Ps Ts))) (y ++ (x ++ []))
  rw [apnil, apnil, iL_fz, iL_fz]
  refine int_star M _ _ (fun t t' ht ht' ut ut' h => ?_)
  rw [fz_val M _ t' _ ht', fz_val M _ t _ ht, evm, evm, tw_val M S τ hτ t' x y ht' hx hy ut' ux uy, tw_val M S τ hτ t y x ht hy hx ut uy ux,
    act_val M S N g Ps Ts hP hT t' x y ht' hx hy ut' ux uy, act_val M S N g Ps Ts hP hT t y x ht hy hx ut uy ux, h _ hτ.2.2, h _ hτ.2.1, re4_sw]
  refine congrArg (fun z => ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) (re4 (lq y τ.1) (lq t τ.2.2) (lq x τ.1) (lq t τ.2.1))) (PolyJensen.E ratR z N)) ?_
  rw [ss_ext (ta g t' x y) (ta g t y x) Ts (fun τ hτ => by
    obtain ⟨_, h2, h3⟩ := hT τ hτ
    unfold ta
    rw [h _ h3, h _ h2, re4_sw])]
  generalize ss (ta g t y x) Ts = a
  generalize ss (tm g (lq x)) Ps = b
  generalize ss (tm g (lq y)) Ps = c
  lib_ring

/-- **the kernel with the insertion is dominated by the step kernel** -/
theorem kw_dom (m : Nat) (hN : N = 2 * m + 2) (τ : Nat × Nat × Nat) (hτ : τ.1 < S ∧ τ.2.1 < M ∧ τ.2.2 < M) : Dom S (kw M S N g Ps Ts τ) (ker M S N g Ps Ts) := fun x y hx hy ux uy => by
  show ab ratR ratO (evC SU2.N (iL M (mpMul (tw M S τ) (Fk M S N g Ps Ts))) (x ++ (y ++ []))) (evC SU2.N (iL M (Fk M S N g Ps Ts)) (x ++ (y ++ [])))
  rw [apnil, iL_fz, iL_fz]
  refine int_dom M _ _ (fun t ht ut => ?_)
  rw [fz_val M _ t _ ht, fz_val M _ t _ ht, evm, tw_val M S τ hτ t x y ht hx hy ut ux uy, act_val M S N g Ps Ts hP hT t x y ht hx hy ut ux uy, hN]
  have e0 := ratO.le_trans _ _ _ one_nn (BoxIter.e_low (ratR.add (ss (tm g (lq x)) Ps) (ratR.add (ss (tm g (lq y)) Ps) (ss (ta g t x y) Ts))) m)
  have a := ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self _ (ratO.mul_nonneg _ _ one_nn one_nn)) (re4_ab (lq x τ.1) (lq t τ.2.2) (lq y τ.1) (lq t τ.2.1) (lq_un x _ ux) (lq_un t _ ut) (lq_un y _ uy) (lq_un t _ ut))) (ab_self _ e0)
  generalize PolyJensen.E ratR (ratR.add (ss (tm g (lq x)) Ps) (ratR.add (ss (tm g (lq y)) Ps) (ss (ta g t x y) Ts))) (2 * m + 2) = z at a ⊢
  rw [show ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) z = z by lib_ring] at a
  exact a

/-- **the quadratic form of the insertion against the traces of the step kernel** -/
theorem kw_pow (m : Nat) (hN : N = 2 * m + 2) (τ : Nat × Nat × Nat) (hτ : τ.1 < S ∧ τ.2.1 < M ∧ τ.2.2 < M) (r : Nat) (Φ : MP) (j : Nat) :
    ratO.le (pw (m2 S r Φ Φ (kw M S N g Ps Ts τ)) (j + 1)) (ratR.mul (pw (ip S r Φ Φ) (j + 1)) (tr S (sqk S (ker M S N g Ps Ts) (j + 1)))) :=
  pow_dom S r Φ _ _ (kw_sy M S N g Ps Ts hP hT τ hτ) (kw_dom M S N g Ps Ts hP hT m hN τ hτ) j

end

end StepIns

#print axioms StepIns.tw_val
#print axioms StepIns.kw_sy
#print axioms StepIns.kw_dom
#print axioms StepIns.kw_pow
