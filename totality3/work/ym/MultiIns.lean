/-
  ym/MultiIns — T45, CL3, local observables, step 2: functions inserted in several consecutive time steps.
  W 0, ..., W m are kernels with |W j| ≤ V pointwise, one for each of the times 0, ..., m.
    kg_dom     the step kernel with any polynomial w in the links t, x, y of the step inserted, |w| ≤ 1, is at most the step kernel
    Pc         the product W 0 ∘ ... ∘ W m;  pc_dom  it is at most V^(m+1)
    kq_ins     **the product of all the steps of a period, the last m + 1 with the insertions, is Pc ∘ V^(r+1)**
    multi_bd   so the change of the mean of a product of functions of the time steps 0, ..., m under the doubling of the time is
               bounded by ym/LocIns.loc_bd
  No hypothesis on the symmetry of the inserted functions and no constant depending on the slice.
  Kernel level, at a fixed truncation.  Lean 4 core only, no axioms.
-/
import ym.LocIns
import ym.StepIns
import ym.TrFlux

namespace MultiIns

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer LatKer TrunProd TrBox Unroll
open TwistGap UnitAct IntStar
open RadMom (ab)
open OpPow (evm Dom int_dom dom_cmp)
open LinkIntegral (pwR)
open WedgeConv (Mj ve_tr)
open LocIns (kx Zb Nb)

/-! ## one step -/

section
variable (M S N : Nat) (g : Q) (Ps : List Pq) (Ts : List (Nat × Nat × Nat))

/-- the step kernel with w inserted -/
def kg (w : MP) : MP := iL M (mpMul w (Fk M S N g Ps Ts))

/-- **it is dominated by the step kernel** -/
theorem kg_dom (hP : ∀ e, e ∈ Ps → Lt S e) (hT : ∀ τ, τ ∈ Ts → τ.1 < S ∧ τ.2.1 < M ∧ τ.2.2 < M) (m : Nat) (hN : N = 2 * m + 2) (w : MP)
    (hw : ∀ t x y : Cf, t.length = M → x.length = S → y.length = S → UC t → UC x → UC y → ab ratR ratO (evC SU2.N w (t ++ (x ++ y))) ratR.one) :
    Dom S (kg M S N g Ps Ts w) (ker M S N g Ps Ts) := fun x y hx hy ux uy => by
  show ab ratR ratO (evC SU2.N (iL M (mpMul w (Fk M S N g Ps Ts))) (x ++ (y ++ []))) (evC SU2.N (iL M (Fk M S N g Ps Ts)) (x ++ (y ++ [])))
  rw [apnil, iL_fz, iL_fz]
  refine int_dom M _ _ (fun t ht ut => ?_)
  rw [fz_val M _ t _ ht, fz_val M _ t _ ht, evm, act_val M S N g Ps Ts hP hT t x y ht hx hy ut ux uy, hN]
  have e0 := ratO.le_trans _ _ _ one_nn (BoxIter.e_low (ratR.add (ss (tm g (lq x)) Ps) (ratR.add (ss (tm g (lq y)) Ps) (ss (ta g t x y) Ts))) m)
  have a := ab_mul2 _ _ _ _ (hw t x y ht hx hy ut ux uy) (ab_self _ e0)
  rw [ratR.one_mul] at a
  exact a

end

/-! ## several steps -/

section
variable (S : Nat)

/-- the product of the kernels of the times 0, ..., m -/
def Pc : (Nat → MP) → Nat → MP
  | W, 0 => W 0
  | W, m + 1 => cmp S (W 0) (Pc (fun j => W (j + 1)) m)

theorem pc_dom (V : MP) : ∀ (m : Nat) (W : Nat → MP), (∀ j, j ≤ m → Dom S (W j) V) → Dom S (Pc S W m) (kp S V m)
  | 0, _, h => h 0 (Nat.le_refl 0)
  | m + 1, W, h => dom_cmp S _ _ _ _ (h 0 (Nat.zero_le _)) (pc_dom V m (fun j => W (j + 1)) (fun j hj => h (j + 1) (Nat.succ_le_succ hj)))

variable (M : Nat) (F : Nat → MP) (V : MP)

/-- **the product over a period with insertions in the last m + 1 factors** -/
theorem kq_ins (r : Nat) (h0 : ∀ k, k ≤ r → VE S (iL M (F k)) V) : ∀ (m : Nat) (W : Nat → MP),
    (∀ j i, j + i = m → VE S (iL M (F (r + 1 + i))) (W j)) → VE S (kq M S F (r + 1 + m)) (cmp S (Pc S W m) (kp S V r))
  | 0, _, h => cmp_ext S _ _ _ _ (h 0 0 rfl) (TrFlux.kq_plain M S F V r h0)
  | m + 1, W, h => ve_tr S _ _ _
      (cmp_ext S _ _ _ _ (h 0 (m + 1) (Nat.zero_add _)) (kq_ins r h0 m (fun j => W (j + 1)) (fun j i e => h (j + 1) i (by rw [← e]; lib_nat))))
      (fun x y hx hy ux uy => (assoc S (W 0) (Pc S (fun j => W (j + 1)) m) (kp S V r) x y hx hy ux uy).symm)

/-- **the insertion of a product of functions of m + 1 time steps under the doubling of the time** -/
theorem multi_bd (hV : Sy S V) (m : Nat) (W : Nat → MP) (h : ∀ j, j ≤ m → Dom S (W j) V) (j b : Nat) (hb : b = Mj j + Mj j + 1) :
    ratO.le (TimeDecay.pw (ratR.add (ratR.mul (Nb S V (Pc S W m) m (b + b)) (Zb S V m (b + b + 1))) (ratR.neg (Nb S V (Pc S W m) m (b + b + 1 + (b + b + 1))))) (j + 1))
      (ratR.mul (ratR.mul (ratR.mul (Zb S V m b) (Zb S V m b)) (ratR.mul (Zb S V m (b + b + 1)) (ratR.mul (Zb S V m (b + b + 1)) (Zb S V m (b + b + 1)))))
        (ratR.mul (pwR ratR (ratR.add (ratR.mul (Zb S V m (b + b + 1)) (Zb S V m (b + b + 1))) (ratR.neg (Zb S V m (b + b + 1 + (b + b + 1) + 1)))) (Mj j))
          (pwR ratR (ratR.add (ratR.mul (Zb S V m (b + b + 1)) (Zb S V m (b + b + 1))) (ratR.neg (Zb S V m (b + b + 1 + (b + b + 1) + 1)))) (Mj j)))) :=
  LocIns.loc_bd S V (Pc S W m) m hV (pc_dom S V m W h) j b hb

end

end MultiIns

#print axioms MultiIns.kg_dom
#print axioms MultiIns.pc_dom
#print axioms MultiIns.kq_ins
#print axioms MultiIns.multi_bd
