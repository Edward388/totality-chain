/-
  ym/LinkAt — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l6): one link of a configuration of n links is summed again.
    st       the configuration x with the link i replaced by u; its values (vl_i, vl_j)
    avg      **Σ_x F(x) = Σ_x Σ_u F(x with u at i)**, for weights of sum 1
    grad     **so for every link i of the configuration, with the staple A and the action y = β Re (x_i A) + r, A and r free of the link i:
             3 Σ_x (Re x_i A) E_(N+1)(y) = β Σ_x |Im x_i A|² E_N(y)**   (ym/GradRest)
  The action of the box is not yet written in this form; BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GradRest
import ym.HaarSum

namespace LinkAt

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss CubeMono TwistGap SheetSum GroupMv SliceGp PolyInv LinkInv LinkPart LinkGrad GradRest PushProd
open SU2Char (cN)

/-- u at the link i -/
def st (u : Un ratR) : (n : Nat) → Nat → Cf ratR n → Cf ratR n
  | 0, _, x => x
  | _ + 1, 0, x => (u, x.2)
  | n + 1, i + 1, x => (x.1, st u n i x.2)

theorem vl_i (u : Un ratR) : ∀ (n i : Nat) (x : Cf ratR n), i < n → vl ratR n (st u n i x) i = u.1
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _ => rfl
  | n + 1, i + 1, x, h => vl_i u n i x.2 (Nat.lt_of_succ_lt_succ h)

theorem vl_j (u : Un ratR) : ∀ (n i j : Nat) (x : Cf ratR n), i ≠ j → vl ratR n (st u n i x) j = vl ratR n x j
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, 0, _, h => absurd rfl h
  | _ + 1, 0, _ + 1, _, _ => rfl
  | _ + 1, _ + 1, 0, _, _ => rfl
  | n + 1, i + 1, j + 1, x, h => vl_j u n i j x.2 (fun e => h (congrArg Nat.succ e))

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (w1 : sm ratR w l = ratR.one)

include w1 in
theorem I_k (c : Q) : I ratR w l (fun _ => c) = c := by
  have a : I ratR w l (fun _ => c) = ratR.mul c (sm ratR w l) := by
    refine Eq.trans (sm_cg ratR _ _ (fun x => ratR.mul_comm _ _) l) (sm_sc ratR c w l)
  rw [a, w1]
  lib_ring

include w1 in
/-- **one link summed again** -/
theorem avg : ∀ (n i : Nat) (F : Cf ratR n → Q), I ratR (wn w n) (ln l n) F = I ratR (wn w n) (ln l n) (fun x => I ratR w l (fun u => F (st u n i x)))
  | 0, _, F => I_cg ratR _ _ _ _ (fun x => (I_k w l w1 (F x)).symm)
  | n + 1, 0, F => by
    refine (I_pr ratR w l (wn w n) (ln l n) F).trans (Eq.trans ?_ (I_pr ratR w l (wn w n) (ln l n) (fun x : Un ratR × Cf ratR n => I ratR w l (fun u => F (u, x.2)))).symm)
    refine Eq.trans ?_ (I_k w l w1 (I ratR (wn w n) (ln l n) (fun y => I ratR w l (fun u => F (u, y))))).symm
    exact (HaarSum.I_sw2 w l (wn w n) (fun x y => F (x, y)) (ln l n)).symm
  | n + 1, i + 1, F => by
    refine (I_pr ratR w l (wn w n) (ln l n) F).trans (Eq.trans ?_ (I_pr ratR w l (wn w n) (ln l n) (fun x : Un ratR × Cf ratR n => I ratR w l (fun u => F (x.1, st u n i x.2)))).symm)
    exact I_cg ratR w l _ _ (fun a => avg n i (fun y => F (a, y)))

variable (D : Nat) (hw : ∀ f, Pd D f → Li ratR (unG ratR) w l f)

include w1 hw in
/-- **the gradient identity at a link of a configuration** -/
theorem grad (n i : Nat) (hi : i < n) (A : Cf ratR n → H4 Q) (r y : Cf ratR n → Q) (β : Q)
    (hA : ∀ u x, A (st u n i x) = A x) (hr : ∀ u x, r (st u n i x) = r x)
    (hy : ∀ x, y x = ratR.add (ratR.mul β (qm ratR (vl ratR n x i) (A x)).w) (r x))
    (c : Nat → Q) (hc : ∀ n, ratR.mul (cN ratR (n + 1)) (c (n + 1)) = c n) (N : Nat) (h : N + 2 ≤ D) :
    ratR.mul t3 (I ratR (wn w n) (ln l n) (fun x => ratR.mul (qm ratR (vl ratR n x i) (A x)).w (se c (y x) (N + 1)))) =
      ratR.mul β (I ratR (wn w n) (ln l n) (fun x => ratR.mul (nr ratR (qm ratR (vl ratR n x i) (A x)).v) (se c (y x) N))) := by
  rw [avg w l w1 n i (fun x => ratR.mul (qm ratR (vl ratR n x i) (A x)).w (se c (y x) (N + 1))),
    avg w l w1 n i (fun x => ratR.mul (nr ratR (qm ratR (vl ratR n x i) (A x)).v) (se c (y x) N)), ← I_c, ← I_c]
  refine I_cg ratR _ _ _ _ (fun x => ?_)
  have k := rest β (r x) (A x) w l D hw c hc N h
  have e : ∀ u, y (st u n i x) = yv β (r x) (qm ratR u.1 (A x)) := fun u => by
    rw [hy, vl_i u n i x hi, hA, hr]
    rfl
  refine Eq.trans (congrArg _ (I_cg ratR w l _ _ (fun u => ?_))) (k.trans (congrArg _ (I_cg ratR w l _ _ (fun u => ?_))))
  · rw [vl_i u n i x hi, hA, e]
  · rw [vl_i u n i x hi, hA, e]
end

end LinkAt
#print axioms LinkAt.vl_i
#print axioms LinkAt.vl_j
#print axioms LinkAt.I_k
#print axioms LinkAt.avg
#print axioms LinkAt.grad
