/-
  ym/KerSum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8m, part 2): the polynomial kernels of ym/SliceKer and the
  kernels on the finite configurations of ym/LinkInv.
    iL_sum    the integral over the first n links is the finite sum over them, the other links being kept
    cmp_sum   the composition of two kernels is the finite sum over the middle configuration
    pow_sum   **the kernel of n + 1 steps is the power pow of ym/CellLoss of the values of the kernel**, for all exact sums of large degree
    tr_sum    **its trace is the finite sum over the diagonal**, for all exact sums of large degree
  Lean 4 core only, no axioms.
-/
import ym.HaarSum

namespace KerSum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LeftInv
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap HaarSum
open CubLink (DegLe)
open ChiExp (Exa)
open SlabInt (iL)
open SliceKer (cat cmp kp tr pk pk_val cmp_in bk_cons bk_nil)

/-- every polynomial has a degree -/
theorem dg_ex : ∀ F : MP, ∃ D, DegLe D F
  | [] => ⟨0, fun _ h => nomatch h⟩
  | t :: F => by
    obtain ⟨D, h⟩ := dg_ex F
    refine ⟨t.2.length + D, fun s hs => ?_⟩
    cases hs with
    | head => exact Nat.le_add_right _ _
    | tail _ k => exact Nat.le_trans (h s k) (Nat.le_add_left _ _)

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hx : Exa w l D)

include hx in
/-- **the integral over the first links** -/
theorem iL_sum (c : List (Nat → Q)) : ∀ n (F : MP), DegLe D F → evC SU2.N (iL n F) c = I ratR (wn w n) (ln l n) (fun x => evC SU2.N F (enc n x ++ c))
  | 0, F, _ => by
    show evC SU2.N F c = ratR.add (ratR.mul ratR.one (evC SU2.N F c)) ratR.zero
    generalize evC SU2.N F c = x
    lib_ring
  | n + 1, F, h => by
    refine (iL_sum c n (partC SU2 haarSU2 F) (dg_part D F h)).trans ?_
    have e : ∀ y : Cf ratR n, evC SU2.N (partC SU2 haarSU2 F) (enc n y ++ c) = I ratR w l (fun u => evC SU2.N F (qv (LinkInv.co u.1) :: (enc n y ++ c))) := fun y => by
      rw [ev_partC SU2 haarSU2 HaarOKSU2.haar_ok]
      show momP (subst quatSub (specH SU2.N (restV SU2 (enc n y ++ c)) F)) = _
      exact (hx _ _ (MPIdent.vl_subst MPIdent.vl_quat _) (dg_sub _ dg_quat D _ (dg_spec _ D _ F h)) (fun u => (ev_part F (LinkInv.co u.1) (enc n y ++ c)).symm)).symm
    refine (I_cg ratR _ _ _ _ e).trans ?_
    exact (I_sw2 w l (wn w n) (fun u y => evC SU2.N F (qv (LinkInv.co u.1) :: (enc n y ++ c))) (ln l n)).trans
      (I_pr ratR w l (wn w n) (ln l n) (fun x => evC SU2.N F (qv (LinkInv.co x.1.1) :: (enc n x.2 ++ c)))).symm

/-- the values of a kernel at two configurations -/
def val (S : Nat) (A : MP) (x y : Cf ratR S) : Q := evC SU2.N A (cat [enc S x, enc S y])

include hx in
/-- **the composition** -/
theorem cmp_sum (S : Nat) (A B : MP) (h : DegLe D (mpMul (pk S 3 1 0 A) (pk S 3 0 2 B))) (x y : Cf ratR S) :
    val S (cmp S A B) x y = I ratR (wn w S) (ln l S) (fun z => ratR.mul (val S A x z) (val S B z y)) :=
  (iL_sum w l D hx (cat [enc S x, enc S y]) S _ h).trans (I_cg ratR _ _ _ _ (fun z => cmp_in S A B (enc S z) (enc S x) (enc S y) (enc_len S z) (enc_len S x) (enc_len S y)))
end

/-- **the powers of a kernel** -/
theorem pow_sum (S : Nat) (V : MP) : ∀ n, ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → Exa w l D → ∀ x y : Cf ratR S,
    val S (kp S V n) x y = pow ratR (wn w S) (val S V) (ln l S) n x y
  | 0 => ⟨0, fun _ _ _ _ _ _ _ => rfl⟩
  | n + 1 => by
    obtain ⟨D1, h1⟩ := pow_sum S V n
    obtain ⟨D2, h2⟩ := dg_ex (mpMul (pk S 3 1 0 V) (pk S 3 0 2 (kp S V n)))
    refine ⟨D1 + D2, fun D w l hD hx x y => ?_⟩
    refine (cmp_sum w l D hx S V (kp S V n) (dg_le D2 D (Nat.le_trans (Nat.le_add_left _ _) hD) _ h2) x y).trans ?_
    exact I_cg ratR _ _ _ _ (fun z => congrArg (ratR.mul (val S V x z)) (h1 D w l (Nat.le_trans (Nat.le_add_right _ _) hD) hx z y))

/-- **the trace of a kernel** -/
theorem tr_sum (S : Nat) (A : MP) : ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → Exa w l D → tr S A = I ratR (wn w S) (ln l S) (fun x => val S A x x) := by
  obtain ⟨D0, h⟩ := dg_ex (pk S 1 0 0 A)
  refine ⟨D0, fun D w l hD hx => ?_⟩
  refine (int_sum w l D hx S _ (dg_le D0 D hD _ h)).trans (I_cg ratR _ _ _ _ (fun x => ?_))
  have e := pk_val S [enc S x] 0 0 A (bk_cons (enc_len S x) (bk_nil S)) (show 0 < 1 by decide) (show 0 < 1 by decide) (enc_len S x) (enc_len S x)
  have q : cat [enc S x] = enc S x := SliceKer.apnil _
  rw [q] at e
  exact e

/-- **the trace of n + 1 steps** -/
theorem trace (S : Nat) (V : MP) (n : Nat) : ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → Exa w l D →
    tr S (kp S V n) = I ratR (wn w S) (ln l S) (fun x => pow ratR (wn w S) (val S V) (ln l S) n x x) := by
  obtain ⟨D1, h1⟩ := pow_sum S V n
  obtain ⟨D2, h2⟩ := tr_sum S (kp S V n)
  exact ⟨D1 + D2, fun D w l hD hx => (h2 D w l (Nat.le_trans (Nat.le_add_left _ _) hD) hx).trans
    (I_cg ratR _ _ _ _ (fun x => h1 D w l (Nat.le_trans (Nat.le_add_right _ _) hD) hx x x))⟩

end KerSum

#print axioms KerSum.iL_sum
#print axioms KerSum.cmp_sum
#print axioms KerSum.pow_sum
#print axioms KerSum.tr_sum
#print axioms KerSum.trace
