/-
  ns/PicardIter.lean — T37 goal G795cnB-S6c3b (the Picard iterates stay in the ball, their differences halve, and
  the residual of the J-th iterate is 2^(-J) small): for a state a and 192 X <= nu (X = sum_box |a|, as
  48 (4 X) <= nu), the iterates b_j = picIt a j of ns/PicardNext satisfy
      X_{b_j} + h nu D_{b_j} <= 2 X                                         (ball, ns/PicardBall.pic_keep)
      2 nu Z(b_{j+1} - b_{j+2}) <= nu Z(b_j - b_{j+1})                      (contr, ns/PicardDiff + ns/PicardContr)
      2^J nu Z(b_J - b_{J+1}) <= nu Z(b_0 - b_1)                           (halve, ns/HalveSeq)
  with Z = X + h nu D, and b_J solves the residual implicit step with r = c (b_J - b_{J+1}) (ns/PicardRes) of size
      2^J nu sum_box |r| <= nu Z(b_0 - b_1)                                 (resid),
  while 48 X_{b_J} <= nu (small_it), the smallness asked by ns/WienerRun.
    Zw, eD            the weighted size and the differences b_j - b_{j+1}
    lsum_zero_fn, wX_vz, wD_vz, ite_false_eq, it_vz, eD_supp, back, vadd_back, ball_X, ball_D   helpers
    ball, contr, halve, resid, small_it   the statements
  Lean 4 core plus ns/PicardNext, ns/PicardContr, ns/PicardDiff, ns/HalveSeq. Proofs by hand.
-/
import ns.PicardNext
import ns.PicardContr
import ns.PicardDiff
import ns.HalveSeq

namespace PicardIter
open LibRat LibRing GalerkinQ FlatV BdLip CxBd ShiftSum VAbs WienerImp PicardBall PicardNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- Z = X + h nu D. -/
def Zw (R : Nat) (h nu : Q) (u : K3 → V) : Q := A (wX R u) (M (M h nu) (wD R u))

/-- The differences b_j - b_{j+1} of the iterates. -/
def eD (R : Nat) (h nu : Q) (a : K3 → V) (j : Nat) : K3 → V :=
  fun q => vadd (picIt R h nu a j q) (vneg (picIt R h nu a (j + 1) q))

theorem lsum_zero_fn (f : K3 → Q) (hf : ∀ q, f q = ratR.zero) : ∀ l : List K3, lsumK f l = ratR.zero
  | [] => rfl
  | q :: qs => by
    show A (f q) (lsumK f qs) = ratR.zero
    rw [hf q, lsum_zero_fn f hf qs]
    lib_ring

theorem wX_vz (R : Nat) : wX R (fun _ => vz) = ratR.zero := lsum_zero_fn _ (fun _ => vabs_vz) (box R)

theorem wD_vz (R : Nat) : wD R (fun _ => vz) = ratR.zero :=
  lsum_zero_fn _ (fun q => by
    show M (k2 q) (vabs vz) = ratR.zero
    rw [vabs_vz]
    lib_ring) (box R)

theorem ite_false_eq {α : Type} (b : Bool) (x y : α) (hb : b = false) : (if b = true then x else y) = y := by
  subst hb
  rfl

theorem it_vz (R : Nat) (h nu : Q) (a : K3 → V) : ∀ j q, inBox R q = false → picIt R h nu a j q = vz
  | 0, _, _ => rfl
  | _ + 1, q, hq => ite_false_eq (inBox R q) _ vz hq

theorem vabs_off : vabs (vadd vz (vneg vz)) = ratR.zero := rfl

theorem eD_supp (R : Nat) (h nu : Q) (a : K3 → V) (j : Nat) :
    ∀ q, inBox R q = false → vabs (eD R h nu a j q) = ratR.zero := by
  intro q hq
  show vabs (vadd (picIt R h nu a j q) (vneg (picIt R h nu a (j + 1) q))) = ratR.zero
  rw [it_vz R h nu a j q hq, it_vz R h nu a (j + 1) q hq]
  exact vabs_off

theorem back (x y : Q) : A y (A x (M (N ratR.one) y)) = x := by lib_ring

/-- **x = y + (x - y).** -/
theorem vadd_back (x y : V) : x = vadd y (vadd x (vneg y)) := by
  show (⟨⟨x.x.re, x.x.im⟩, ⟨x.y.re, x.y.im⟩, ⟨x.z.re, x.z.im⟩⟩ : V)
    = ⟨⟨A y.x.re (A x.x.re (M (N ratR.one) y.x.re)), A y.x.im (A x.x.im (M (N ratR.one) y.x.im))⟩,
      ⟨A y.y.re (A x.y.re (M (N ratR.one) y.y.re)), A y.y.im (A x.y.im (M (N ratR.one) y.y.im))⟩,
      ⟨A y.z.re (A x.z.re (M (N ratR.one) y.z.re)), A y.z.im (A x.z.im (M (N ratR.one) y.z.im))⟩⟩
  rw [back x.x.re y.x.re, back x.x.im y.x.im, back x.y.re y.y.re, back x.y.im y.y.im, back x.z.re y.z.re, back x.z.im y.z.im]

theorem ball_X (X Xb Db c : Q) (h : ratPos.nn (A (A X X) (N (A Xb (M c Db))))) (hD : ratPos.nn (M c Db)) :
    ratPos.nn (A (A X X) (N Xb)) :=
  ShiftSum.nn_eq _ (A (A (A X X) (N (A Xb (M c Db)))) (M c Db)) (by
    generalize M c Db = W
    lib_ring) (ratPos.nn_add _ _ h hD)

theorem ball_D (X Xb Db c : Q) (h : ratPos.nn (A (A X X) (N (A Xb (M c Db))))) (hX : ratPos.nn Xb) :
    ratPos.nn (A (A X X) (N (M c Db))) :=
  ShiftSum.nn_eq _ (A (A (A X X) (N (A Xb (M c Db)))) Xb) (by
    generalize M c Db = W
    lib_ring) (ratPos.nn_add _ _ h hX)

theorem wX_nn (R : Nat) (u : K3 → V) : ratPos.nn (wX R u) := GridCoer.lsum_nn _ (fun _ => vabs_nn _) (box R)

theorem hD_nn (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (u : K3 → V) :
    ratPos.nn (M (M h nu) (wD R u)) :=
  ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hnu)
    (GridCoer.lsum_nn _ (fun q => ratPos.nn_mul _ _ (GridCoer.k2_nn q) (vabs_nn _)) (box R))

/-- **The iterates stay in the ball X_b + h nu D_b <= 2 X.** -/
theorem ball (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a : K3 → V) (hX : ratPos.nn (A nu (N (M c48 (A (A (wX R a) (wX R a)) (A (wX R a) (wX R a))))))) :
    ∀ j, ratPos.nn (A (A (wX R a) (wX R a)) (N (Zw R h nu (picIt R h nu a j))))
  | 0 => by
    show ratPos.nn (A (A (wX R a) (wX R a)) (N (A (wX R (fun _ => vz)) (M (M h nu) (wD R (fun _ => vz))))))
    rw [wX_vz, wD_vz]
    exact ShiftSum.nn_eq _ (A (wX R a) (wX R a)) (by
      generalize wX R a = X
      lib_ring) (ratPos.nn_add _ _ (wX_nn R a) (wX_nn R a))
  | j + 1 => pic_keep R h nu hh hnu a (picIt R h nu a j) (picIt R h nu a (j + 1)) (it_supp R h nu a j)
      (it_rel R h nu hh hnu a j) hX (ball R h nu hh hnu a hX j)

/-- **The differences halve.** -/
theorem contr (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a : K3 → V) (hX : ratPos.nn (A nu (N (M c48 (A (A (wX R a) (wX R a)) (A (wX R a) (wX R a))))))) (j : Nat) :
    ratPos.nn (A (M nu (Zw R h nu (eD R h nu a j))) (N (M (A nu nu) (Zw R h nu (eD R h nu a (j + 1)))))) := by
  have hd := PicardDiff.step_diff R h (cK h nu) a (picIt R h nu a (j + 2)) (picIt R h nu a (j + 1))
    (picIt R h nu a (j + 1)) (eD R h nu a j) (picIt R h nu a j)
    (fun q => vadd_back (picIt R h nu a j q) (picIt R h nu a (j + 1) q))
    (it_rel R h nu hh hnu a (j + 1)) (it_rel R h nu hh hnu a j)
  have b1 := ball R h nu hh hnu a hX (j + 1)
  have b0 := ball R h nu hh hnu a hX j
  exact PicardContr.pc_contr R h nu (wX R a) hh hnu (eD R h nu a (j + 1)) (eD R h nu a j)
    (picIt R h nu a (j + 1)) (picIt R h nu a j) (eD_supp R h nu a j) (it_supp R h nu a j) hd hX
    (ball_X _ _ _ _ b1 (hD_nn R h nu hh hnu _)) (ball_D _ _ _ _ b0 (wX_nn R _))

/-- **2^J nu Z(b_J - b_{J+1}) <= nu Z(b_0 - b_1).** -/
theorem halve (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a : K3 → V) (hX : ratPos.nn (A nu (N (M c48 (A (A (wX R a) (wX R a)) (A (wX R a) (wX R a))))))) :
    ∀ J, ratPos.nn (A (M nu (Zw R h nu (eD R h nu a 0))) (N (M (HalveSeq.tw J) (M nu (Zw R h nu (eD R h nu a J)))))) :=
  HalveSeq.halve_pow nu (fun j => Zw R h nu (eD R h nu a j)) (fun j => contr R h nu hh hnu a hX j)

/-- **The J-th iterate solves the residual step with r = c (b_J - b_{J+1}), and 2^J nu |r| <= nu Z(b_0 - b_1).** -/
theorem resid (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a : K3 → V) (hX : ratPos.nn (A nu (N (M c48 (A (A (wX R a) (wX R a)) (A (wX R a) (wX R a))))))) (J : Nat) :
    (∀ k, k ∈ box R → vsc (A ratR.one (M (M h nu) (k2 k))) (picIt R h nu a J k)
      = vadd (vadd (a k) (vsc (A ratR.one (M (M h nu) (k2 k))) (eD R h nu a J k))) (vsc h (nonlin R (picIt R h nu a J) k))) ∧
    ratPos.nn (A (M nu (Zw R h nu (eD R h nu a 0)))
      (N (M (HalveSeq.tw J) (M nu (WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (eD R h nu a J k))))))) := by
  refine ⟨PicardRes.pic_res R h nu a (picIt R h nu a J) (picIt R h nu a (J + 1)) (it_rel R h nu hh hnu a J), ?_⟩
  have s := PicardRes.res_le R h nu hh hnu (eD R h nu a J)
    (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (eD R h nu a J k)) (fun _ _ => rfl)
  have t := halve R h nu hh hnu a hX J
  have hw : ratPos.nn (M (HalveSeq.tw J) nu) := ratPos.nn_mul _ _ (HalveSeq.tw_nn J) hnu
  exact ShiftSum.nn_eq _ _ (by
      show A (M nu (A (wX R (eD R h nu a 0)) (M (M h nu) (wD R (eD R h nu a 0)))))
          (N (M (HalveSeq.tw J) (M nu (WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (eD R h nu a J k))))))
        = A (A (M nu (A (wX R (eD R h nu a 0)) (M (M h nu) (wD R (eD R h nu a 0)))))
          (N (M (HalveSeq.tw J) (M nu (A (wX R (eD R h nu a J)) (M (M h nu) (wD R (eD R h nu a J))))))))
        (M (M (HalveSeq.tw J) nu) (A (A (wX R (eD R h nu a J)) (M (M h nu) (wD R (eD R h nu a J))))
          (N (WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (eD R h nu a J k))))))
      generalize WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (eD R h nu a J k)) = W
      generalize wX R (eD R h nu a 0) = X0
      generalize wD R (eD R h nu a 0) = D0
      generalize wX R (eD R h nu a J) = XJ
      generalize wD R (eD R h nu a J) = DJ
      generalize HalveSeq.tw J = T
      lib_ring)
    (ratPos.nn_add _ _ t (ratPos.nn_mul _ _ hw s))

/-- **48 X_{b_J} <= nu.** -/
theorem small_it (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a : K3 → V) (hX : ratPos.nn (A nu (N (M c48 (A (A (wX R a) (wX R a)) (A (wX R a) (wX R a))))))) (J : Nat) :
    ratPos.nn (A nu (N (M c48 (WienerRun.wn R (picIt R h nu a J))))) := by
  have hC : ratPos.nn c48 := c48_nn'
  have hb := ball_X _ _ _ _ (ball R h nu hh hnu a hX J) (hD_nn R h nu hh hnu _)
  have hx := wX_nn R a
  exact ShiftSum.nn_eq _ (A (A (A nu (N (M c48 (A (A (wX R a) (wX R a)) (A (wX R a) (wX R a)))))) (M c48 (A (A (wX R a) (wX R a)) (N (wX R (picIt R h nu a J))))))
      (M c48 (A (wX R a) (wX R a)))) (by
      show A nu (N (M c48 (wX R (picIt R h nu a J)))) = _
      generalize wX R (picIt R h nu a J) = Xb
      generalize wX R a = X
      generalize c48 = C
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ hX (ratPos.nn_mul _ _ hC hb)) (ratPos.nn_mul _ _ hC (ratPos.nn_add _ _ hx hx)))

end PicardIter

#print axioms PicardIter.Zw
#print axioms PicardIter.eD
#print axioms PicardIter.lsum_zero_fn
#print axioms PicardIter.wX_vz
#print axioms PicardIter.wD_vz
#print axioms PicardIter.ite_false_eq
#print axioms PicardIter.it_vz
#print axioms PicardIter.vabs_off
#print axioms PicardIter.eD_supp
#print axioms PicardIter.back
#print axioms PicardIter.vadd_back
#print axioms PicardIter.ball_X
#print axioms PicardIter.ball_D
#print axioms PicardIter.wX_nn
#print axioms PicardIter.hD_nn
#print axioms PicardIter.ball
#print axioms PicardIter.contr
#print axioms PicardIter.halve
#print axioms PicardIter.resid
#print axioms PicardIter.small_it
