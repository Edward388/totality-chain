/-
  ym/SliceIter — T45, CL1-b3, step 4b, route 3: the two flux sectors under repeated doubling of the time side.
  X_t = Z_t + Z^c_t and Y_t = Z_t − Z^c_t are the sums and differences of the traces without and with the flux, t the number of time steps.
    En         the entry condition at t = 4(r+1):  Y_t X_(t/2)² ≤ 2θ X_t²
    en_dbl     **the condition with θ at t gives the condition with θ² at 2t**
    en_iter    after j doublings the condition holds with θ^(2^j)
    ratio      **(1 − θ_j) Z_t ≤ (1 + θ_j) Z^c_t** at t = 2^j · 4(r+1), θ_j = θ^(2^j)
  The hypothesis X_t > 0 at even times is kept (hpos).  The spatial side is fixed; no constant depends on the volume.  That the entry
  condition holds for the lattice kernels with some θ < 1 independent of the side is not shown here.  Lean 4 core only, no axioms.
-/
import ym.SliceDbl
import ym.DblStep

namespace SliceIter

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SliceKer SliceFlux SliceDbl DblStep

/-- θ^(2^j) -/
def sqi (θ : Q) : Nat → Q
  | 0 => θ
  | j + 1 => ratR.mul (sqi θ j) (sqi θ j)

theorem sqi_nn (θ : Q) (h : ratO.le ratR.zero θ) : ∀ j, ratO.le ratR.zero (sqi θ j)
  | 0 => h
  | j + 1 => ratO.mul_nonneg _ _ (sqi_nn θ h j) (sqi_nn θ h j)

/-- the index after j doublings -/
def ri (r : Nat) : Nat → Nat
  | 0 => r
  | j + 1 => ri r j + ri r j + 1

section
variable (S : Nat) (V U : MP) (hV : Sy S V) (hU : Sy S U) (hUU : VE S (cmp S U U) (cmp S V V)) (hUV : VE S (cmp S U V) (cmp S V U))

/-- the even sector at 2(r+1) time steps -/
def X (r : Nat) : Q := Zs S V U ratR.one (r + r)
/-- the odd sector at 2(r+1) time steps -/
def Y (r : Nat) : Q := Zs S V U (ratR.neg ratR.one) (r + r)

/-- the entry condition at 4(r+1) time steps -/
def En (θ : Q) (r : Nat) : Prop :=
  ratO.le (ratR.mul (Y S V U (r + r + 1)) (ratR.mul (X S V U r) (X S V U r))) (ratR.mul (ratR.add θ θ) (ratR.mul (X S V U (r + r + 1)) (X S V U (r + r + 1))))

theorem s1 : ratR.mul ratR.one ratR.one = ratR.one := by lib_ring

theorem sm : ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one) = ratR.one := by lib_ring

include hV hU hUU hUV in
/-- X_t³ ≤ X_(t/2)² X_(2t) -/
theorem x_cube (hpos : ∀ r, YMChain.Pos ratR ratO (X S V U r)) (r : Nat) :
    ratO.le (ratR.mul (X S V U (r + r + 1)) (ratR.mul (X S V U (r + r + 1)) (X S V U (r + r + 1))))
      (ratR.mul (ratR.mul (X S V U r) (X S V U r)) (X S V U (r + r + 1 + (r + r + 1) + 1))) := by
  have a := sec_conv S V U ratR.one s1 hV hU hUU hUV r (r + r + r + 2)
  have b := sec_conv S V U ratR.one s1 hV hU hUU hUV (r + r + 1) (r + r + 1 + (r + r + 1) + 1)
  rw [show r + (r + r + r + 2) = r + r + 1 + (r + r + 1) by lib_nat] at a
  rw [show r + r + 1 + (r + r + 1 + (r + r + 1) + 1) = r + r + r + 2 + (r + r + r + 2) by lib_nat] at b
  exact cube _ _ _ _ (hpos r).1 (hpos _) (hpos (r + r + r + 2)).1 a b

include hV hU hUU hUV in
theorem y_dbl (r : Nat) : ratO.le (ratR.add (Y S V U (r + r + 1)) (Y S V U (r + r + 1))) (ratR.mul (Y S V U r) (Y S V U r)) := by
  have a := sec_dbl S V U (ratR.neg ratR.one) sm hV hU hUU hUV r
  exact a

include hV hU hUU hUV in
theorem x_dbl (r : Nat) : ratO.le (ratR.add (X S V U (r + r + 1)) (X S V U (r + r + 1))) (ratR.mul (X S V U r) (X S V U r)) := by
  have a := sec_dbl S V U ratR.one s1 hV hU hUU hUV r
  exact a

include hV hU hUU hUV in
theorem y_nn (r : Nat) : ratO.le ratR.zero (Y S V U r) := sec_nn S V U (ratR.neg ratR.one) sm hV hU hUU hUV r

include hV hU hUU hUV in
/-- **one doubling of the time side squares θ** -/
theorem en_dbl (hpos : ∀ r, YMChain.Pos ratR ratO (X S V U r)) (θ : Q) (θ0 : ratO.le ratR.zero θ) (r : Nat) (h : En S V U θ r) :
    En S V U (ratR.mul θ θ) (r + r + 1) :=
  dbl_step (X S V U r) (X S V U (r + r + 1)) (X S V U (r + r + 1 + (r + r + 1) + 1)) (Y S V U (r + r + 1)) (Y S V U (r + r + 1 + (r + r + 1) + 1)) θ
    (hpos r) (hpos _).1 (hpos _).1 (y_nn S V U hV hU hUU hUV _) θ0 (y_dbl S V U hV hU hUU hUV (r + r + 1)) (x_cube S V U hV hU hUU hUV hpos r) h

include hV hU hUU hUV in
theorem en_iter (hpos : ∀ r, YMChain.Pos ratR ratO (X S V U r)) (θ : Q) (θ0 : ratO.le ratR.zero θ) (r : Nat) (h : En S V U θ r) : ∀ j, En S V U (sqi θ j) (ri r j)
  | 0 => h
  | j + 1 => en_dbl S V U hV hU hUU hUV hpos _ (sqi_nn θ θ0 j) _ (en_iter hpos θ θ0 r h j)

include hV hU hUU hUV in
/-- **the ratio of the traces with and without the flux** after j doublings -/
theorem ratio (hpos : ∀ r, YMChain.Pos ratR ratO (X S V U r)) (θ : Q) (θ0 : ratO.le ratR.zero θ) (r : Nat) (h : En S V U θ r) (j : Nat) :
    ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (sqi θ j))) (tr S (kp S V (ri r j + ri r j + 1 + (ri r j + ri r j + 1) + 1))))
      (ratR.mul (ratR.add ratR.one (sqi θ j)) (tr S (cmp S U (kp S V (ri r j + ri r j + 1 + (ri r j + ri r j + 1)))))) := by
  have a := entry_rat (X S V U (ri r j)) (X S V U (ri r j + ri r j + 1)) (Y S V U (ri r j + ri r j + 1)) (sqi θ j) (hpos _) (y_nn S V U hV hU hUU hUV _)
    (x_dbl S V U hV hU hUU hUV _) (en_iter S V U hV hU hUU hUV hpos θ θ0 r h j)
  have b := UVRec.to_sub ratR ratO _ _ (rat_of _ _ _ a)
  unfold X Y Zs at b
  apply UVRec.of_sub ratR ratO
  refine B2Box.nn_cancel ratR ratO _ _ two_pos (ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_))
  generalize tr S (kp S V (ri r j + ri r j + 1 + (ri r j + ri r j + 1) + 1)) = x
  generalize tr S (cmp S U (kp S V (ri r j + ri r j + 1 + (ri r j + ri r j + 1)))) = y
  generalize sqi θ j = t
  lib_ring

end

end SliceIter

#print axioms SliceIter.x_cube
#print axioms SliceIter.en_dbl
#print axioms SliceIter.en_iter
#print axioms SliceIter.ratio
