/-
  stmt/clay/SU2Quat — T45C-c5: modulo the equations of SU(2) (in the variables 8..15 of the second matrix H), H equals the
  quaternion matrix QH of its first row, entry by entry inside the products H g and g H, and |first row|^2 = 1.
  Certificates generated and checked by work/cert/clay/emit_quatcert.py (gen_quatcert.py), from
    adj H - H* = -(H*H - I) adj H + H* (det H - 1),    H H* - I = H (H*H - I) adj H - (det H - 1) H H* + (det H - 1) I;
  each identity is checked in the kernel by the normal form of stmt/clay/MPNorm.  Lean 4 core only, no axioms.
-/
import stmt.clay.SU2Grp

namespace Open.YangMillsC.SU2Quat

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.SU2Grp

/-- the quaternion matrix [[a + i b, c + i d], [-c + i d, a - i b]] of the first row (a, b, c, d) = variables 8..11 -/
def QH : CM := fun i j => cond (Nat.beq i 0) (cond (Nat.beq j 0) (mpV 8, mpV 9) (mpV 10, mpV 11))
    (cond (Nat.beq j 0) (mpNeg (mpV 10), mpV 11) (mpV 8, mpNeg (mpV 9)))

/-- the products of HaarOK.left / HaarOK.right, and the same with H replaced by QH -/
def HL : CM := cmMul SU2.N (cmVar SU2.N (2 * SU2.N * SU2.N)) (cmVar SU2.N 0)
def QL : CM := cmMul SU2.N QH (cmVar SU2.N 0)
def HR : CM := cmMul SU2.N (cmVar SU2.N 0) (cmVar SU2.N (2 * SU2.N * SU2.N))
def QR : CM := cmMul SU2.N (cmVar SU2.N 0) QH

/-- |first row of H|^2 -/
def nrmH : MP := [(oneQ, [8, 8]), (oneQ, [9, 9]), (oneQ, [10, 10]), (oneQ, [11, 11])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cl0 : InId (SU2.at 8) (mpSub (sMat SU2.N HL 0) (sMat SU2.N QL 0)) :=
  InId_certI _ [] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cl1 : InId (SU2.at 8) (mpSub (sMat SU2.N HL 1) (sMat SU2.N QL 1)) :=
  InId_certI _ [] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cl2 : InId (SU2.at 8) (mpSub (sMat SU2.N HL 2) (sMat SU2.N QL 2)) :=
  InId_certI _ [] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cl3 : InId (SU2.at 8) (mpSub (sMat SU2.N HL 3) (sMat SU2.N QL 3)) :=
  InId_certI _ [] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cl4 : InId (SU2.at 8) (mpSub (sMat SU2.N HL 4) (sMat SU2.N QL 4)) :=
  InId_certI _ [([(qI (1), [0, 14]), (qI (-1), [1, 15])], 4), ([(qI (-1), [0, 15]), (qI (-1), [1, 14])], 5), ([(qI (-1), [0, 12]), (qI (1), [1, 13])], 6), ([(qI (1), [0, 13]), (qI (1), [1, 12])], 7), ([(qI (-1), [0, 10]), (qI (-1), [1, 11])], 8), ([(qI (-1), [0, 11]), (qI (1), [1, 10])], 9), ([(qI (-1), [4, 14]), (qI (1), [5, 15])], 0), ([(qI (1), [4, 15]), (qI (1), [5, 14])], 1), ([(qI (1), [4, 12]), (qI (-1), [5, 13])], 2), ([(qI (-1), [4, 13]), (qI (-1), [5, 12])], 3), ([(qI (1), [4, 8]), (qI (1), [5, 9])], 8), ([(qI (1), [4, 9]), (qI (-1), [5, 8])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cl5 : InId (SU2.at 8) (mpSub (sMat SU2.N HL 5) (sMat SU2.N QL 5)) :=
  InId_certI _ [([(qI (1), [0, 15]), (qI (1), [1, 14])], 4), ([(qI (1), [0, 14]), (qI (-1), [1, 15])], 5), ([(qI (-1), [0, 13]), (qI (-1), [1, 12])], 6), ([(qI (-1), [0, 12]), (qI (1), [1, 13])], 7), ([(qI (1), [0, 11]), (qI (-1), [1, 10])], 8), ([(qI (-1), [0, 10]), (qI (-1), [1, 11])], 9), ([(qI (-1), [4, 15]), (qI (-1), [5, 14])], 0), ([(qI (-1), [4, 14]), (qI (1), [5, 15])], 1), ([(qI (1), [4, 13]), (qI (1), [5, 12])], 2), ([(qI (1), [4, 12]), (qI (-1), [5, 13])], 3), ([(qI (-1), [4, 9]), (qI (1), [5, 8])], 8), ([(qI (1), [4, 8]), (qI (1), [5, 9])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cl6 : InId (SU2.at 8) (mpSub (sMat SU2.N HL 6) (sMat SU2.N QL 6)) :=
  InId_certI _ [([(qI (1), [2, 14]), (qI (-1), [3, 15])], 4), ([(qI (-1), [2, 15]), (qI (-1), [3, 14])], 5), ([(qI (-1), [2, 12]), (qI (1), [3, 13])], 6), ([(qI (1), [2, 13]), (qI (1), [3, 12])], 7), ([(qI (-1), [2, 10]), (qI (-1), [3, 11])], 8), ([(qI (-1), [2, 11]), (qI (1), [3, 10])], 9), ([(qI (-1), [6, 14]), (qI (1), [7, 15])], 0), ([(qI (1), [6, 15]), (qI (1), [7, 14])], 1), ([(qI (1), [6, 12]), (qI (-1), [7, 13])], 2), ([(qI (-1), [6, 13]), (qI (-1), [7, 12])], 3), ([(qI (1), [6, 8]), (qI (1), [7, 9])], 8), ([(qI (1), [6, 9]), (qI (-1), [7, 8])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cl7 : InId (SU2.at 8) (mpSub (sMat SU2.N HL 7) (sMat SU2.N QL 7)) :=
  InId_certI _ [([(qI (1), [2, 15]), (qI (1), [3, 14])], 4), ([(qI (1), [2, 14]), (qI (-1), [3, 15])], 5), ([(qI (-1), [2, 13]), (qI (-1), [3, 12])], 6), ([(qI (-1), [2, 12]), (qI (1), [3, 13])], 7), ([(qI (1), [2, 11]), (qI (-1), [3, 10])], 8), ([(qI (-1), [2, 10]), (qI (-1), [3, 11])], 9), ([(qI (-1), [6, 15]), (qI (-1), [7, 14])], 0), ([(qI (-1), [6, 14]), (qI (1), [7, 15])], 1), ([(qI (1), [6, 13]), (qI (1), [7, 12])], 2), ([(qI (1), [6, 12]), (qI (-1), [7, 13])], 3), ([(qI (-1), [6, 9]), (qI (1), [7, 8])], 8), ([(qI (1), [6, 8]), (qI (1), [7, 9])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel))

/-- **left: H may be replaced by its quaternion form, variable by variable** -/
theorem left_cert : ∀ v, v < 8 → InId (SU2.at 8) (mpSub (sMat SU2.N HL v) (sMat SU2.N QL v))
  | 0, _ => cl0
  | 1, _ => cl1
  | 2, _ => cl2
  | 3, _ => cl3
  | 4, _ => cl4
  | 5, _ => cl5
  | 6, _ => cl6
  | 7, _ => cl7
  | n + 8, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 8 n) h) (Nat.lt_irrefl 8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cr0 : InId (SU2.at 8) (mpSub (sMat SU2.N HR 0) (sMat SU2.N QR 0)) :=
  InId_certI _ [([(qI (1), [2, 14]), (qI (-1), [3, 15])], 4), ([(qI (-1), [2, 15]), (qI (-1), [3, 14])], 5), ([(qI (-1), [2, 12]), (qI (1), [3, 13])], 6), ([(qI (1), [2, 13]), (qI (1), [3, 12])], 7), ([(qI (-1), [2, 10]), (qI (-1), [3, 11])], 8), ([(qI (-1), [2, 11]), (qI (1), [3, 10])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cr1 : InId (SU2.at 8) (mpSub (sMat SU2.N HR 1) (sMat SU2.N QR 1)) :=
  InId_certI _ [([(qI (1), [2, 15]), (qI (1), [3, 14])], 4), ([(qI (1), [2, 14]), (qI (-1), [3, 15])], 5), ([(qI (-1), [2, 13]), (qI (-1), [3, 12])], 6), ([(qI (-1), [2, 12]), (qI (1), [3, 13])], 7), ([(qI (1), [2, 11]), (qI (-1), [3, 10])], 8), ([(qI (-1), [2, 10]), (qI (-1), [3, 11])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cr2 : InId (SU2.at 8) (mpSub (sMat SU2.N HR 2) (sMat SU2.N QR 2)) :=
  InId_certI _ [([(qI (-1), [2, 14]), (qI (1), [3, 15])], 0), ([(qI (1), [2, 15]), (qI (1), [3, 14])], 1), ([(qI (1), [2, 12]), (qI (-1), [3, 13])], 2), ([(qI (-1), [2, 13]), (qI (-1), [3, 12])], 3), ([(qI (1), [2, 8]), (qI (1), [3, 9])], 8), ([(qI (1), [2, 9]), (qI (-1), [3, 8])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cr3 : InId (SU2.at 8) (mpSub (sMat SU2.N HR 3) (sMat SU2.N QR 3)) :=
  InId_certI _ [([(qI (-1), [2, 15]), (qI (-1), [3, 14])], 0), ([(qI (-1), [2, 14]), (qI (1), [3, 15])], 1), ([(qI (1), [2, 13]), (qI (1), [3, 12])], 2), ([(qI (1), [2, 12]), (qI (-1), [3, 13])], 3), ([(qI (-1), [2, 9]), (qI (1), [3, 8])], 8), ([(qI (1), [2, 8]), (qI (1), [3, 9])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cr4 : InId (SU2.at 8) (mpSub (sMat SU2.N HR 4) (sMat SU2.N QR 4)) :=
  InId_certI _ [([(qI (1), [6, 14]), (qI (-1), [7, 15])], 4), ([(qI (-1), [6, 15]), (qI (-1), [7, 14])], 5), ([(qI (-1), [6, 12]), (qI (1), [7, 13])], 6), ([(qI (1), [6, 13]), (qI (1), [7, 12])], 7), ([(qI (-1), [6, 10]), (qI (-1), [7, 11])], 8), ([(qI (-1), [6, 11]), (qI (1), [7, 10])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cr5 : InId (SU2.at 8) (mpSub (sMat SU2.N HR 5) (sMat SU2.N QR 5)) :=
  InId_certI _ [([(qI (1), [6, 15]), (qI (1), [7, 14])], 4), ([(qI (1), [6, 14]), (qI (-1), [7, 15])], 5), ([(qI (-1), [6, 13]), (qI (-1), [7, 12])], 6), ([(qI (-1), [6, 12]), (qI (1), [7, 13])], 7), ([(qI (1), [6, 11]), (qI (-1), [7, 10])], 8), ([(qI (-1), [6, 10]), (qI (-1), [7, 11])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cr6 : InId (SU2.at 8) (mpSub (sMat SU2.N HR 6) (sMat SU2.N QR 6)) :=
  InId_certI _ [([(qI (-1), [6, 14]), (qI (1), [7, 15])], 0), ([(qI (1), [6, 15]), (qI (1), [7, 14])], 1), ([(qI (1), [6, 12]), (qI (-1), [7, 13])], 2), ([(qI (-1), [6, 13]), (qI (-1), [7, 12])], 3), ([(qI (1), [6, 8]), (qI (1), [7, 9])], 8), ([(qI (1), [6, 9]), (qI (-1), [7, 8])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cr7 : InId (SU2.at 8) (mpSub (sMat SU2.N HR 7) (sMat SU2.N QR 7)) :=
  InId_certI _ [([(qI (-1), [6, 15]), (qI (-1), [7, 14])], 0), ([(qI (-1), [6, 14]), (qI (1), [7, 15])], 1), ([(qI (1), [6, 13]), (qI (1), [7, 12])], 2), ([(qI (1), [6, 12]), (qI (-1), [7, 13])], 3), ([(qI (-1), [6, 9]), (qI (1), [7, 8])], 8), ([(qI (1), [6, 8]), (qI (1), [7, 9])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel))

/-- **right: H may be replaced by its quaternion form, variable by variable** -/
theorem right_cert : ∀ v, v < 8 → InId (SU2.at 8) (mpSub (sMat SU2.N HR v) (sMat SU2.N QR v))
  | 0, _ => cr0
  | 1, _ => cr1
  | 2, _ => cr2
  | 3, _ => cr3
  | 4, _ => cr4
  | 5, _ => cr5
  | 6, _ => cr6
  | 7, _ => cr7
  | n + 8, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 8 n) h) (Nat.lt_irrefl 8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **the first row of H is a unit vector modulo the equations of SU(2)** -/
theorem norm_cert : InId (SU2.at 8) (mpSub nrmH (mpC oneQ)) :=
  InId_certI _ [([(qI (1), [8, 14]), (qI (-1), [9, 15])], 0), ([(qI (-1), [8, 15]), (qI (-1), [9, 14])], 1), ([(qI (-1), [8, 12]), (qI (1), [9, 13])], 2), ([(qI (1), [8, 13]), (qI (1), [9, 12])], 3), ([(qI (1), [10, 14]), (qI (-1), [11, 15])], 4), ([(qI (-1), [10, 15]), (qI (-1), [11, 14])], 5), ([(qI (-1), [10, 12]), (qI (1), [11, 13])], 6), ([(qI (1), [10, 13]), (qI (1), [11, 12])], 7), ([(qI (1), []), (qI (-1), [8, 8]), (qI (-1), [9, 9]), (qI (-1), [10, 10]), (qI (-1), [11, 11])], 8)] _ rfl (Norm.sound _ _ (by decide +kernel))

end Open.YangMillsC.SU2Quat

#print axioms Open.YangMillsC.SU2Quat.cl0
#print axioms Open.YangMillsC.SU2Quat.cl1
#print axioms Open.YangMillsC.SU2Quat.cl2
#print axioms Open.YangMillsC.SU2Quat.cl3
#print axioms Open.YangMillsC.SU2Quat.cl4
#print axioms Open.YangMillsC.SU2Quat.cl5
#print axioms Open.YangMillsC.SU2Quat.cl6
#print axioms Open.YangMillsC.SU2Quat.cl7
#print axioms Open.YangMillsC.SU2Quat.left_cert
#print axioms Open.YangMillsC.SU2Quat.cr0
#print axioms Open.YangMillsC.SU2Quat.cr1
#print axioms Open.YangMillsC.SU2Quat.cr2
#print axioms Open.YangMillsC.SU2Quat.cr3
#print axioms Open.YangMillsC.SU2Quat.cr4
#print axioms Open.YangMillsC.SU2Quat.cr5
#print axioms Open.YangMillsC.SU2Quat.cr6
#print axioms Open.YangMillsC.SU2Quat.cr7
#print axioms Open.YangMillsC.SU2Quat.right_cert
#print axioms Open.YangMillsC.SU2Quat.norm_cert
