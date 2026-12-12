/-
  ym/VL3Chk — T45, e8b-L3: kernel Bernstein checks of the four L3 pieces on the unit cells (PolyBox.check).
  Lean 4 core only, no axioms.
-/
import ym.PolyBox
import ym.VL3Data

namespace VL3Chk

set_option maxRecDepth 100000 in
theorem ck0 : PolyBox.check 0 1 78 0 1 5 0 1 0 VL3Data.T0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ck1 : PolyBox.check 0 1 82 0 1 6 0 1 0 VL3Data.T1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ck2 : PolyBox.check 0 1 84 0 1 7 0 1 0 VL3Data.T2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ck3 : PolyBox.check 0 1 84 0 1 8 0 1 7 VL3Data.T3 = true := by decide +kernel

end VL3Chk

#print axioms VL3Chk.ck0
#print axioms VL3Chk.ck1
#print axioms VL3Chk.ck2
#print axioms VL3Chk.ck3
