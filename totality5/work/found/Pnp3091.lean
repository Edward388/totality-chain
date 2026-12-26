/-
  T330 piece 3091. found/Pnp3091 -- H67 route (i), MagU piece MU3c-21a: choosing the width parameter of the round.
  candPE K M P is a polynomial expression with pe (candPE K M P) n = candW (pe K n) (pe M n) (pe P n) (pe_candPE).
  The width QW := candPE QK QM QP + 8 + (6 QM + 2) meets the three remaining size hypotheses hW, h8 and hM of the
  round loop at every length (hW_QW, h8_QW, hM_QW).
    * bpPE, candPE, pe_candPE, QWof, hW_QW, h8_QW, hM_QW.
  CIC dependence: none.
-/
import found.Pnp3090
namespace Found.Pnp3091
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp3051 (BP candW)

def bpPE (M P : PE) : PE :=
  .add (.add (.add (.add (.mul M (.c 18)) (.c 2)) (.add (.mul M (.c 18)) (.c 2))) (.c 2)) P

def candPE (K M P : PE) : PE := .add (.mul K (.add (.add (bpPE M P) (bpPE M P)) (.c 2))) (.c 2)

theorem pe_candPE (K M P : PE) (n : Nat) : pe (candPE K M P) n = candW (pe K n) (pe M n) (pe P n) := rfl

/-- the width parameter. -/
def QWof (QK QM QP : PE) : PE := .add (.add (candPE QK QM QP) (.c 8)) (.add (.mul (.c 6) QM) (.c 2))

theorem hW_QW (QK QM QP : PE) (n : Nat) : candW (pe QK n) (pe QM n) (pe QP n) <= pe (QWof QK QM QP) n :=
  Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_add_right _ _)

theorem h8_QW (QK QM QP : PE) (n : Nat) : 8 <= pe (QWof QK QM QP) n :=
  Nat.le_trans (Nat.le_add_left 8 _) (Nat.le_add_right _ _)

theorem hM_QW (QK QM QP : PE) (n : Nat) : 6 * pe QM n + 2 <= pe (QWof QK QM QP) n :=
  Nat.le_add_left _ _

end Found.Pnp3091

#print axioms Found.Pnp3091.pe_candPE
#print axioms Found.Pnp3091.hW_QW
#print axioms Found.Pnp3091.h8_QW
#print axioms Found.Pnp3091.hM_QW
