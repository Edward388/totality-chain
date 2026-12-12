/-
  lang/BianchiD11N47H_V — the cuspidal class Vc of BianchiD11N47 (heckecusp.py): M·Vc = 0 (Vc vanishes on the parabolic subgroups of the cusps 0, ∞ — computed).
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD11N47

namespace BianchiD11N47

set_option maxRecDepth 100000

/-- the cuspidal class, values on the Schreier generators. -/
def Vc : List Int := [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), (-1 : Int), 1, 0, 0, (-1 : Int), 0, (-1 : Int), 0, 0, 1, 0, (-1 : Int), 0, 0, (-1 : Int), (-1 : Int), (-1 : Int), 1, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1 : Int), (-1 : Int), (-1 : Int), 0, (-1 : Int), 1, 0, (-1 : Int), 0, 0, (-1 : Int), 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0]

set_option maxHeartbeats 0 in
theorem kc0 : ColCert2.Rows0 Vc M0 :=
  ColCert2.rows0_of (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) Vc M0 rfl

set_option maxHeartbeats 0 in
theorem kc1 : ColCert2.Rows0 Vc M1 :=
  ColCert2.rows0_of (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) Vc M1 rfl

/-- **Vc is a class in Hom(Γ₀(π), ℤ)**: the relation matrix kills it. -/
theorem kerc : ColCert2.Rows0 Vc Mrows :=
  ColCert2.rows0_app Vc M0 _ kc0 (kc1)

theorem kerc_ne : ColCert2.dot Vc Vc = 32 := rfl

end BianchiD11N47
