/-
  lang/BianchiD7N79H_V — the cuspidal class Vc of BianchiD7N79 (heckecusp.py): M·Vc = 0 (Vc vanishes on the parabolic subgroups of the cusps 0, ∞ — computed).
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD7N79

namespace BianchiD7N79

set_option maxRecDepth 100000

/-- the cuspidal class, values on the Schreier generators. -/
def Vc : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, (-2 : Int), (-2 : Int), 0, 0, 0, 0, 1, 0, 0, 1, 0, (-1 : Int), 1, 2, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, (-2 : Int), 0, 0, (-1 : Int), (-1 : Int), (-1 : Int), 0, 0, (-1 : Int), 0, (-2 : Int), 0, 0, 2, 2, 0, 0, 0, (-1 : Int), (-1 : Int), 0, 0, 0, 0, 0, (-2 : Int), 0, 2, 2, 2, 0, (-2 : Int), 0, 2, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), (-2 : Int), (-1 : Int), 0, 0, 0, 0, 2, 0, 0, (-2 : Int), (-2 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, (-2 : Int), 0, (-1 : Int), (-2 : Int), 1, 0, 0, 1, 0, 2, 2, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, (-1 : Int), 0, 1, 2, (-1 : Int), 0, 0, (-1 : Int), 0, 0, (-2 : Int), (-2 : Int), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 0 in
theorem kc0 : ColCert2.Rows0 Vc M0 :=
  ColCert2.rows0_of (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) Vc M0 rfl

set_option maxHeartbeats 0 in
theorem kc1 : ColCert2.Rows0 Vc M1 :=
  ColCert2.rows0_of (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) Vc M1 rfl

set_option maxHeartbeats 0 in
theorem kc2 : ColCert2.Rows0 Vc M2 :=
  ColCert2.rows0_of (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) Vc M2 rfl

set_option maxHeartbeats 0 in
theorem kc3 : ColCert2.Rows0 Vc M3 :=
  ColCert2.rows0_of (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) Vc M3 rfl

/-- **Vc is a class in Hom(Γ₀(π), ℤ)**: the relation matrix kills it. -/
theorem kerc : ColCert2.Rows0 Vc Mrows :=
  ColCert2.rows0_app Vc M0 _ kc0 (ColCert2.rows0_app Vc M1 _ kc1 (ColCert2.rows0_app Vc M2 _ kc2 (kc3)))

theorem kerc_ne : ColCert2.dot Vc Vc = 136 := rfl

end BianchiD7N79
