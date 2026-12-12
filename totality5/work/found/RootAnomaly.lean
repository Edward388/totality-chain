/-
  T324. found/RootAnomaly -- one generation's hypercharges are fixed by anomaly
  cancellation (a finite algebraic computation, carried to the end).

  One generation, all fields left-handed (T322: right-handed fields enter as conjugates),
  with hypercharges in units of 1/6 and the normalisation y_Q = 1:
      Q   (3, 2)  y_Q = 1      u^c (3bar, 1)  y_u      d^c (3bar, 1)  y_d
      L   (1, 2)  y_L          e^c (1, 1)     y_e
  The anomalies that must vanish (gauge group SU(3) x SU(2) x U(1), already in the chain):
      SU(3)^2 U(1):     2 y_Q + y_u + y_d = 0
      SU(2)^2 U(1):     3 y_Q + y_L = 0
      gravity^2 U(1):   6 y_Q + 3 y_u + 3 y_d + 2 y_L + y_e = 0
      U(1)^3:           6 y_Q^3 + 3 y_u^3 + 3 y_d^3 + 2 y_L^3 + y_e^3 = 0
  Theorem: over the integers these force y_L = -3, y_e = 6 and (y_u, y_d) = (-4, 2) or
  (2, -4) -- the Standard Model, up to the names of u and d. Ring identities by the shared
  library's normaliser (lib_int, no axioms); integers without zero divisors (int_noZD).
  Written with ASCII forms only. CIC dependence: none.
-/
import lib.IntRing

namespace Found.RootAnomaly

open LibInt

/-- The Standard Model values satisfy the four conditions. -/
theorem sm_cancels :
    2 * 1 + (-4) + 2 = (0 : Int) /\ 3 * 1 + (-3) = (0 : Int) /\
    6 * 1 + 3 * (-4) + 3 * 2 + 2 * (-3) + 6 = (0 : Int) /\
    6 * 1 + 3 * ((-4) * (-4) * (-4)) + 3 * (2 * 2 * 2) + 2 * ((-3) * (-3) * (-3)) + 6 * 6 * 6 = (0 : Int) :=
  And.intro rfl (And.intro rfl (And.intro rfl rfl))

/-- Anomaly cancellation fixes the hypercharges of one generation. -/
theorem hypercharges (yu yd yL ye : Int)
    (h3 : 2 * 1 + yu + yd = 0)
    (h2 : 3 * 1 + yL = 0)
    (hg : 6 * 1 + 3 * yu + 3 * yd + 2 * yL + ye = 0)
    (hc : 6 * 1 + 3 * (yu * yu * yu) + 3 * (yd * yd * yd) + 2 * (yL * yL * yL) + ye * ye * ye = 0) :
    yL = -3 /\ ye = 6 /\ ((yu = -4 /\ yd = 2) \/ (yu = 2 /\ yd = -4)) := by
  have hL : yL = -3 := by
    calc yL = (3 * 1 + yL) + -3 := by lib_int
      _ = 0 + -3 := by rw [h2]
      _ = -3 := by lib_int
  have hd : yd = -2 + -yu := by
    calc yd = (2 * 1 + yu + yd) + (-2 + -yu) := by lib_int
      _ = 0 + (-2 + -yu) := by rw [h3]
      _ = -2 + -yu := by lib_int
  have he : ye = 6 := by
    rw [hd, hL] at hg
    calc ye = (6 * 1 + 3 * yu + 3 * (-2 + -yu) + 2 * -3 + ye) + 6 := by lib_int
      _ = 0 + 6 := by rw [hg]
      _ = 6 := by lib_int
  rw [hd, hL, he] at hc
  have key : (-18) * ((yu + 4) * (yu + -2)) = 0 := by
    calc (-18) * ((yu + 4) * (yu + -2))
        = 6 * 1 + 3 * (yu * yu * yu) + 3 * ((-2 + -yu) * (-2 + -yu) * (-2 + -yu))
          + 2 * (-3 * -3 * -3) + 6 * 6 * 6 := by lib_int
      _ = 0 := hc
  have hz : (yu + 4) * (yu + -2) = 0 := by
    cases int_noZD (-18) ((yu + 4) * (yu + -2)) key with
    | inl h => exact absurd h (fun e => Int.noConfusion e)
    | inr h => exact h
  refine And.intro hL (And.intro he ?_)
  cases int_noZD (yu + 4) (yu + -2) hz with
  | inl h =>
    have h0 : yu + 4 = 0 := h
    have hu : yu = -4 := by
      calc yu = (yu + 4) + -4 := by lib_int
        _ = 0 + -4 := by rw [h0]
        _ = -4 := by lib_int
    refine Or.inl (And.intro hu ?_)
    rw [hd, hu]
    rfl
  | inr h =>
    have h0 : yu + -2 = 0 := h
    have hu : yu = 2 := by
      calc yu = (yu + -2) + 2 := by lib_int
        _ = 0 + 2 := by rw [h0]
        _ = 2 := by lib_int
    refine Or.inr (And.intro hu ?_)
    rw [hd, hu]
    rfl

end Found.RootAnomaly

#print axioms Found.RootAnomaly.sm_cancels
#print axioms Found.RootAnomaly.hypercharges
