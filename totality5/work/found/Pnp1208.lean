/-
  T330 piece 1208. found/Pnp1208 -- the clocked diagonal simulator (route (a)-2, PNP_MAP note 91
  progress 17, step (iv), clock C6: uq2 touches no register 200..203 (one computation with the checker
  of Pnp1207), so LV = LW uq2 is in DLINL (Pnp1206); on an input of diag_unif the uq2 run of at most
  13000 n + 800 <= 16384 (n + 1) steps finishes before the clock, so LV gives the same three answers as
  the unclocked simulator: false on a passing pre-check with CondC, true on a passing pre-check without
  it, true on a failing pre-check).

  LV; uq2_av, lv_dlin, s0_of, clk_fits, lv_diag.
    * LV; uq2_av, lv_dlin, lv_diag.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1201
import found.Pnp1206
import found.Pnp1207

namespace Found.Pnp1208

set_option autoImplicit false

open Found.Pnp760 (unA)
open Found.Pnp774 (IIns)
open Found.Pnp805 (nthS)
open Found.Pnp822 (encP)
open Found.Pnp925 (RdAgree)
open Found.Pnp1181 (sp)
open Found.Pnp1193 (nf)
open Found.Pnp1196 (CondC)
open Found.Pnp1200 (Zn)
open Found.Pnp1205 (s0 XC)
open Found.Pnp1206 (LW wq_dlin wq_agree)
open Found.Pnp1194 (uq2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem uq2_av : Found.Pnp1202.AvoidP XC uq2 := Found.Pnp1207.avPB_sound XC uq2 rfl

/-- The clocked diagonal simulator. -/
def LV : List (List Bool) -> Bool := LW uq2

theorem lv_dlin : Found.Pnp1110.DLINL LV := wq_dlin uq2 uq2_av

theorem s0_of : forall (xs : List (List Bool)) (v : List Bool), nthS xs 0 = some v -> s0 xs = v
  | [], _, h => by cases h
  | _ :: _, _, h => by cases h; rfl

theorem clk_fits (n N : Nat) (h : N <= 13000 * n + 800) : N <= 16384 * (n + 1) :=
  Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul_right n (Nat.le_of_ble_eq_true rfl)) (Nat.le_of_ble_eq_true rfl))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem uq2_len : uq2.length <= 2860 := Nat.le_of_ble_eq_true rfl

theorem lv_diag (xs : List (List Bool)) (w K a c : Nat) (P' : List IIns) (T' : Nat) (rest : List Bool)
    (hk : nthS xs 0 = some (encP (nf w K a c P') (unA (T' + 1) rest)))
    (s : List Bool) (hs : nthS xs 3 = some s) (hPw : (nf w K a c P').length <= w)
    (xsim : List (List Bool)) (hRd : forall p1 ins p2, nf w K a c P' = p1 ++ ins :: p2 -> RdAgree xs xsim 0 1 2 5 ins) :
    (sp (T' + 1) (Zn w K a c P') 28 <= (encP (nf w K a c P') (unA (T' + 1) rest)).length ->
      CondC xs w s (nf w K a c P') K xsim T' -> LV xs = false) /\
    (sp (T' + 1) (Zn w K a c P') 28 <= (encP (nf w K a c P') (unA (T' + 1) rest)).length ->
      (CondC xs w s (nf w K a c P') K xsim T' -> False) -> LV xs = true) /\
    ((encP (nf w K a c P') (unA (T' + 1) rest)).length < sp (T' + 1) (Zn w K a c P') 28 -> LV xs = true) := by
  have D := Found.Pnp1201.diag_unif xs w K a c P' T' rest hk s hs hPw xsim hRd
  have e0 := s0_of xs _ hk
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · obtain ⟨N, y, hN, R, hb⟩ := D.1 h1 h2
    have k := wq_agree uq2 uq2_av xs N 2860 y R uq2_len (by rw [e0]; exact clk_fits _ N hN)
    exact k.trans hb
  · obtain ⟨N, y, hN, R, hb⟩ := D.2.1 h1 h2
    have k := wq_agree uq2 uq2_av xs N 2860 y R uq2_len (by rw [e0]; exact clk_fits _ N hN)
    exact k.trans hb
  · obtain ⟨N, y, hN, R, hb⟩ := D.2.2 h1
    have k := wq_agree uq2 uq2_av xs N 2860 y R uq2_len (by rw [e0]; exact clk_fits _ N hN)
    exact k.trans hb

end Found.Pnp1208

#print axioms Found.Pnp1208.uq2_av
#print axioms Found.Pnp1208.lv_dlin
#print axioms Found.Pnp1208.s0_of
#print axioms Found.Pnp1208.clk_fits
#print axioms Found.Pnp1208.uq2_len
#print axioms Found.Pnp1208.lv_diag
