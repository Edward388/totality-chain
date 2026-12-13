/-
  T330 piece 1206. found/Pnp1206 -- the clocked program and its linear class (route (a)-2, PNP_MAP
  note 91 progress 17, step (iv), clock C4: for any program q that does not touch the registers
  200..203, WQ q is the clock prefix of Pnp1205 followed by the clocked q of Pnp1202 at 67. On every
  input list it halts within 98316 tot + 98321 steps, so the language LW q read off register 16 at that
  bound is in DLINL; on an input where q halts from the empty registers within 16384 (|s0| + 1) steps,
  LW q is the output bit of q).

  WQ, Bd, LW; app_len, wq_len, wq_clk, s0_le, wq_run, wq_dlin, wq_agree.
    * WQ, Bd, LW; app_len, wq_len, wq_clk, s0_le, wq_run, wq_dlin, wq_agree.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1205
import found.Pnp1203
import found.Pnp1110
import found.Pnp1129
import found.Pnp868
import lib.Semi

namespace Found.Pnp1206

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns irun)
open Found.Pnp778 (emp)
open Found.Pnp799 (IRuns irun_eqv)
open Found.Pnp810 (trs)
open Found.Owf4 (outBit)
open Found.Pnp1109 (tot)
open Found.Pnp1110 (DLINL)
open Found.Pnp1202 (clk ClkAt Corr AvoidP len_clk clkAt_app)
open Found.Pnp1203 (clk_bound clk_agree halt_stay)
open Found.Pnp1205 (pre s0 XC pre_run)

/-- The clock prefix followed by the clocked q. -/
def WQ (q : List IIns) : List IIns := pre ++ clk 200 (67 + q.length + q.length) 67 0 q

/-- The step bound of WQ. -/
def Bd (xs : List (List Bool)) : Nat := 98316 * tot xs + 98321

/-- The bit WQ q leaves in register 16 at the bound. -/
def LW (q : List IIns) (xs : List (List Bool)) : Bool := outBit ((irun xs (WQ q) (Bd xs) (Cfg.mk 0 emp)).regs 16)

theorem app_len : forall (a b : List IIns), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [app_len a b, Nat.add_right_comm]

theorem wq_len (q : List IIns) : (WQ q).length = 67 + q.length + q.length := by
  show (pre ++ _).length = _
  rw [app_len, len_clk]
  exact (Nat.add_assoc 67 _ _).symm

theorem wq_clk (q : List IIns) : ClkAt (WQ q) 67 200 (WQ q).length q := by
  have h : ClkAt (WQ q) 67 200 (67 + q.length + q.length) q := clkAt_app pre q 200 _
  rw [<- wq_len q] at h
  exact h

theorem s0_le : forall xs : List (List Bool), (s0 xs).length <= tot xs
  | [] => Nat.le_refl 0
  | _ :: _ => Nat.le_add_right _ _

theorem e_bdg (t P : Nat) : (6 * P + 12) * t + (6 * P + 17) = ((4 * P + 12) * t + (4 * P + 16)) + (P * (t + 1) + P * (t + 1) + 1) := by lib_nat

theorem e_bdn (t : Nat) : 98316 * t + 98321 = (65548 * t + 65552) + (16384 * (t + 1) + 16384 * (t + 1) + 1) := e_bdg t 16384

theorem e_bd (t s N1 : Nat) (hs : s <= t) (h1 : N1 <= 65548 * s + 65552) :
    N1 + (16384 * (s + 1) + 16384 * (s + 1) + 1) <= 98316 * t + 98321 := by
  rw [e_bdn t]
  have m1 : 16384 * (s + 1) <= 16384 * (t + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ hs)
  exact Nat.add_le_add (Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _))
    (Nat.add_le_add_right (Nat.add_le_add m1 m1) 1)

/-- The run of WQ q: halted at the bound, and the output of q when q halts in time. -/
theorem wq_run (q : List IIns) (hA : AvoidP XC q) (xs : List (List Bool)) :
    (WQ q).length <= (irun xs (WQ q) (Bd xs) (Cfg.mk 0 emp)).pc /\
    forall N0 e y0, IRuns xs q N0 0 emp e y0 -> q.length <= e -> N0 <= 16384 * ((s0 xs).length + 1) ->
      (irun xs (WQ q) (Bd xs) (Cfg.mk 0 emp)).regs 16 = y0 16 := by
  obtain ⟨N1, y, hN1, R, yc, yk⟩ := pre_run xs (clk 200 (67 + q.length + q.length) 67 0 q)
  have R' : IRuns xs (WQ q) N1 0 emp 67 y := R
  let m := 16384 * ((s0 xs).length + 1)
  have hc : Corr XC 67 (Cfg.mk 0 emp) (Cfg.mk 67 y) := ⟨rfl, fun r hr => yk r hr⟩
  have hm : ((Cfg.mk 67 y).regs 200).length = m := by
    show (y 200).length = m
    rw [yc, Found.Pnp868.len_trs]
  have hB := clk_bound xs (WQ q) 67 200 q XC rfl (wq_clk q) (wq_len q) hA m (Cfg.mk 0 emp) (Cfg.mk 67 y) hc hm
  obtain ⟨k, ek⟩ := Found.Pnp1129.le_ex (e_bd (tot xs) _ N1 (s0_le xs) hN1)
  have E0 : irun xs (WQ q) (Bd xs) (Cfg.mk 0 emp) =
      irun xs (WQ q) k (irun xs (WQ q) (m + m + 1) (irun xs (WQ q) N1 (Cfg.mk 0 emp))) := by
    show irun xs (WQ q) (98316 * tot xs + 98321) _ = _
    rw [ek, Found.Pnp799.irun_add', Found.Pnp799.irun_add']
  have Q := irun_eqv xs (WQ q) (m + m + 1) _ _ (show Found.Pnp20.Eqv _ (Cfg.mk 67 y) from R')
  have hst : forall n, irun xs (WQ q) n (irun xs (WQ q) (m + m + 1) (irun xs (WQ q) N1 (Cfg.mk 0 emp))) =
      irun xs (WQ q) (m + m + 1) (irun xs (WQ q) N1 (Cfg.mk 0 emp)) :=
    halt_stay xs (WQ q) _ (by rw [Q.1]; exact hB)
  refine ⟨?_, fun N0 e y0 R0 he hN0 => ?_⟩
  · rw [E0, hst k, Q.1]; exact hB
  · rw [E0, hst k, Q.2 16]
    have CA := clk_agree xs (WQ q) 67 200 q XC rfl (WQ q).length (wq_clk q) hA N0 (Cfg.mk 0 emp) (Cfg.mk 67 y) hc
      (by rw [hm]; exact hN0)
    have hle : N0 + N0 <= m + m + 1 := Nat.le_trans (Nat.add_le_add hN0 hN0) (Nat.le_succ (m + m))
    obtain ⟨j, ej⟩ := Found.Pnp1129.le_ex hle
    have hpc : (WQ q).length <= (irun xs (WQ q) (N0 + N0) (Cfg.mk 67 y)).pc := by
      rw [CA.1, R0.1, wq_len, Nat.add_assoc, Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.add_le_add he he) 67
    rw [ej, Found.Pnp799.irun_add', halt_stay xs (WQ q) _ hpc j, CA.2 16 rfl]
    exact R0.2 16

/-- WQ q decides LW q in linear time. -/
theorem wq_dlin (q : List IIns) (hA : AvoidP XC q) : DLINL (LW q) :=
  ⟨WQ q, 98316, 98321, false, fun xs => ⟨Bd xs, Nat.le_refl _, (wq_run q hA xs).1, rfl⟩⟩

/-- On an input where q halts in time, LW q is the output bit of q. -/
theorem wq_agree (q : List IIns) (hA : AvoidP XC q) (xs : List (List Bool)) (N0 e : Nat) (y0 : Nat -> List Bool)
    (R0 : IRuns xs q N0 0 emp e y0) (he : q.length <= e) (hN0 : N0 <= 16384 * ((s0 xs).length + 1)) :
    LW q xs = outBit (y0 16) := by
  show outBit (_ : List Bool) = _
  rw [(wq_run q hA xs).2 N0 e y0 R0 he hN0]

end Found.Pnp1206

#print axioms Found.Pnp1206.app_len
#print axioms Found.Pnp1206.wq_len
#print axioms Found.Pnp1206.wq_clk
#print axioms Found.Pnp1206.s0_le
#print axioms Found.Pnp1206.e_bdg
#print axioms Found.Pnp1206.e_bdn
#print axioms Found.Pnp1206.e_bd
#print axioms Found.Pnp1206.wq_run
#print axioms Found.Pnp1206.wq_dlin
#print axioms Found.Pnp1206.wq_agree
