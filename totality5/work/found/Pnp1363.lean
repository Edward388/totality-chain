/-
  T330 piece 1363. found/Pnp1363 -- checking one block through the claim table (route (a)-2, step
  (viii), PNP_MAP note 91 progress 56, part (v)): the loaders of Pnp1360, the block simulation of
  Pnp1342 and the readouts of Pnp1362 in a row. The load records start at p0 (four fields of width w
  each) and the readout records follow them at bC p0 w T; the simulated configuration cfg has the
  window registers read through the claim table (hreg) and its pc in u; the clock supply S, its
  temporary t and u lie above the counters and outside the work area R .. R + 23. blk_run: from the
  load invariant at 0 the block check either leaves to Nn or reaches the end label of the readouts,
  and then every load passed okRC, every readout of the simulated values irunW m xs P b cfg passed
  okOC, the simulated registers and their counters, the clock and u are empty, and every register
  above the counters outside the work area and u is as at the start; the cost plus potential is at
  most the sum of the load costs, the simulation bound and the readout costs plus the potential at
  the start).

  simB; fin3, finL, hi3, tlo, blk_run.
    * simB; blk_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1362
import found.Pnp1360
import found.Pnp1342

namespace Found.Pnp1363

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (hcd')
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt SOk nb_lt nb_gt)
open Found.Pnp1339 (below)
open Found.Pnp1341 (below2)
open Found.Pnp1333 (sumN)
open Found.Pnp1342 (SimAt sim_run)
open Found.Pnp1359 (okRC)
open Found.Pnp1360 (bC winC LIC LoadAllC costRC load_allC)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC costOR OIC OutAllC out_allC)

/-- The step bound of the block simulation. -/
def simB (b pc : Nat) : Nat := (7 * b + 2) + (pc + 1) + (5 * b + 1) + (pc + 1) + (b + 1)

theorem fin3 (N1 N2 N3 P1 P3 X L B O : Nat) (h1 : N1 + P1 <= L + X) (h2 : N2 <= B) (h3 : N3 + P3 <= O + P1) :
    N1 + N2 + N3 + P3 <= L + B + O + X := by
  have e1 : N1 + N2 + N3 + P3 = (N3 + P3) + (N1 + N2) := by lib_nat
  have e2 : O + P1 + (N1 + N2) = N1 + P1 + N2 + O := by lib_nat
  have e3 : L + B + O + X = L + X + B + O := by lib_nat
  rw [e1]
  refine Nat.le_trans (Nat.add_le_add_right h3 _) ?_
  rw [e2, e3]
  exact Nat.add_le_add_right (Nat.add_le_add h1 h2) O

theorem finL (N1 P L X B O : Nat) (h : N1 + P <= L + X) : N1 + P <= L + B + O + X := by
  have e : L + B + O + X = (L + X) + (B + O) := by lib_nat
  rw [e]; exact Nat.le_trans h (Nat.le_add_right _ _)

theorem hi3 (T i : Nat) (hi : 3 * T + 1 <= i) (r : Nat) (hr : r < T) :
    Nat.beq i r = false /\ Nat.beq i (Ab T r) = false /\ Nat.beq i (Be T r) = false := by
  obtain ⟨a, b, c⟩ := below2 T i r hr hi
  exact ⟨nb_gt _ _ a, nb_gt _ _ b, nb_gt _ _ c⟩

theorem tlo (T r : Nat) (hr : r < T) :
    Nat.beq T r = false /\ Nat.beq T (Ab T r) = false /\ Nat.beq T (Be T r) = false :=
  ⟨nb_gt _ _ hr, nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self T) (Nat.le_add_left (T + 1) r)),
    nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self T)
      (Nat.succ_le_succ (Nat.le_add_right T T))) (Nat.le_add_left (T + T + 1) r))⟩

/-- Checking one block through the claim table. -/
theorem blk_run (xs : List (List Bool)) (q : List IIns) (o D1 D2 k R T Nn m w W p0 S t u wB E e1 b : Nat)
    (psCF : Nat -> Nat -> List Bool) (psF psO psG : Nat -> List Bool) (jv : List Bool) (P : List IIns) (cfg : Cfg)
    (hL : LoadAllC q o D1 k R T Nn psCF psF) (hSim : SimAt q (o + D1 * T) S t u T wB E e1 P)
    (hO : OutAllC q e1 D2 k R T Nn psO psG) (hok : forall n ins, inthI P n = some ins -> SOk T ins)
    (hR : 3 * T + 1 <= R) (hS : 3 * T + 1 <= S) (ht : 3 * T + 1 <= t) (hu : 3 * T + 1 <= u)
    (hSt : Nat.beq S t = false) (hSu : Nat.beq S u = false) (htu : Nat.beq t u = false)
    (hSR : forall j, j <= 23 -> Nat.beq S (R + j) = false) (htR : forall j, j <= 23 -> Nat.beq t (R + j) = false)
    (huR : forall j, j <= 23 -> Nat.beq u (R + j) = false)
    (x : Nat -> List Bool) (h0 : LIC xs k R T m w W p0 psCF psF jv x 0 x)
    (hreg : forall r, r < T -> cfg.regs r = winC xs k (bC p0 w r) w W (psCF 0 r) (psCF 1 r) (psF r) jv)
    (hT : x T = []) (hxS : x S = onesL b) (hxt : x t = []) (hxu : x u = onesL cfg.pc) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y (R + 16)) <= sumN (fun r => costRC xs k (bC p0 w r) w W m (psCF 0 r) (psCF 1 r) (psF r) jv) T +
        simB b cfg.pc + sumN (costOR xs k (bC p0 w T) w W m psO psG jv (irunW m xs P b cfg).regs) T +
        6 * ones (x (R + 16)) /\
      ((IRuns xs q N o x (e1 + D2 * T) y /\
        (forall r, r < T -> okRC xs k W (psCF 0 r) (psCF 1 r) (psF r) jv = true) /\
        (forall r, r < T -> okOC xs k (oC (bC p0 w T) w r) w W (psO r) (psG r) jv ((irunW m xs P b cfg).regs r) = true /\
          y r = [] /\ y (Ab T r) = [] /\ y (Be T r) = []) /\
        y T = [] /\ y u = [] /\
        forall i, (forall j, j <= 23 -> Nat.beq i (R + j) = false) -> 3 * T + 1 <= i -> Nat.beq i u = false ->
          y i = x i) \/
        IRuns xs q N o x Nn y) := by
  have TR : T < R := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right T (T + T))
    (Nat.le_of_eq (by lib_nat)))) hR
  have le22 : forall j, j <= 22 -> j <= 23 := fun j h => Nat.le_succ_of_le h
  obtain ⟨N1, y1, b1, r1⟩ := load_allC xs q o D1 k R T Nn m w W p0 psCF psF jv x hL hR x h0
  cases r1 with
  | inr F =>
    exact ⟨N1, y1, finL _ _ _ _ _ _ b1, Or.inr F⟩
  | inl LR =>
    obtain ⟨R1, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, J1, J2, J3, J4, J5, I11⟩ := LR
    have hT1 : y1 T = [] := (I11 T (fun j _ => below R T j TR) (fun r' hr' => tlo T r' hr')).trans hT
    have hS1 : y1 S = onesL b := (I11 S (fun j hj => hSR j (le22 j hj)) (fun r' hr' => hi3 T S hS r' hr')).trans hxS
    have ht1 : y1 t = [] := (I11 t (fun j hj => htR j (le22 j hj)) (fun r' hr' => hi3 T t ht r' hr')).trans hxt
    have hu1 : y1 u = onesL cfg.pc := (I11 u (fun j hj => huR j (le22 j hj)) (fun r' hr' => hi3 T u hu r' hr')).trans hxu
    have hlo : forall r, r < T -> y1 r = cfg.regs r := fun r hr => (I1 r hr).1.trans (hreg r hr).symm
    have hcnt : forall r, r < T -> Cnt m (cfg.regs r) (y1 (Ab T r)) (y1 (Be T r)) := fun r hr => by
      have c := (I1 r hr).2.1
      rw [(I1 r hr).1, <- hreg r hr] at c; exact c
    obtain ⟨N2, y2, b2, R2, s1, s2, s3, s4, s5⟩ := sim_run xs q (o + D1 * T) S t u T wB E e1 P hSim hok hS ht hu
      hSt hSu htu m b cfg y1 hlo hcnt hT1 hS1 ht1 hu1
    have hRj : forall j, j <= 23 -> y2 (R + j) = y1 (R + j) := fun j hj =>
      s5 (R + j) (Nat.le_trans hR (Nat.le_add_right R j)) (hcd' _ _ (huR j hj))
    have O0 : OIC xs k R T m w W (bC p0 w T) psO psG jv (irunW m xs P b cfg).regs y2 0 y2 := by
      refine ⟨fun r' h => absurd h (Nat.not_lt_zero _), fun r' _ hr' => ⟨s1 r' hr', s2 r' hr'⟩, fun j hj => ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩
      · rw [hRj j (Nat.le_trans hj (Nat.le_of_ble_eq_true rfl))]; exact I3 j hj
      · rw [hRj 13 (Nat.le_of_ble_eq_true rfl)]; exact I5
      · rw [hRj 14 (Nat.le_of_ble_eq_true rfl)]; exact I6
      · rw [hRj 15 (Nat.le_of_ble_eq_true rfl)]; exact I7
      · rw [hRj 17 (Nat.le_of_ble_eq_true rfl)]; exact I8
      · rw [hRj 18 (Nat.le_of_ble_eq_true rfl)]; exact I9
      · rw [hRj 16 (Nat.le_of_ble_eq_true rfl), I10]
        show bC p0 w T = bC p0 w T + 0 * (2 * w); rw [Nat.zero_mul, Nat.add_zero]
      · rw [hRj 19 (Nat.le_of_ble_eq_true rfl)]; exact J1
      · rw [hRj 20 (Nat.le_of_ble_eq_true rfl)]; exact J2
      · rw [hRj 21 (Nat.le_of_ble_eq_true rfl)]; exact J3
      · rw [hRj 22 (Nat.le_of_ble_eq_true rfl)]; exact J4
      · rw [hRj 23 (Nat.le_refl 23)]; exact J5
    obtain ⟨N3, y3, b3, r3⟩ := out_allC xs q e1 D2 k R T Nn m w W (bC p0 w T) psO psG jv (irunW m xs P b cfg).regs y2
      hO hR y2 O0
    rw [hRj 16 (Nat.le_of_ble_eq_true rfl)] at b3
    have B : N1 + N2 + N3 + 6 * ones (y3 (R + 16)) <=
        sumN (fun r => costRC xs k (bC p0 w r) w W m (psCF 0 r) (psCF 1 r) (psF r) jv) T + simB b cfg.pc +
          sumN (costOR xs k (bC p0 w T) w W m psO psG jv (irunW m xs P b cfg).regs) T + 6 * ones (x (R + 16)) :=
      fin3 _ _ _ _ _ _ _ _ _ b1 b2 b3
    have R12 := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
    cases r3 with
    | inr F => exact ⟨N1 + N2 + N3, y3, B, Or.inr (iruns_seq xs q _ N3 _ _ _ _ _ _ R12 F)⟩
    | inl OR =>
      obtain ⟨R3, O1, O2, O3, O4, O5, O6, O7, O8, O9, K1, K2, K3, K4, K5, O11⟩ := OR
      refine ⟨N1 + N2 + N3, y3, B, Or.inl ⟨iruns_seq xs q _ N3 _ _ _ _ _ _ R12 R3, fun r hr => (I1 r hr).2.2,
        O1, ?_, ?_, ?_⟩⟩
      · rw [O11 T (fun j _ => below R T j TR) (fun r' hr' => tlo T r' hr')]; exact s3
      · rw [O11 u huR (fun r' hr' => hi3 T u hu r' hr')]; exact s4
      · intro i hi h3 hiu
        rw [O11 i hi (fun r' hr' => hi3 T i h3 r' hr'), s5 i h3 hiu]
        exact I11 i (fun j hj => hi j (le22 j hj)) (fun r' hr' => hi3 T i h3 r' hr')

end Found.Pnp1363

#print axioms Found.Pnp1363.fin3
#print axioms Found.Pnp1363.finL
#print axioms Found.Pnp1363.hi3
#print axioms Found.Pnp1363.tlo
#print axioms Found.Pnp1363.blk_run
