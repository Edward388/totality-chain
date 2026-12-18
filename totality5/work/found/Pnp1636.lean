/-
  T330 piece 1636. found/Pnp1636 -- the item block check as a decision (route (a)-2, PNP_MAP note 91
  progress 278, completeness step D3c): blkO_runPoD is blkO_runPo (Pnp1598) with the simulation pass
  of simP_runD (Pnp1634) and the readout checks of out_allCoD (Pnp1635), so its reject branch also says
  why: the record checks allA are false, or the end pc compare is false, or for some simulated register
  the pre-check coRd or the readout check okOC is false.

  blkO_runPoD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1598
import found.Pnp1510
import found.Pnp1634
import found.Pnp1635
import found.Pnp1596

namespace Found.Pnp1636

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (hcd' rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1304 (Ab Be mnL)
open Found.Pnp1305 (Cnt SOk nb_lt nb_gt)
open Found.Pnp1508 (SimPAt simP_run)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC OIC OutAllC out_allC)
open Found.Pnp1363 (hi3 tlo)
open Found.Pnp1430 (decN Ready)
open Found.Pnp1431 (RecsAt allA recs_run regs_lt)
open Found.Pnp70 (bsel)
open Found.Pnp1432 (WReady)
open Found.Pnp1434 (OSt)

/-- The block check with the state after the readouts and the end pc checked. -/
theorem blkO_runPoD (xs : List (List Bool)) (q : List IIns) (o : Nat -> Nat) (D2 k R T Nn m s W P S t u wB E e1 b : Nat)
    (vr Z e0 K a1 a2 Yc : Nat) (ps : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool) (psO psG : Nat -> List Bool) (jv : List Bool) (Pg : List IIns) (cfg : Cfg)
    (hL : RecsAt q o k R T Nn T C0 C1 Ps K0 P1 P2 Hh) (hSim : SimPAt q (o T) S t u vr T wB Z E e0 k K (R + 13) (R + 23) a1 a2 Yc e1 Nn Pg ps)
    (B : Nat) (Q0 Q1 Cl : Nat -> List Bool)
    (hO : Found.Pnp1596.OutAllCo q e1 D2 k R B T Nn psO psG Q0 Q1 Cl) (hRB : R + 92 <= B) (huB : u < B \/ B + 26 <= u) (hok : forall n ins, inthI Pg n = some ins -> SOk T ins)
    (hR : 3 * T + 1 <= R) (hS : 3 * T + 1 <= S) (ht : 3 * T + 1 <= t) (hu : 3 * T + 1 <= u)
    (hSt : Nat.beq S t = false) (hSu : Nat.beq S u = false) (htu : Nat.beq t u = false)
    (hSR : S < R \/ R + 92 <= S) (htR : t < R \/ R + 92 <= t) (huR : u < R \/ R + 92 <= u)
    (hv : 3 * T + 1 <= vr) (hvR : vr < R \/ R + 92 <= vr) (hSv : Nat.beq S vr = false) (htv : Nat.beq t vr = false)
    (huv : Nat.beq u vr = false) (hK : R + 92 <= K) (huK : u < K) (hvK : vr < K)
    (x : Nat -> List Bool) (rd : Ready R W m s jv x P)
    (hE : forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = [])
    (hreg : forall r, r < T -> cfg.regs r = decN xs k (P + 8 * W * r) W (C0 r) (C1 r) (Ps r) jv)
    (hT : x T = []) (hxS : x S = onesL b) (hxt : x t = []) (hxu : x u = onesL cfg.pc) (hxv : x vr = [])
    (x0 : forall c, 1 <= c -> c <= 11 -> x (K + c) = [])
    (hBx : forall i, B <= i -> i < B + 26 -> x i = []) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N (o 0) x (e1 + D2 * T) y /\ allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh T = true /\
        mnL (irunW m xs Pg b cfg).pc Pg.length = binV (rdL xs k (binV (rA ps jv)) W []) /\
        (forall r, r < T -> okOC xs k (oC (P + 8 * W * T) W r) W W (psO r) (psG r) jv ((irunW m xs Pg b cfg).regs r) = true /\
          y r = [] /\ y (Ab T r) = [] /\ y (Be T r) = []) /\
        y T = [] /\ y u = [] /\ WReady R W s jv y /\ OSt R W y (oC (P + 8 * W * T) W T) /\ y (R + 23) = jv /\
        (forall r, r < T -> Found.Pnp1596.coRd xs k s W W (P + 8 * W * T) Q0 Q1 Cl jv r = true) /\
        forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> y i = x i) \/
      (IRuns xs q N (o 0) x Nn y /\ (allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh T = false \/ Found.Pnp1353.eqB (onesL (binV (rdL xs k (binV (rA ps jv)) W []))) (onesL (mnL (irunW m xs Pg b cfg).pc Pg.length)) = false \/
        Exists fun r => r < T /\ (Found.Pnp1596.coRd xs k s W W (P + 8 * W * T) Q0 Q1 Cl jv r = false \/ okOC xs k (oC (P + 8 * W * T) W r) W W (psO r) (psG r) jv ((irunW m xs Pg b cfg).regs r) = false))) := by
  have TR : T < R := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right T (T + T))
    (Nat.le_of_eq (by lib_nat)))) hR
  obtain ⟨N1, y1, R1, O1⟩ := recs_run xs q o k R T Nn C0 C1 Ps K0 P1 P2 Hh hR s W m P jv x rd hE T (Nat.le_refl T) hL
  cases ha : allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh T with
  | false =>
    rw [ha] at R1
    exact ⟨N1, y1, Or.inr ⟨R1, Or.inl rfl⟩⟩
  | true =>
    rw [ha] at R1
    obtain ⟨rdy, dec, _, fr⟩ := O1 ha
    have hT1 : y1 T = [] := (fr T (Or.inl TR) (fun i hi => tlo T i hi)).trans hT
    have hS1 : y1 S = onesL b := (fr S hSR (fun i hi => hi3 T S hS i hi)).trans hxS
    have ht1 : y1 t = [] := (fr t htR (fun i hi => hi3 T t ht i hi)).trans hxt
    have hu1 : y1 u = onesL cfg.pc := (fr u huR (fun i hi => hi3 T u hu i hi)).trans hxu
    have hlo : forall r, r < T -> y1 r = cfg.regs r := fun r hr => (dec r hr).1.trans (hreg r hr).symm
    have hcnt : forall r, r < T -> Cnt m (cfg.regs r) (y1 (Ab T r)) (y1 (Be T r)) := fun r hr => by
      have c := (dec r hr).2
      rw [(dec r hr).1, <- hreg r hr] at c; exact c
    have uR : forall j, j < 92 -> Nat.beq (R + j) u = false := fun j hj => by
      cases huR with
      | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R j))
      | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj R) v)
    have vR : forall j, j < 92 -> Nat.beq (R + j) vr = false := fun j hj => by
      cases hvR with
      | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R j))
      | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj R) v)
    have hv1 : y1 vr = [] := (fr vr hvR (fun i hi => hi3 T vr hv i hi)).trans hxv
    have h01 : forall c, 1 <= c -> c <= 11 -> y1 (K + c) = [] := fun c a b' => by
      have kb : 3 * T + 1 <= K + c := Nat.le_trans hR (Nat.le_trans (Nat.le_add_right R 92)
        (Nat.le_trans hK (Nat.le_add_right K c)))
      exact (fr (K + c) (Or.inr (Nat.le_trans hK (Nat.le_add_right K c))) (fun i hi => hi3 T (K + c) kb i hi)).trans
        (x0 c a b')
    have h13 : 3 * T + 1 <= R + 13 := Nat.le_trans hR (Nat.le_add_right R 13)
    have h23 : 3 * T + 1 <= R + 23 := Nat.le_trans hR (Nat.le_add_right R 23)
    have k13 : R + 13 < K := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl : 13 < 92) R) hK
    have k23 : R + 23 < K := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl : 23 < 92) R) hK
    obtain ⟨N2, y2, sr⟩ := Found.Pnp1634.simP_runD xs q (o T) S t u vr T wB Z E e0 k K (R + 13) (R + 23) a1 a2 Yc e1 Nn Pg ps hSim
      hok hS ht hu hSt hSu htu hv hSv htv huv (Nat.le_trans hR (Nat.le_trans (Nat.le_add_right R 92) hK)) huK hvK
      k13 k23 h13 h23 (uR 13 (Nat.le_of_ble_eq_true rfl)) (uR 23 (Nat.le_of_ble_eq_true rfl))
      (Found.Pnp1507.kb R 13 23 rfl) (vR 13 (Nat.le_of_ble_eq_true rfl)) (vR 23 (Nat.le_of_ble_eq_true rfl))
      m b W jv cfg y1 hlo hcnt hT1 hS1 ht1 hu1 hv1 rdy.w13 rdy.j23 h01
    cases sr with
    | inr F => exact ⟨N1 + N2, y2, Or.inr ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 F.1, Or.inr (Or.inl F.2)⟩⟩
    | inl SR =>
    obtain ⟨R2, s1, s2, s3, s4, s5, pcf⟩ := SR
    have hRj : forall j, j < 92 -> y2 (R + j) = y1 (R + j) := fun j hj =>
      s5 (R + j) (Nat.le_trans hR (Nat.le_add_right R j)) (uR j hj)
    have l92 : forall j, j <= 23 -> j < 92 := fun j hj => Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl)
    have O0 : OIC xs k R T m W W (P + 8 * W * T) psO psG jv (irunW m xs Pg b cfg).regs y2 0 y2 := by
      refine ⟨fun r' h => absurd h (Nat.not_lt_zero _), fun r' _ hr' => ⟨s1 r' hr', s2 r' hr'⟩, fun j hj => ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩
      · rw [hRj j (l92 j (Nat.le_trans hj (Nat.le_of_ble_eq_true rfl)))]; exact rdy.z j hj
      · rw [hRj 13 (Nat.le_of_ble_eq_true rfl)]; exact rdy.w13
      · rw [hRj 14 (Nat.le_of_ble_eq_true rfl)]; exact rdy.z14
      · rw [hRj 15 (Nat.le_of_ble_eq_true rfl)]; exact rdy.z15
      · rw [hRj 17 (Nat.le_of_ble_eq_true rfl)]; exact rdy.z17
      · rw [hRj 18 (Nat.le_of_ble_eq_true rfl)]; exact rdy.w18
      · rw [hRj 16 (Nat.le_of_ble_eq_true rfl), rdy.pos]
        show P + 8 * W * T = P + 8 * W * T + 0 * (2 * W); rw [Nat.zero_mul, Nat.add_zero]
      · rw [hRj 19 (Nat.le_of_ble_eq_true rfl)]; exact rdy.z19
      · rw [hRj 20 (Nat.le_of_ble_eq_true rfl)]; exact rdy.z20
      · rw [hRj 21 (Nat.le_of_ble_eq_true rfl)]; exact rdy.z21
      · rw [hRj 22 (Nat.le_of_ble_eq_true rfl)]; exact rdy.z22
      · rw [hRj 23 (Nat.le_of_ble_eq_true rfl)]; exact rdy.j23
    have Y24 : forall c, c < 68 -> y2 (R + 24 + c) = y1 (R + 24 + c) := fun c hc => by
      have e : R + 24 + c = R + (24 + c) := Nat.add_assoc R 24 c
      rw [e]; exact hRj (24 + c) (Nat.add_lt_add_left hc 24)
    have hB2 : forall i, B <= i -> i < B + 26 -> y2 i = [] := fun i h1 h2 => by
      have i92 : R + 92 <= i := Nat.le_trans hRB h1
      have h3i : 3 * T + 1 <= i := Nat.le_trans hR (Nat.le_trans (Nat.le_add_right R 92) i92)
      have iu : Nat.beq i u = false := by
        cases huB with
        | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v h1)
        | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le h2 v)
      rw [s5 i h3i iu, fr i (Or.inr i92) (fun r' hr' => hi3 T i h3i r' hr')]
      exact hBx i h1 h2
    obtain ⟨N3, y3, r3⟩ := Found.Pnp1635.out_allCoD xs q e1 D2 k R B T Nn m W W (P + 8 * W * T) s psO psG Q0 Q1 Cl jv
      (irunW m xs Pg b cfg).regs y2 hO hR hRB ((Y24 12 (Nat.le_of_ble_eq_true rfl)).trans rdy.v12)
      ((Y24 5 (Nat.le_of_ble_eq_true rfl)).trans rdy.v5) ((Y24 6 (Nat.le_of_ble_eq_true rfl)).trans rdy.v6) hB2
      y2 O0 T (Nat.le_refl T)
    have R12 := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
    cases r3 with
    | inr F =>
      obtain ⟨FR, r, hr, hb⟩ := F
      refine ⟨_, y3, Or.inr ⟨iruns_seq xs q _ N3 _ _ _ _ _ _ R12 FR, Or.inr (Or.inr ⟨r, hr, ?_⟩)⟩⟩
      cases hb with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr h.2
    | inl OR =>
      obtain ⟨R3, ⟨Q1, _, Qz, Q13, Q14, Q15, Q17, Q18, Q16, Q19, Q20, Q21, Q22, Q23, Q11⟩, CO⟩ := OR
      have V3 : forall c, c < 68 -> y3 (R + 24 + c) = y1 (R + 24 + c) := fun c hc => by
        have hb : 3 * T + 1 <= R + 24 + c := Nat.le_trans hR (Nat.le_trans (Nat.le_add_right R 24) (Nat.le_add_right _ c))
        rw [Q11 _ (fun j hj => nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hj
            (Nat.le_of_ble_eq_true rfl : 23 < 24)) R) (Nat.le_add_right _ c))) (fun r' hr' => hi3 T _ hb r' hr')]
        have e : R + 24 + c = R + (24 + c) := Nat.add_assoc R 24 c
        rw [e]; exact hRj (24 + c) (Nat.add_lt_add_left hc 24)
      have l68 : forall c, Nat.ble (c + 1) 63 = true -> c < 68 := fun c h =>
        Nat.lt_trans (Nat.le_of_ble_eq_true h) (Nat.le_of_ble_eq_true rfl)
      refine ⟨N1 + N2 + N3, y3, Or.inl ⟨iruns_seq xs q _ N3 _ _ _ _ _ _ R12 R3, rfl, pcf, Q1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [Q11 T (fun j _ => Found.Pnp1339.below R T j TR) (fun r' hr' => tlo T r' hr')]; exact s3
      · rw [Q11 u (fun j hj => hcd' _ _ (uR j (l92 j hj))) (fun r' hr' => hi3 T u hu r' hr')]; exact s4
      · exact {
          v5 := (V3 5 (Nat.le_of_ble_eq_true rfl)).trans rdy.v5
          v6 := (V3 6 (Nat.le_of_ble_eq_true rfl)).trans rdy.v6
          v12 := (V3 12 (Nat.le_of_ble_eq_true rfl)).trans rdy.v12
          lo := fun c a b' d e f => (V3 c (Nat.lt_trans (Nat.le_of_ble_eq_true b') (Nat.le_of_ble_eq_true rfl))).trans
            (rdy.lo c a b' d e f)
          mid := fun c a b' => (V3 c (l68 c b')).trans (rdy.mid c a b')
          g63 := (V3 63 (Nat.le_of_ble_eq_true rfl)).trans rdy.g63
          g64 := (V3 64 (Nat.le_of_ble_eq_true rfl)).trans rdy.g64
          g65 := (V3 65 (Nat.le_of_ble_eq_true rfl)).trans rdy.g65
          g66 := (V3 66 (Nat.le_of_ble_eq_true rfl)).trans rdy.g66
          g67 := (V3 67 (Nat.le_of_ble_eq_true rfl)).trans rdy.g67 }
      · exact ⟨Qz, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22⟩
      · exact Q23
      · exact CO
      · intro i hi h3 hiu
        have iR : forall j, j <= 23 -> Nat.beq i (R + j) = false := fun j hj => by
          cases hi with
          | inl v => exact nb_lt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R j))
          | inr v => exact nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (l92 j hj) R) v)
        rw [Q11 i iR (fun r' hr' => hi3 T i h3 r' hr'), s5 i h3 hiu]
        exact fr i hi (fun r' hr' => hi3 T i h3 r' hr')

end Found.Pnp1636

#print axioms Found.Pnp1636.blkO_runPoD
