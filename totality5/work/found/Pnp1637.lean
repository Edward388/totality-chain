/-
  T330 piece 1637. found/Pnp1637 -- one item check as a decision (route (a)-2, PNP_MAP note 91
  progress 279, completeness step D4): item_runP3oD is item_runP3o (Pnp1600) with the predecessor check
  of predchk_runD (Pnp1632), the start pc bound of le_runD (Pnp1633) and the block check of blkO_runPoD
  (Pnp1636), so its reject branch also says why: the predecessor increment or the start pc compare is
  false, or the start pc is beyond the program, or the record checks, the end pc compare, a pre-check or
  a readout check is false.

  item_runP3oD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1600
import found.Pnp1523
import found.Pnp1632
import found.Pnp1633
import found.Pnp1636
import found.Pnp1598

namespace Found.Pnp1637

set_option autoImplicit false

open Found.Pnp1600 (ItemAtP3o)

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (hcd' rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1304 (Ab Be mnL)
open Found.Pnp1305 (SOk nb_lt nb_gt)
open Found.Pnp1341 (below2)
open Found.Pnp1508 (SimPAt)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC OutAllC)
open Found.Pnp1363 (hi3)
open Found.Pnp1430 (decN fN)
open Found.Pnp1431 (RecsAt allA)
open Found.Pnp1432 (WReady)
open Found.Pnp1434 (OSt ItemHdAt item_hd)
open Found.Pnp1436 (PcLdAt pc_ld)
open Found.Pnp1437 (itemP)
open Found.Pnp1517 (PredChkAt predchk_run)
open Found.Pnp1522 (LeAt le_run)
open Found.Pnp1507 (ln ln' kb)


/-- One item with the start pc (and its bound) and the end pc checked. -/
theorem item_runP3oD (xs : List (List Bool)) (q : List IIns) (o k R M u a1 a2 a3 a4 e0 : Nat) (ob : Nat -> Nat)
    (T Nn S t wB E e1 D2 b : Nat) (vr Z ee K pa1 pa2 Yc : Nat) (ps : List Bool)
    (L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo : Nat) (psPd : List Bool) (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool) (Pg : List IIns) (cfg : Cfg)
    (B : Nat) (Q0 Q1 Cl : Nat -> List Bool)
    (he : ItemAtP3o q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg vr Z ee K pa1 pa2 Yc ps
      L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo psPd B Q0 Q1 Cl)
    (hok : forall n ins, inthI Pg n = some ins -> SOk T ins)
    (hR : 3 * T + 1 <= R) (hS : 3 * T + 1 <= S) (ht : 3 * T + 1 <= t) (hu : 3 * T + 1 <= u) (hMT : 3 * T + 1 <= M)
    (hSt : Nat.beq S t = false) (hSu : Nat.beq S u = false) (htu : Nat.beq t u = false)
    (hSM : Nat.beq S M = false) (htM : Nat.beq t M = false) (huM : Nat.beq u M = false)
    (hSR : S < R \/ R + 92 <= S) (htR : t < R \/ R + 92 <= t) (huR : u < R \/ R + 92 <= u) (hMR : M < R \/ R + 92 <= M)
    (hv : 3 * T + 1 <= vr) (hvR : vr < R \/ R + 92 <= vr) (hSv : Nat.beq S vr = false) (htv : Nat.beq t vr = false)
    (huv : Nat.beq u vr = false) (hvM : Nat.beq vr M = false) (hK : R + 92 <= K) (huK : u < K) (hvK : vr < K)
    (hMK : M < K) (hL0 : R + 92 <= L0) (huL : u < L0) (hLK : L0 + 11 <= K)
    (W m s Q : Nat) (jv0 : List Bool) (x : Nat -> List Bool)
    (os : OSt R W x Q) (wr : WReady R W s jv0 x) (xM : x M = onesL m)
    (hE : forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = [])
    (hT : x T = []) (hxS : x S = onesL b) (hxt : x t = []) (hxu : x u = []) (hxv : x vr = [])
    (x0 : forall c, 1 <= c -> c <= 11 -> x (K + c) = []) (xL : forall c, 1 <= c -> c <= 10 -> x (L0 + c) = [])
    (hreg : forall r, r < T -> cfg.regs r = decN xs k (itemP Q W + 8 * W * r) W (C0 r) (C1 r) (Ps r) (fN xs k Q W 0))
    (hpc : cfg.pc = binV (fN xs k (Q + 1 * W) W 0))
    (hRB : R + 92 <= B) (huB : u < B \/ B + 26 <= u) (hMB : M < B \/ B + 26 <= M)
    (hBx : forall i, B <= i -> i < B + 26 -> x i = []) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x (e1 + D2 * T) y /\ allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps K0 P1 P2 Hh T = true /\
        mnL (irunW m xs Pg b cfg).pc Pg.length = binV (rdL xs k (binV (rA ps (fN xs k Q W 0))) W []) /\
        binV (fN xs k Q W 0) = binV (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []) + 1 /\
        (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []).length = W /\
        cfg.pc = binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []))) W []) /\
        cfg.pc <= Pg.length /\
        (forall r, r < T -> okOC xs k (oC (itemP Q W + 8 * W * T) W r) W W (psO r) (psG r) (fN xs k Q W 0)
            ((irunW m xs Pg b cfg).regs r) = true /\ y r = [] /\ y (Ab T r) = [] /\ y (Be T r) = []) /\
        y T = [] /\ y u = [] /\ WReady R W s (fN xs k Q W 0) y /\ OSt R W y (oC (itemP Q W + 8 * W * T) W T) /\
        y (R + 23) = fN xs k Q W 0 /\
        (forall r, r < T -> Found.Pnp1596.coRd xs k s W W (itemP Q W + 8 * W * T) Q0 Q1 Cl (fN xs k Q W 0) r = true) /\
        forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> y i = x i) \/
      (IRuns xs q N o x Nn y /\ ((Found.Pnp1371.incB (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []) (fN xs k Q W 0) = false \/ (Found.Pnp1371.incB (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []) (fN xs k Q W 0) = true /\ Found.Pnp1353.eqB (onesL (binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []))) W []))) (onesL (binV (fN xs k (Q + 1 * W) W 0))) = false)) \/
        Pg.length < binV (fN xs k (Q + 1 * W) W 0) \/
        (allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps K0 P1 P2 Hh T = false \/ Found.Pnp1353.eqB (onesL (binV (rdL xs k (binV (rA ps (fN xs k Q W 0))) W []))) (onesL (mnL (irunW m xs Pg b cfg).pc Pg.length)) = false \/
          Exists fun r => r < T /\ (Found.Pnp1596.coRd xs k s W W ((itemP Q W) + 8 * W * T) Q0 Q1 Cl (fN xs k Q W 0) r = false \/ okOC xs k (oC ((itemP Q W) + 8 * W * T) W r) W W (psO r) (psG r) (fN xs k Q W 0) ((irunW m xs Pg b cfg).regs r) = false)))) := by
  obtain ⟨N1, y1, R1, rd1, k1, kM⟩ := item_hd xs q o k R M a1 a2 a3 a4 e0 he.hd hMR W m s Q jv0 x os wr xM
  have u1 : y1 u = [] := (k1 u huR huM).trans hxu
  obtain ⟨N2a, y2a, R2a, rd2a, pua, k2a⟩ := pc_ld xs q e0 k R u pd0 he.pc huR W m s (Q + 1 * W) (fN xs k Q W 0) y1 rd1 u1
  have F'a : forall i, (i < R \/ R + 92 <= i) -> Nat.beq i u = false -> y2a i = x i := fun i hi b => by
    rw [k2a i hi b]
    cases hm : Nat.beq i M with
    | false => exact k1 i hi hm
    | true => rw [Found.Pnp115.beq_eq i M hm]; exact kM
  obtain ⟨Np, y2b, rp⟩ := Found.Pnp1632.predchk_runD xs q pd0 po1 k K L0 (R + 13) (R + 23) u qa1 qa2 qY1 qY2 qY3 lo Nn ps psPd he.pr
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl : 13 < 92) R) hL0)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl : 23 < 92) R) hL0) huL hLK W (fN xs k Q W 0)
    (onesL (binV (fN xs k (Q + 1 * W) W 0))) y2a rd2a.w13 rd2a.j23 pua
    (fun c a b' => (F'a (L0 + c) (Or.inr (Nat.le_trans hL0 (Nat.le_add_right L0 c))) (Found.Pnp1507.ln' u L0 c huL)).trans
      (xL c a b'))
    (fun c a b' => (F'a (K + c) (Or.inr (Nat.le_trans hK (Nat.le_add_right K c))) (Found.Pnp1507.ln' u K c huK)).trans
      (x0 c a b'))
  cases rp with
  | inr Fp => exact ⟨_, y2b, Or.inr ⟨iruns_seq xs q _ Np _ _ _ _ _ _ (iruns_seq xs q N1 N2a _ _ _ _ _ _ R1 R2a) Fp.1, Or.inl Fp.2⟩⟩
  | inl OKp =>
  obtain ⟨Rp, pj, pl, pU, pfr⟩ := OKp
  have R12a := iruns_seq xs q _ Np _ _ _ _ _ _ (iruns_seq xs q N1 N2a _ _ _ _ _ _ R1 R2a) Rp
  obtain ⟨Nl, y2, rl⟩ := Found.Pnp1633.le_runD xs q lo u (L0 + 1) (L0 + 2) Pg.length (ob 0) Nn he.le (ln u L0 2 huL) (kb L0 1 2 rfl)
    (ln u L0 1 huL) (ln' u L0 1 huL) (ln' u L0 2 huL) (binV (fN xs k (Q + 1 * W) W 0)) y2b ((pfr u).trans pua)
    ((pfr _).trans ((F'a (L0 + 1) (Or.inr (Nat.le_trans hL0 (Nat.le_add_right L0 1))) (ln' u L0 1 huL)).trans
      (xL 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl))))
    ((pfr _).trans ((F'a (L0 + 2) (Or.inr (Nat.le_trans hL0 (Nat.le_add_right L0 2))) (ln' u L0 2 huL)).trans
      (xL 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  cases rl with
  | inr Fl => exact ⟨_, y2, Or.inr ⟨iruns_seq xs q _ Nl _ _ _ _ _ _ R12a Fl.1, Or.inr (Or.inl Fl.2)⟩⟩
  | inl OKl =>
  obtain ⟨Rl, ple, lfr⟩ := OKl
  have rd2 := Found.Pnp1443.rd_tr R W m s _ _ y2a y2 (fun c _ => (lfr (R + c)).trans (pfr (R + c))) rd2a
  have pu : y2 u = onesL (binV (fN xs k (Q + 1 * W) W 0)) := (lfr u).trans ((pfr u).trans pua)
  have F' : forall i, (i < R \/ R + 92 <= i) -> Nat.beq i u = false -> y2 i = x i := fun i hi b => (lfr i).trans ((pfr i).trans (F'a i hi b))
  have R2 := iruns_seq xs q N2a _ _ _ _ _ _ _ R2a (iruns_seq xs q Np Nl _ _ _ _ _ _ Rp Rl)
  have F : forall i, (i < R \/ R + 92 <= i) -> Nat.beq i M = false -> Nat.beq i u = false -> y2 i = x i :=
    fun i hi _ b => F' i hi b
  have T3 : T < 3 * T + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right T (T + T)) (Nat.le_of_eq (by lib_nat)))
  have hE2 : forall i, i < T -> y2 i = [] /\ y2 (Ab T i) = [] /\ y2 (Be T i) = [] := fun i hi => by
    obtain ⟨a, b, c⟩ := below2 T R i hi hR
    obtain ⟨m1, m2, m3⟩ := hi3 T M hMT i hi
    obtain ⟨u1', u2, u3⟩ := hi3 T u hu i hi
    exact ⟨(F i (Or.inl a) (hcd' _ _ m1) (hcd' _ _ u1')).trans (hE i hi).1,
      (F _ (Or.inl b) (hcd' _ _ m2) (hcd' _ _ u2)).trans (hE i hi).2.1,
      (F _ (Or.inl c) (hcd' _ _ m3) (hcd' _ _ u3)).trans (hE i hi).2.2⟩
  have hT2 : y2 T = [] := (F T (Or.inl (Nat.lt_of_lt_of_le T3 hR)) (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hMT))
    (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hu))).trans hT
  have hS2 : y2 S = onesL b := (F S hSR hSM hSu).trans hxS
  have ht2 : y2 t = [] := (F t htR htM htu).trans hxt
  have hu2 : y2 u = onesL cfg.pc := by rw [hpc]; exact pu
  have hv2 : y2 vr = [] := (F vr hvR hvM (hcd' _ _ huv)).trans hxv
  have h02 : forall c, 1 <= c -> c <= 11 -> y2 (K + c) = [] := fun c a b' =>
    (F (K + c) (Or.inr (Nat.le_trans hK (Nat.le_add_right K c))) (Found.Pnp1507.ln' M K c hMK)
      (Found.Pnp1507.ln' u K c huK)).trans (x0 c a b')
  have hB2 : forall i, B <= i -> i < B + 26 -> y2 i = [] := fun i h1 h2 => by
    have i92 : R + 92 <= i := Nat.le_trans hRB h1
    have iu : Nat.beq i u = false := by
      cases huB with
      | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v h1)
      | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le h2 v)
    have iM : Nat.beq i M = false := by
      cases hMB with
      | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v h1)
      | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le h2 v)
    exact (F i (Or.inr i92) iM iu).trans (hBx i h1 h2)
  obtain ⟨N3, y3, r3⟩ := Found.Pnp1636.blkO_runPoD xs q ob D2 k R T Nn m s W (itemP Q W) S t u wB E e1 b vr Z ee K pa1 pa2 Yc ps
    C0 C1 Ps K0 P1 P2 Hh psO psG
    (fN xs k Q W 0) Pg cfg he.rc he.sm B Q0 Q1 Cl he.ou hRB huB hok hR hS ht hu hSt hSu htu hSR htR huR hv hvR hSv htv huv hK huK hvK
    y2 rd2 hE2 hreg hT2 hS2 ht2 hu2 hv2 h02 hB2
  have R12 := iruns_seq xs q N1 _ _ _ _ _ _ _ R1 R2
  cases r3 with
  | inr F' => exact ⟨_, y3, Or.inr ⟨iruns_seq xs q _ N3 _ _ _ _ _ _ R12 F'.1, Or.inr (Or.inr F'.2)⟩⟩
  | inl OK =>
    obtain ⟨R3, A, pcf, B', C, D, E', G, H, CO, I⟩ := OK
    exact ⟨_, y3, Or.inl ⟨iruns_seq xs q _ N3 _ _ _ _ _ _ R12 R3, A, pcf, pj, pl, hpc.trans (Found.Pnp1502.onesL_inj _ _ pU), (by rw [hpc]; exact ple), B', C, D, E', G, H, CO,
      fun i hi h3 hiu => (I i hi h3 hiu).trans (F' i hi hiu)⟩⟩

end Found.Pnp1637

#print axioms Found.Pnp1637.item_runP3oD
