/-
  T330 piece 1602. found/Pnp1602 -- check (C2) with the readout pre-checks (route (a)-2, PNP_MAP note 91
  progress 242): c2_runo is c2_run of Pnp1557 with the strict item run with pre-checks item_runSo
  (Pnp1601) in place of item_runS. Its facts on the end state of the item run have one more conjunct:
  coRd (Pnp1596) of every readout record of the goal block holds.

  c2_runo.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1601
import found.Pnp1556

namespace Found.Pnp1602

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
open Found.Pnp1498 (okOS)
open Found.Pnp1362 (oC)
open Found.Pnp1530 (OutAllCS)
open Found.Pnp1363 (hi3)
open Found.Pnp1430 (decN fN)
open Found.Pnp1431 (RecsAt allA)
open Found.Pnp1432 (WReady)
open Found.Pnp1434 (OSt ItemHdAt item_hd)
open Found.Pnp1531 (blkO_runS)
open Found.Pnp1436 (PcLdAt pc_ld)
open Found.Pnp1437 (itemP)
open Found.Pnp1517 (PredChkAt predchk_run)
open Found.Pnp1522 (LeAt le_run)
open Found.Pnp1507 (ln ln' kb)
open Found.Pnp1532 (ItemAtS)

/-- The goal block check: the item run, then the skeleton entry check. -/
theorem c2_runo (xs : List (List Bool)) (q : List IIns) (o k R M u a1 a2 a3 a4 e0 : Nat) (ob : Nat -> Nat)
    (T Nn S t wB E e1 D2 b : Nat) (vr Z ee K pa1 pa2 Yc : Nat) (ps : List Bool)
    (L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo : Nat) (psPd : List Bool) (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool) (Pg : List IIns) (cfg : Cfg)
    (B : Nat) (Q0 Q1 Cl : Nat -> List Bool)
    (he : Found.Pnp1601.ItemAtSo q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg vr Z ee K pa1 pa2 Yc ps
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
    (hBx : forall i, B <= i -> i < B + 26 -> x i = [])
    (DS : Nat) (psS0 psS1 psS2 psS3 : Nat -> List Bool) (KS : Nat)
    (heS : Found.Pnp1543.SkAllAt q (e1 + D2 * T) DS k (R + 24) Nn KS psS0 psS1 psS2 psS3) :
    Exists fun N => Exists fun z =>
      (Exists fun y => (allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps K0 P1 P2 Hh T = true /\
        mnL (irunW m xs Pg b cfg).pc Pg.length = binV (rdL xs k (binV (rA ps (fN xs k Q W 0))) W []) /\
        binV (fN xs k Q W 0) = binV (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []) + 1 /\
        (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []).length = W /\
        cfg.pc = binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []))) W []) /\
        cfg.pc <= Pg.length /\
        (forall r, r < T -> okOS xs k (oC (itemP Q W + 8 * W * T) W r) W W (psO r) (psG r) (fN xs k Q W 0)
            ((irunW m xs Pg b cfg).regs r) = true /\ y r = [] /\ y (Ab T r) = [] /\ y (Be T r) = []) /\
        y T = [] /\ y u = [] /\ WReady R W s (fN xs k Q W 0) y /\ OSt R W y (oC (itemP Q W + 8 * W * T) W T) /\
        y (R + 23) = fN xs k Q W 0 /\
        (forall r, r < T -> Found.Pnp1596.coRd xs k s W W (itemP Q W + 8 * W * T) Q0 Q1 Cl (fN xs k Q W 0) r = true) /\
        forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> y i = x i) /\ IRuns xs q N o x (e1 + D2 * T + DS * KS) z /\
        (forall r, r < KS -> Found.Pnp1543.SkEq xs k s W (psS0 r) (psS1 r) (psS2 r) (psS3 r) (fN xs k Q W 0)) /\
        WReady R W s (fN xs k Q W 0) z /\ forall i, i < R + 24 \/ R + 24 + 23 <= i -> z i = y i) \/
      IRuns xs q N o x Nn z :=
  Found.Pnp1556.c2_tailQ xs q o (e1 + D2 * T) DS k R Nn KS s W psS0 psS1 psS2 psS3 (fN xs k Q W 0) heS x
    (fun y => allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps K0 P1 P2 Hh T = true /\
        mnL (irunW m xs Pg b cfg).pc Pg.length = binV (rdL xs k (binV (rA ps (fN xs k Q W 0))) W []) /\
        binV (fN xs k Q W 0) = binV (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []) + 1 /\
        (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []).length = W /\
        cfg.pc = binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []))) W []) /\
        cfg.pc <= Pg.length /\
        (forall r, r < T -> okOS xs k (oC (itemP Q W + 8 * W * T) W r) W W (psO r) (psG r) (fN xs k Q W 0)
            ((irunW m xs Pg b cfg).regs r) = true /\ y r = [] /\ y (Ab T r) = [] /\ y (Be T r) = []) /\
        y T = [] /\ y u = [] /\ WReady R W s (fN xs k Q W 0) y /\ OSt R W y (oC (itemP Q W + 8 * W * T) W T) /\
        y (R + 23) = fN xs k Q W 0 /\
        (forall r, r < T -> Found.Pnp1596.coRd xs k s W W (itemP Q W + 8 * W * T) Q0 Q1 Cl (fN xs k Q W 0) r = true) /\
        forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> y i = x i)
    (fun _ h => h.2.2.2.2.2.2.2.2.2.1)
    (Found.Pnp1601.item_runSo xs q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b vr Z ee K pa1 pa2 Yc ps L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo psPd C0 C1 Ps K0 P1 P2 Hh psO psG Pg cfg B Q0 Q1 Cl he hok hR hS ht hu hMT hSt hSu htu hSM htM huM hSR htR huR hMR hv hvR hSv htv huv hvM hK huK hvK hMK hL0 huL hLK W m s Q jv0 x os wr xM hE hT hxS hxt hxu hxv x0 xL hreg hpc hRB huB hMB hBx)

end Found.Pnp1602

#print axioms Found.Pnp1602.c2_runo
