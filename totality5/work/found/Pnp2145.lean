/-
  T330 piece 2145. found/Pnp2145 -- the outer cone loop (route (a)-2, concrete checker H10 step (v), part
  (E6) F5 (d)). ConeAt is the look-ahead scan loop (Pnp2141) over the M numbers of the test name with the
  outer body of Pnp2144. cone_scan: the run ends at E exactly when upM (prP K (Cof ...)) J j holds of the list
  decNs2 reads (J the claimed set test, j the branch number in register Jr), at Out otherwise, changing only
  the loop registers pp, C, X0, t0, with the length bounds of scanTL_run. up_lt: upM is allLT of the outer
  test.

  NotIn, up_lt, cone_scan.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2144

namespace Found.Pnp2145

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1287 (prP)
open Found.Pnp1471 (Cof)
open Found.Pnp1466 (jAny)
open Found.Pnp1777 (jOff)
open Found.Pnp2107 (memB anyB)
open Found.Pnp2114 (Pos)
open Found.Pnp2115 (decNs2)
open Found.Pnp2123 (tB)
open Found.Pnp2131 (upM)
open Found.Pnp2132 (ScanAt Off4)
open Found.Pnp2134 (JTDis)
open Found.Pnp2137 (CDis)
open Found.Pnp2140 (allT allLT allT_eq)
open Found.Pnp2141 (scanTL_run)
open Found.Pnp2144 (HOut OBAt obB ob_run)

/-- Register R is none of the four loop registers. -/
def NotIn (pp C X t R : Nat) : Prop :=
  Nat.beq R pp = false /\ Nat.beq R C = false /\ Nat.beq R X = false /\ Nat.beq R t = false

theorem up_lt (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) : forall l : List Nat,
    upM pr J j l = allLT (fun n rest => Nat.beq n j || (!(J n) && anyB (fun v => !(J v) && memB n (pr v)) rest)) l
  | [] => rfl
  | v :: l => by
    show ((Nat.beq v j || (!(J v) && anyB (fun w => !(J w) && memB v (pr w)) l)) && upM pr J j l) = _
    rw [up_lt pr J j l]
    rfl

theorem cone_scan (xs : List (List Bool)) (q : List IIns) (o k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K t0 oB oC E Out : Nat)
    (a : Nat -> Nat -> Nat) (Wps : Nat -> List Bool)
    (hs : ScanAt q o k2 C pp X0 t0 oB oC E) (hob : OBAt q oB k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K oC Out a Wps)
    (hpt : Nat.beq pp t0 = false) (hXp : Nat.beq X0 pp = false) (hXt : Nat.beq X0 t0 = false)
    (hpX : Nat.beq pp X0 = false) (htX : Nat.beq t0 X0 = false) (hCp : Nat.beq C pp = false) (hCX : Nat.beq C X0 = false)
    (hCt : Nat.beq C t0 = false) (hpC : Nat.beq pp C = false) (htC : Nat.beq t0 C = false)
    (dj0 : JTDis G Sw D X0 Cc Z Pt Nj) (dj1 : JTDis G Sw D (H + 3) Cc Z Pt Nj) (dp : CDis G S (H + 3) X0 D P T)
    (ho : HOut H G Z D Cc P T Sw S Nj Pt X0) (gZ : forall j, 1 <= j -> j <= 4 -> Nat.beq Z (G + j) = false)
    (ZV : Nat.beq Z (H + 3) = false) (gJ : forall j, 1 <= j -> j <= 4 -> Nat.beq Jr (G + j) = false) (XJ : Nat.beq X0 Jr = false)
    (hp : forall j, 1 <= j -> j <= 4 -> Nat.beq pp (H + j) = false)
    (hc : forall j, 1 <= j -> j <= 4 -> Nat.beq C (H + j) = false)
    (nZ : NotIn pp C X0 t0 Z) (nD : NotIn pp C X0 t0 D) (nCc : NotIn pp C X0 t0 Cc) (nP : NotIn pp C X0 t0 P)
    (nT : NotIn pp C X0 t0 T) (nSw : NotIn pp C X0 t0 Sw) (nS : NotIn pp C X0 t0 S) (nNj : NotIn pp C X0 t0 Nj)
    (nPt : NotIn pp C X0 t0 Pt) (nJr : NotIn pp C X0 t0 Jr)
    (nG : forall j, 1 <= j -> j <= 4 -> NotIn pp C X0 t0 (G + j)) (nH : forall j, 1 <= j -> j <= 4 -> NotIn pp C X0 t0 (H + j))
    (Pv W nJ Lp B LJ L M : Nat) (hL : forall r e, (Wps (2 * r + e)).length <= L) (z lp : List Bool) (x : Nat -> List Bool)
    (hZ : x Z = []) (hD : x D = []) (hC : x Cc = []) (hP0 : x P = []) (hT0 : x T = [])
    (g1 : x (G + 1) = []) (g2 : x (G + 2) = []) (g3 : x (G + 3) = []) (g4 : x (G + 4) = [])
    (x1 : x (H + 1) = []) (x2 : x (H + 2) = []) (x3 : x (H + 3) = []) (x4 : x (H + 4) = [])
    (hSw : x Sw = onesL W) (hS : x S = onesL W) (hN : x Nj = onesL nJ) (hPt : binV (x Pt) = Pv)
    (hLp : (x Pt).length + nJ * W <= Lp) (hLJ : (x Jr).length <= LJ)
    (hpp : x pp = lp) (hP : Pos xs k2 (binV lp) z) (hB : lp.length + z.length <= B) (hCM : x C = onesL M)
    (hX0 : x X0 = []) (ht0 : x t0 = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x
      (tB (upM (prP K (Cof xs k W W Wps)) (jOff (jAny xs k Pv W nJ)) (binV (x Jr)) (decNs2 M z).1) E Out) y /\
      Off4 pp C X0 t0 x y /\ y t0 = [] /\ (y pp).length <= B /\ (y X0).length <= B /\ (y C).length <= M /\
      N <= M * (1 + (B + 1) * (12 * B + 30) + obB B LJ W Lp nJ L K M + (B + 1)) + 1 := by
  let J : Nat -> Bool := jOff (jAny xs k Pv W nJ)
  let pr : Nat -> List Nat := prP K (Cof xs k W W Wps)
  let hO : Nat -> List Nat -> Bool := fun n rest => Nat.beq n (binV (x Jr)) || (!(J n) && anyB (fun v => !(J v) && memB n (pr v)) rest)
  let Inv : (Nat -> List Bool) -> Prop := fun y => forall i, Nat.beq i pp = false -> Nat.beq i C = false ->
    Nat.beq i X0 = false -> Nat.beq i t0 = false -> y i = x i
  have hI : forall u v : Nat -> List Bool, Inv u -> Off4 pp C X0 t0 u v -> Inv v :=
    fun u v hu hv i a b c d => (hv i a b c d).trans (hu i a b c d)
  have fr : forall (y : Nat -> List Bool) (R : Nat), Inv y -> NotIn pp C X0 t0 R -> y R = x R :=
    fun y R hy hR => hy R hR.1 hR.2.1 hR.2.2.1 hR.2.2.2
  have hb : forall (y : Nat -> List Bool) (M' : Nat) (z' lp' : List Bool), Inv y -> y t0 = [] -> y C = onesL M' -> y pp = lp' ->
      Pos xs k2 (binV lp') z' -> lp'.length + z'.length <= B -> (y X0).length <= B -> M' <= M ->
      Exists fun N => Exists fun y' => N <= obB B LJ W Lp nJ L K M /\
        IRuns xs q N oB y (tB ((fun n M'' z'' => hO n (decNs2 M'' z'').1) (binV (y X0)) M' z') oC Out) y' /\
        forall i, y' i = y i := by
    intro y M' z' lp' iy _ yC yp yP yB yX yM
    have r := ob_run xs q oB k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K oC Out a Wps hob dj0 dj1 dp ho gZ ZV gJ XJ hp hc hpC
      Pv W nJ Lp B LJ L M M' hL z' lp' y (by rw [fr y Z iy nZ]; exact hZ) (by rw [fr y D iy nD]; exact hD)
      (by rw [fr y Cc iy nCc]; exact hC) (by rw [fr y P iy nP]; exact hP0) (by rw [fr y T iy nT]; exact hT0)
      (by rw [fr y _ iy (nG 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl))]; exact g1)
      (by rw [fr y _ iy (nG 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))]; exact g2)
      (by rw [fr y _ iy (nG 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))]; exact g3)
      (by rw [fr y _ iy (nG 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4))]; exact g4)
      (by rw [fr y _ iy (nH 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl))]; exact x1)
      (by rw [fr y _ iy (nH 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))]; exact x2)
      (by rw [fr y _ iy (nH 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))]; exact x3)
      (by rw [fr y _ iy (nH 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4))]; exact x4)
      (by rw [fr y Sw iy nSw]; exact hSw) (by rw [fr y S iy nS]; exact hS) (by rw [fr y Nj iy nNj]; exact hN)
      (by rw [fr y Pt iy nPt]; exact hPt) (by rw [fr y Pt iy nPt]; exact hLp) yX (by rw [fr y Jr iy nJr]; exact hLJ)
      yp yP yB yC yM
    rw [fr y Jr iy nJr] at r
    exact r
  obtain ⟨N, y, R, f, t, lp1, lX1, lC1, b⟩ := scanTL_run (xs := xs) (q := q) (o := o) (k2 := k2) (C := C) (pp := pp) (X := X0)
    (t := t0) (oB := oB) (oC := oC) (E := E) (Out := Out) hs hpt hXp hXt hpX htX hCp hCX hCt hpC htC Inv
    (fun n M'' z'' => hO n (decNs2 M'' z'').1) (obB B LJ W Lp nJ L K M) B M hI hb M z x lp (Nat.le_refl M) hCM hpp hP hB hX0 ht0
    (fun _ _ _ _ _ => rfl)
  rw [allT_eq hO M z] at R
  have e : upM pr J (binV (x Jr)) (decNs2 M z).1 = allLT hO (decNs2 M z).1 := up_lt pr J (binV (x Jr)) (decNs2 M z).1
  refine ⟨N, y, ?_, f, t, lp1, lX1, lC1, b⟩
  show IRuns xs q N o x (tB (upM pr J (binV (x Jr)) (decNs2 M z).1) E Out) y
  rw [e]
  exact R

end Found.Pnp2145

#print axioms Found.Pnp2145.up_lt
#print axioms Found.Pnp2145.cone_scan
