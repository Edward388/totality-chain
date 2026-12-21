/-
  T330 piece 2147. found/Pnp2147 -- the whole cone test (route (a)-2, concrete checker H10 step (v), part
  (E6) F5 (d)). The body of the outer loop now runs the up-closure body of Pnp2144 and, when it holds, the
  order test of Pnp2146; the look-ahead scan loop (Pnp2141) over the numbers of the test name then computes
  the conjunction over all numbers. lt_and splits a look-ahead conjunction of a conjunction, inc_lt writes
  incB as one, and with up_lt and cone_eq (Pnp2131) cone_full: the run ends at E exactly when coneB of the
  predecessor lists, the claimed set test and the branch number holds of the list decNs2 reads, at Out
  otherwise, changing only the four loop registers, within the stated step bound.

  lt_and, inc_lt, cone_full.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2146

namespace Found.Pnp2147

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1287 (prP)
open Found.Pnp1471 (Cof)
open Found.Pnp1466 (jAny)
open Found.Pnp1777 (jOff)
open Found.Pnp2107 (memB anyB allLt incB coneB)
open Found.Pnp2114 (Pos)
open Found.Pnp2115 (decNs2)
open Found.Pnp2123 (tB)
open Found.Pnp2131 (upM incC inc_eq cone_eq)
open Found.Pnp2132 (ScanAt Off4)
open Found.Pnp2134 (JTDis)
open Found.Pnp2137 (CDis)
open Found.Pnp2140 (allT allLT allT_eq)
open Found.Pnp2141 (scanTL_run)
open Found.Pnp2142 (anyBd)
open Found.Pnp2144 (HOut OBAt obB ob_run anyBd_mono)
open Found.Pnp2145 (NotIn up_lt)
open Found.Pnp2146 (IncAt inc_run)

theorem and_4 (a b c d : Bool) : ((a && b) && (c && d)) = ((a && c) && (b && d)) := by
  cases a with
  | false => rfl
  | true => cases b with
    | false => cases c with
      | false => rfl
      | true => rfl
    | true => rfl

theorem lt_and (f g : Nat -> List Nat -> Bool) : forall l : List Nat,
    allLT (fun n r => f n r && g n r) l = (allLT f l && allLT g l)
  | [] => rfl
  | v :: l => by
    show ((f v l && g v l) && allLT (fun n r => f n r && g n r) l) = ((f v l && allLT f l) && (g v l && allLT g l))
    rw [lt_and f g l, and_4]

theorem inc_lt : forall l : List Nat, incB l = allLT (fun n r => allLt n r) l
  | [] => rfl
  | v :: l => by
    show (allLt v l && incB l) = (allLt v l && allLT (fun n r => allLt n r) l)
    rw [inc_lt l]

theorem cone_full (xs : List (List Bool)) (q : List IIns) (o k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K t0 oB oC E Out : Nat)
    (a : Nat -> Nat -> Nat) (Wps : Nat -> List Bool)
    (hs : ScanAt q o k2 C pp X0 t0 oB oC E) (iS b1 b2 bB bC bE bO c1 c2 d1 d2 : Nat) (hob : OBAt q oB k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K iS Out a Wps)
    (hin : IncAt q iS k2 pp C H X0 G oC Out b1 b2 bB bC bE bO c1 c2 d1 d2)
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
      (tB (coneB (prP K (Cof xs k W W Wps)) (jOff (jAny xs k Pv W nJ)) (binV (x Jr)) (decNs2 M z).1) E Out) y /\
      Off4 pp C X0 t0 x y /\ y t0 = [] /\ (y pp).length <= B /\ (y X0).length <= B /\ (y C).length <= M /\
      N <= M * (1 + (B + 1) * (12 * B + 30) + (obB B LJ W Lp nJ L K M + anyBd B M (18 * B + 6)) + (B + 1)) + 1 := by
  let J : Nat -> Bool := jOff (jAny xs k Pv W nJ)
  let pr : Nat -> List Nat := prP K (Cof xs k W W Wps)
  let hU : Nat -> List Nat -> Bool := fun n rest => Nat.beq n (binV (x Jr)) || (!(J n) && anyB (fun v => !(J v) && memB n (pr v)) rest)
  let hO : Nat -> List Nat -> Bool := fun n rest => hU n rest && allLt n rest
  let Inv : (Nat -> List Bool) -> Prop := fun y => forall i, Nat.beq i pp = false -> Nat.beq i C = false ->
    Nat.beq i X0 = false -> Nat.beq i t0 = false -> y i = x i
  have hI : forall u v : Nat -> List Bool, Inv u -> Off4 pp C X0 t0 u v -> Inv v :=
    fun u v hu hv i a b c d => (hv i a b c d).trans (hu i a b c d)
  have fr : forall (y : Nat -> List Bool) (R : Nat), Inv y -> NotIn pp C X0 t0 R -> y R = x R :=
    fun y R hy hR => hy R hR.1 hR.2.1 hR.2.2.1 hR.2.2.2
  have hb : forall (y : Nat -> List Bool) (M' : Nat) (z' lp' : List Bool), Inv y -> y t0 = [] -> y C = onesL M' -> y pp = lp' ->
      Pos xs k2 (binV lp') z' -> lp'.length + z'.length <= B -> (y X0).length <= B -> M' <= M ->
      Exists fun N => Exists fun y' => N <= obB B LJ W Lp nJ L K M + anyBd B M (18 * B + 6) /\
        IRuns xs q N oB y (tB ((fun n M'' z'' => hO n (decNs2 M'' z'').1) (binV (y X0)) M' z') oC Out) y' /\
        forall i, y' i = y i := by
    intro y M' z' lp' iy _ yC yp yP yB yX yM
    have r := ob_run xs q oB k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K iS Out a Wps hob dj0 dj1 dp ho gZ ZV gJ XJ hp hc hpC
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
    obtain ⟨N1, y1, k1, R1, e1⟩ := r
    have eA : (Nat.beq (binV (y X0)) (binV (x Jr)) || (!(J (binV (y X0))) &&
        anyB (fun v => !(J v) && memB (binV (y X0)) (pr v)) (decNs2 M' z').1)) = hU (binV (y X0)) (decNs2 M' z').1 := rfl
    rw [eA] at R1
    show Exists fun N => Exists fun y' => N <= obB B LJ W Lp nJ L K M + anyBd B M (18 * B + 6) /\
      IRuns xs q N oB y (tB (hU (binV (y X0)) (decNs2 M' z').1 && allLt (binV (y X0)) (decNs2 M' z').1) oC Out) y' /\
      forall i, y' i = y i
    cases cU : hU (binV (y X0)) (decNs2 M' z').1 with
    | false =>
      rw [cU] at R1
      exact ⟨N1, y1, Nat.le_trans k1 (Nat.le_add_right _ _), R1, e1⟩
    | true =>
      rw [cU] at R1
      have f1 : forall R, NotIn pp C X0 t0 R -> y1 R = x R := fun R hR => by rw [e1 R]; exact fr y R iy hR
      obtain ⟨N2, y2, k2b, R2, e2⟩ := inc_run xs q iS k2 pp C H X0 G oC Out b1 b2 bB bC bE bO c1 c2 d1 d2 hin hp hc hpC ho.x0
        dj0.j.gX ho.g B M' z' lp' y1
        (by rw [f1 _ (nG 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl))]; exact g1)
        (by rw [f1 _ (nG 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))]; exact g2)
        (by rw [f1 _ (nG 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4))]; exact g4)
        (by rw [f1 _ (nH 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl))]; exact x1)
        (by rw [f1 _ (nH 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))]; exact x2)
        (by rw [f1 _ (nH 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))]; exact x3)
        (by rw [f1 _ (nH 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4))]; exact x4)
        (by rw [e1]; exact yX) (by rw [e1]; exact yp) yP yB (by rw [e1]; exact yC)
      rw [e1 X0] at R2
      refine ⟨N1 + N2, y2, Nat.add_le_add k1 (Nat.le_trans k2b (anyBd_mono B M' M _ yM)), ?_, fun i => by rw [e2 i, e1 i]⟩
      exact iruns_seq xs q N1 N2 oB iS (tB (allLt (binV (y X0)) (decNs2 M' z').1) oC Out) y y1 y2 R1 R2
  obtain ⟨N, y, R, f, t, lp1, lX1, lC1, b⟩ := scanTL_run (xs := xs) (q := q) (o := o) (k2 := k2) (C := C) (pp := pp) (X := X0)
    (t := t0) (oB := oB) (oC := oC) (E := E) (Out := Out) hs hpt hXp hXt hpX htX hCp hCX hCt hpC htC Inv
    (fun n M'' z'' => hO n (decNs2 M'' z'').1) (obB B LJ W Lp nJ L K M + anyBd B M (18 * B + 6)) B M hI hb M z x lp (Nat.le_refl M) hCM hpp hP hB hX0 ht0
    (fun _ _ _ _ _ => rfl)
  rw [allT_eq hO M z] at R
  have e : coneB pr J (binV (x Jr)) (decNs2 M z).1 = allLT hO (decNs2 M z).1 := by
    rw [cone_eq]
    show (upM pr J (binV (x Jr)) (decNs2 M z).1 && incC (decNs2 M z).1) = _
    rw [up_lt pr J (binV (x Jr)) (decNs2 M z).1, <- inc_eq, inc_lt, lt_and]
  refine ⟨N, y, ?_, f, t, lp1, lX1, lC1, b⟩
  show IRuns xs q N o x (tB (coneB pr J (binV (x Jr)) (decNs2 M z).1) E Out) y
  rw [e]
  exact R

end Found.Pnp2147

#print axioms Found.Pnp2147.and_4
#print axioms Found.Pnp2147.lt_and
#print axioms Found.Pnp2147.inc_lt
#print axioms Found.Pnp2147.cone_full
