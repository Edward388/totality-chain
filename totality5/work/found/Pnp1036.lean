/-
  T330 piece 1036. found/Pnp1036 -- the pc field test within a step bound (route (a)-2, route R1,
  the time count (viii): the field loop of Pnp945 with every INC of the position bounded by c; a
  position below pow2 J has at most J ones, so c = 6 J + 9 works (Pnp1030); the loop over d ones
  and r zeros takes at most (d + r + 1) (c + 3) steps).

  lead_le1: lead l <= ones l + 1. inc_cost: 6 lead l + 3 <= 6 J + 9 when binV l < pow2 J.
  zeros_okB, ones_okB, zeros_badB, fld_badB: Pnp945 with the bounds.
    * lead_le1, inc_cost, addB, sm, inc_popB, zeros_okB, ones_okB, zeros_badB, fld_badB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp945
import found.Pnp1030

namespace Found.Pnp1036

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp801 (irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (binV_inc lead)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp810 (trs)
open Found.Pnp945 (FldAt D3 Fr)

theorem lead_le1 (l : List Bool) : lead l <= Found.Pnp819.ones l + 1 := by
  rw [← Found.Pnp819.ones_inc l]
  exact Nat.le_add_left _ _

theorem inc_cost (J : Nat) (l : List Bool) (h : binV l < Found.Pnp9.pow2 J) : 6 * lead l + 3 <= 6 * J + 9 := by
  have h1 : lead l <= J + 1 := Nat.le_trans (lead_le1 l) (Nat.add_le_add_right (Found.Pnp1030.ones_le l J h) 1)
  have e : 6 * J + 9 = 6 * (J + 1) + 3 := by lib_nat
  rw [e]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 h1) 3

theorem addB (a b A B : Nat) (ha : a <= A) (hb : b <= B) : a + b <= B + A :=
  Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_of_eq (Nat.add_comm A B))

theorem sm (k c : Nat) : (k + 1) * (c + 3) = k * (c + 3) + (c + 3) := by lib_nat

section
variable (xs : List (List Bool)) (q : List IIns) (o k i t W E Bad : Nat) (h : FldAt q o k i t W E Bad)
  (D : D3 i t W) (P c : Nat) (hI : forall l, binV l < P -> 6 * lead l + 3 <= c)

include h D hI

theorem inc_popB (x : Nat -> List Bool) (ht : x t = []) (hp : binV (x i) < P) :
    Exists fun N => Exists fun y => N <= c /\ IRuns xs q N (o + 10) x (o + 17) y /\ binV (y i) = binV (x i) + 1 /\
      y t = [] /\ y W = x W /\ Fr i t W x y := by
  obtain ⟨N1, y1, b1, R1, a1, t1, k1⟩ := iinc_run xs q (o + 10) i t h.inc2 D.it (x i) x rfl ht
  refine ⟨N1, y1, Nat.le_trans b1 (hI (x i) hp), R1, by rw [a1, binV_inc], t1, k1 W D.Wi D.Wt, fun r ri rt _ => k1 r ri rt⟩

theorem zeros_okB : forall (m p : Nat) (x : Nat -> List Bool), binV (x i) = p -> x t = [] -> x W = trs m ->
    (forall e, e < m -> strAt xs k (p + 1 + e) = some false) -> p + 1 + m <= P ->
    Exists fun N => Exists fun y => N <= (m + 1) * (c + 3) /\ IRuns xs q N (o + 10) x E y /\
      binV (y i) = p + 1 + m /\ y t = [] /\ y W = [] /\ Fr i t W x y
  | 0, p, x, hx, ht, hW, _, hP => by
    obtain ⟨N1, y1, b1, R1, a1, t1, w1, k1⟩ := inc_popB xs q o k i t W E Bad h D P c hI x ht (by rw [hx]; exact hP)
    have r2 := irun1_pop_nil xs q (o + 17) W E (o + 18) (o + 18) h.p17 y1 (w1.trans hW)
    refine ⟨N1 + 1, y1, ?_, iruns_seq xs q _ _ _ _ _ x y1 y1 R1 r2, by rw [a1, hx], t1, w1.trans hW, k1⟩
    rw [sm, Nat.zero_mul, Nat.zero_add]
    exact Nat.le_trans (Nat.add_le_add_right b1 1) (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) c)
  | m + 1, p, x, hx, ht, hW, hb, hP => by
    obtain ⟨N1, y1, b1, R1, a1, t1, w1, k1⟩ := inc_popB xs q o k i t W E Bad h D P c hI x ht
      (by rw [hx]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.le_trans (Nat.le_add_right (p + 1) (m + 1)) hP))
    have r2 := irun1_pop_cons xs q (o + 17) W E (o + 18) (o + 18) h.p17 y1 true (trs m) (w1.trans hW)
    let y2 := upd y1 W (trs m)
    have y2i : y2 i = y1 i := upd_other y1 W i _ D.iW
    have r3 := irun1_rdx xs q (o + 18) k i Bad (o + 10) Bad h.r18 y2
    have b0 : strAt xs k (binV (y2 i)) = some false := by
      rw [y2i, a1, hx]; exact hb 0 (Nat.zero_lt_succ m)
    rw [b0] at r3
    obtain ⟨N4, y4, b4, R4, a4, t4, w4, k4⟩ := zeros_okB m (p + 1) y2 (by rw [y2i, a1, hx])
      ((upd_other y1 W t _ D.tW).trans t1) (upd_same y1 W _)
      (fun e he => by
        rw [show p + 1 + 1 + e = p + 1 + (e + 1) by lib_nat]
        exact hb (e + 1) (Nat.succ_lt_succ he))
      (by rw [show p + 1 + 1 + m = p + 1 + (m + 1) by lib_nat]; exact hP)
    refine ⟨N1 + 1 + 1 + N4, y4, ?_, ?_, by rw [a4]; lib_nat, t4, w4, ?_⟩
    · rw [sm]
      exact addB _ _ _ _ (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right b1 1) 1) (Nat.le_succ _)) b4
    · exact iruns_seq xs q _ _ _ _ _ x y2 y4
        (iruns_seq xs q _ 1 _ _ _ x y2 y2 (iruns_seq xs q _ 1 _ _ _ x y1 y2 R1 r2) r3) R4
    · intro r ri rt rW
      rw [k4 r ri rt rW]
      exact (upd_other y1 W r _ rW).trans (k1 r ri rt rW)

theorem ones_okB (r : Nat) : forall (d p : Nat) (x : Nat -> List Bool), binV (x i) = p -> x t = [] ->
    x W = trs (d + r) -> (forall e, e < d -> strAt xs k (p + e) = some true) ->
    (forall e, e < r -> strAt xs k (p + d + e) = some false) -> p + d + r <= P ->
    Exists fun N => Exists fun y => N <= (d + r + 1) * (c + 3) /\ IRuns xs q N o x E y /\ binV (y i) = p + d + r /\
      y t = [] /\ y W = [] /\ Fr i t W x y
  | 0, p, x, hx, ht, hW, _, hz, hP => by
    cases r with
    | zero =>
      have r1 := irun1_pop_nil xs q o W E (o + 1) (o + 1) h.p0 x hW
      refine ⟨1, x, ?_, r1, hx, ht, hW, fun _ _ _ _ => rfl⟩
      exact Nat.le_trans (Nat.le_add_left 1 (c + 2)) (Nat.le_of_eq (by lib_nat))
    | succ m =>
      have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 x true (trs (0 + m)) hW
      let x1 := upd x W (trs (0 + m))
      have x1i : x1 i = x i := upd_other x W i _ D.iW
      have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 x1
      have b0 : strAt xs k (binV (x1 i)) = some false := by
        rw [x1i, hx]; exact hz 0 (Nat.zero_lt_succ m)
      rw [b0] at r2
      obtain ⟨N3, y3, b3, R3, a3, t3, w3, k3⟩ := zeros_okB xs q o k i t W E Bad h D P c hI m p x1 (by rw [x1i, hx])
        ((upd_other x W t _ D.tW).trans ht) ((upd_same x W _).trans (congrArg trs (Nat.zero_add m)))
        (fun e he => by
          rw [show p + 1 + e = p + 0 + (e + 1) by lib_nat]
          exact hz (e + 1) (Nat.succ_lt_succ he))
        (by rw [show p + 1 + m = p + 0 + (m + 1) by lib_nat]; exact hP)
      refine ⟨1 + 1 + N3, y3, ?_, ?_, by rw [a3]; lib_nat, t3, w3, ?_⟩
      · rw [show 0 + (m + 1) + 1 = (m + 1) + 1 by lib_nat, sm]
        exact addB _ _ _ _ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 3 c)) b3
      · exact iruns_seq xs q _ _ _ _ _ x x1 y3 (iruns_seq xs q 1 1 _ _ _ x x1 x1 r1 r2) R3
      · intro r ri rt rW
        rw [k3 r ri rt rW]
        exact upd_other x W r _ rW
  | d + 1, p, x, hx, ht, hW, ho, hz, hP => by
    have hW' : x W = true :: trs (d + r) := by
      rw [hW, show d + 1 + r = (d + r) + 1 by lib_nat]; rfl
    have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 x true (trs (d + r)) hW'
    let x1 := upd x W (trs (d + r))
    have x1i : x1 i = x i := upd_other x W i _ D.iW
    have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 x1
    have b0 : strAt xs k (binV (x1 i)) = some true := by
      rw [x1i, hx]; exact ho 0 (Nat.zero_lt_succ d)
    rw [b0] at r2
    obtain ⟨N3, y3, b3, R3, a3, t3, k3⟩ := iinc_run xs q (o + 2) i t h.inc1 D.it (x1 i) x1 rfl
      ((upd_other x W t _ D.tW).trans ht)
    have c3 : N3 <= c := Nat.le_trans b3 (hI (x1 i) (by
      rw [x1i, hx]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.le_add_right _ (d + r)))
        (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hP)))
    have r4 := irun1_jmp xs q (o + 2 + 7) o h.j9 y3
    obtain ⟨N5, y5, b5, R5, a5, t5, w5, k5⟩ := ones_okB r d (p + 1) y3 (by rw [a3, binV_inc, x1i, hx]) t3
      ((k3 W D.Wi D.Wt).trans (upd_same x W _))
      (fun e he => by
        rw [show p + 1 + e = p + (e + 1) by lib_nat]
        exact ho (e + 1) (Nat.succ_lt_succ he))
      (fun e he => by
        rw [show p + 1 + d + e = p + (d + 1) + e by lib_nat]
        exact hz e he)
      (by rw [show p + 1 + d + r = p + (d + 1) + r by lib_nat]; exact hP)
    refine ⟨1 + 1 + N3 + 1 + N5, y5, ?_, ?_, by rw [a5]; lib_nat, t5, w5, ?_⟩
    · rw [show d + 1 + r + 1 = (d + r + 1) + 1 by lib_nat, sm]
      exact addB _ _ _ _ (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_right c3 3)) b5
    · exact iruns_seq xs q _ _ _ _ _ x y3 y5
        (iruns_seq xs q _ 1 _ _ _ x y3 y3 (iruns_seq xs q _ _ _ _ _ x x1 y3 (iruns_seq xs q 1 1 _ _ _ x x1 x1 r1 r2) R3) r4) R5
    · intro r ri rt rW
      rw [k5 r ri rt rW, k3 r ri rt]
      exact upd_other x W r _ rW

theorem zeros_badB (s : Nat) : forall (e p : Nat) (x : Nat -> List Bool), binV (x i) = p -> x t = [] ->
    x W = trs (e + 1 + s) -> (forall j, j < e -> strAt xs k (p + 1 + j) = some false) ->
    strAt xs k (p + 1 + e) = some true -> p + 1 + e <= P ->
    Exists fun N => Exists fun y => N <= (e + 1) * (c + 3) /\ IRuns xs q N (o + 10) x Bad y
  | 0, p, x, hx, ht, hW, _, h1, hP => by
    obtain ⟨N1, y1, b1, R1, a1, _, w1, _⟩ := inc_popB xs q o k i t W E Bad h D P c hI x ht (by rw [hx]; exact hP)
    have hW' : y1 W = true :: trs (0 + s) := by rw [w1, hW, show 0 + 1 + s = (0 + s) + 1 by lib_nat]; rfl
    have r2 := irun1_pop_cons xs q (o + 17) W E (o + 18) (o + 18) h.p17 y1 true (trs (0 + s)) hW'
    let y2 := upd y1 W (trs (0 + s))
    have y2i : y2 i = y1 i := upd_other y1 W i _ D.iW
    have r3 := irun1_rdx xs q (o + 18) k i Bad (o + 10) Bad h.r18 y2
    have b0 : strAt xs k (binV (y2 i)) = some true := by rw [y2i, a1, hx]; exact h1
    rw [b0] at r3
    refine ⟨N1 + 1 + 1, y2, ?_, iruns_seq xs q _ 1 _ _ _ x y2 y2 (iruns_seq xs q _ 1 _ _ _ x y1 y2 R1 r2) r3⟩
    rw [sm, Nat.zero_mul, Nat.zero_add]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right b1 1) 1) (Nat.add_le_add_left (Nat.le_succ 2) c)
  | e + 1, p, x, hx, ht, hW, hz, h1, hP => by
    obtain ⟨N1, y1, b1, R1, a1, t1, w1, _⟩ := inc_popB xs q o k i t W E Bad h D P c hI x ht
      (by rw [hx]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.le_trans (Nat.le_add_right (p + 1) (e + 1)) hP))
    have hW' : y1 W = true :: trs (e + 1 + s) := by
      rw [w1, hW, show e + 1 + 1 + s = (e + 1 + s) + 1 by lib_nat]; rfl
    have r2 := irun1_pop_cons xs q (o + 17) W E (o + 18) (o + 18) h.p17 y1 true (trs (e + 1 + s)) hW'
    let y2 := upd y1 W (trs (e + 1 + s))
    have y2i : y2 i = y1 i := upd_other y1 W i _ D.iW
    have r3 := irun1_rdx xs q (o + 18) k i Bad (o + 10) Bad h.r18 y2
    have b0 : strAt xs k (binV (y2 i)) = some false := by
      rw [y2i, a1, hx]; exact hz 0 (Nat.zero_lt_succ e)
    rw [b0] at r3
    obtain ⟨N4, y4, b4, R4⟩ := zeros_badB s e (p + 1) y2 (by rw [y2i, a1, hx])
      ((upd_other y1 W t _ D.tW).trans t1) (upd_same y1 W _)
      (fun j hj => by
        rw [show p + 1 + 1 + j = p + 1 + (j + 1) by lib_nat]
        exact hz (j + 1) (Nat.succ_lt_succ hj))
      (by rw [show p + 1 + 1 + e = p + 1 + (e + 1) by lib_nat]; exact h1)
      (by rw [show p + 1 + 1 + e = p + 1 + (e + 1) by lib_nat]; exact hP)
    refine ⟨N1 + 1 + 1 + N4, y4, ?_, iruns_seq xs q _ _ _ _ _ x y2 y4
      (iruns_seq xs q _ 1 _ _ _ x y2 y2 (iruns_seq xs q _ 1 _ _ _ x y1 y2 R1 r2) r3) R4⟩
    rw [sm]
    exact addB _ _ _ _ (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right b1 1) 1) (Nat.le_succ _)) b4

theorem fld_badB (e s : Nat) : forall (d p : Nat) (x : Nat -> List Bool), binV (x i) = p -> x t = [] ->
    x W = trs (d + (e + 2 + s)) -> (forall j, j < d -> strAt xs k (p + j) = some true) ->
    strAt xs k (p + d) = some false ->
    (forall j, j < e -> strAt xs k (p + d + 1 + j) = some false) -> strAt xs k (p + d + 1 + e) = some true ->
    p + d + 1 + e <= P ->
    Exists fun N => Exists fun y => N <= (d + e + 2) * (c + 3) /\ IRuns xs q N o x Bad y
  | 0, p, x, hx, ht, hW, _, h0, hz, h1, hP => by
    have hW' : x W = true :: trs (e + 1 + s) := by
      rw [hW, show 0 + (e + 2 + s) = (e + 1 + s) + 1 by lib_nat]; rfl
    have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 x true (trs (e + 1 + s)) hW'
    let x1 := upd x W (trs (e + 1 + s))
    have x1i : x1 i = x i := upd_other x W i _ D.iW
    have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 x1
    have b0 : strAt xs k (binV (x1 i)) = some false := by rw [x1i, hx]; exact h0
    rw [b0] at r2
    obtain ⟨N3, y3, b3, R3⟩ := zeros_badB xs q o k i t W E Bad h D P c hI s e p x1 (by rw [x1i, hx])
      ((upd_other x W t _ D.tW).trans ht) (upd_same x W _)
      (fun j hj => by rw [show p + 1 + j = p + 0 + 1 + j by lib_nat]; exact hz j hj)
      (by rw [show p + 1 + e = p + 0 + 1 + e by lib_nat]; exact h1)
      (by rw [show p + 1 + e = p + 0 + 1 + e by lib_nat]; exact hP)
    refine ⟨1 + 1 + N3, y3, ?_, iruns_seq xs q _ _ _ _ _ x x1 y3 (iruns_seq xs q 1 1 _ _ _ x x1 x1 r1 r2) R3⟩
    rw [show 0 + e + 2 = (e + 1) + 1 by lib_nat, sm]
    exact addB _ _ _ _ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 3 c)) b3
  | d + 1, p, x, hx, ht, hW, ho, h0, hz, h1, hP => by
    have hW' : x W = true :: trs (d + (e + 2 + s)) := by
      rw [hW, show d + 1 + (e + 2 + s) = (d + (e + 2 + s)) + 1 by lib_nat]; rfl
    have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 x true (trs (d + (e + 2 + s))) hW'
    let x1 := upd x W (trs (d + (e + 2 + s)))
    have x1i : x1 i = x i := upd_other x W i _ D.iW
    have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 x1
    have b0 : strAt xs k (binV (x1 i)) = some true := by
      rw [x1i, hx]; exact ho 0 (Nat.zero_lt_succ d)
    rw [b0] at r2
    obtain ⟨N3, y3, b3, R3, a3, t3, k3⟩ := iinc_run xs q (o + 2) i t h.inc1 D.it (x1 i) x1 rfl
      ((upd_other x W t _ D.tW).trans ht)
    have c3 : N3 <= c := Nat.le_trans b3 (hI (x1 i) (by
      rw [x1i, hx]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.le_add_right _ (d + 1 + e)))
        (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hP)))
    have r4 := irun1_jmp xs q (o + 2 + 7) o h.j9 y3
    obtain ⟨N5, y5, b5, R5⟩ := fld_badB e s d (p + 1) y3 (by rw [a3, binV_inc, x1i, hx]) t3
      ((k3 W D.Wi D.Wt).trans (upd_same x W _))
      (fun j hj => by rw [show p + 1 + j = p + (j + 1) by lib_nat]; exact ho (j + 1) (Nat.succ_lt_succ hj))
      (by rw [show p + 1 + d = p + (d + 1) by lib_nat]; exact h0)
      (fun j hj => by rw [show p + 1 + d + 1 + j = p + (d + 1) + 1 + j by lib_nat]; exact hz j hj)
      (by rw [show p + 1 + d + 1 + e = p + (d + 1) + 1 + e by lib_nat]; exact h1)
      (by rw [show p + 1 + d + 1 + e = p + (d + 1) + 1 + e by lib_nat]; exact hP)
    refine ⟨1 + 1 + N3 + 1 + N5, y5, ?_, iruns_seq xs q _ _ _ _ _ x y3 y5
      (iruns_seq xs q _ 1 _ _ _ x y3 y3 (iruns_seq xs q _ _ _ _ _ x x1 y3 (iruns_seq xs q 1 1 _ _ _ x x1 x1 r1 r2) R3) r4) R5⟩
    rw [show d + 1 + e + 2 = (d + e + 2) + 1 by lib_nat, sm]
    exact addB _ _ _ _ (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_right c3 3)) b5

end

end Found.Pnp1036

#print axioms Found.Pnp1036.lead_le1
#print axioms Found.Pnp1036.inc_cost
#print axioms Found.Pnp1036.addB
#print axioms Found.Pnp1036.sm
#print axioms Found.Pnp1036.inc_popB
#print axioms Found.Pnp1036.zeros_okB
#print axioms Found.Pnp1036.ones_okB
#print axioms Found.Pnp1036.zeros_badB
#print axioms Found.Pnp1036.fld_badB
