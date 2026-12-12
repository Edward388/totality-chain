/-
  T330 piece 945. found/Pnp945 -- checking the shape of a pc field (route (a)-2, route R1: the
  format test of Pnp943 asks that the first w bits of a record are ones followed by zeros; a loop
  with a down counter W reads them).

  FldAt: at o a pop of W (empty goes to E), at o + 1 a read (0 goes to o + 10, 1 to o + 2, past the end to Bad), an INC
  block at o + 2 and a jump back to o at o + 9; at o + 10 an INC block, at o + 17 a pop of W (empty
  goes to E) and at o + 18 a read (0 goes back to o + 10, 1 and past the end go to Bad). From the position p with
  W = d + r ones, d ones and then r zeros in the string, the run reaches E with the position at
  p + d + r and W empty (ones_ok, with the zero loop zeros_ok). If the string has d ones, then a zero, then e zeros and a one,
  and W holds at least d + e + 2 ones, the run reaches Bad (fld_bad, with zeros_bad).
    * FldAt, D3, Fr; inc_pop, zeros_ok, ones_ok, zeros_bad, fld_bad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp810
import found.Pnp820
import lib.Semi

namespace Found.Pnp945

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp801 (irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (binV_inc)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp810 (trs)

structure FldAt (q : List IIns) (o k i t W E Bad : Nat) : Prop where
  p0 : inthI q o = some (.base (.pop W E (o + 1) (o + 1)))
  r1 : inthI q (o + 1) = some (.rdx k i Bad (o + 10) (o + 2))
  inc1 : IIncAt q (o + 2) i t
  j9 : inthI q (o + 9) = some (.base (.jmp o))
  inc2 : IIncAt q (o + 10) i t
  p17 : inthI q (o + 17) = some (.base (.pop W E (o + 18) (o + 18)))
  r18 : inthI q (o + 18) = some (.rdx k i Bad (o + 10) Bad)

structure D3 (i t W : Nat) : Prop where
  it : Nat.beq i t = false
  ti : Nat.beq t i = false
  iW : Nat.beq i W = false
  Wi : Nat.beq W i = false
  tW : Nat.beq t W = false
  Wt : Nat.beq W t = false

def Fr (i t W : Nat) (x y : Nat -> List Bool) : Prop :=
  forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r W = false -> y r = x r

section
variable (xs : List (List Bool)) (q : List IIns) (o k i t W E Bad : Nat) (h : FldAt q o k i t W E Bad)
  (D : D3 i t W)

include h D

/-- One INC block then a pop of W: the common head of the zero loop. -/
theorem inc_pop (x : Nat -> List Bool) (ht : x t = []) :
    Exists fun N => Exists fun y => IRuns xs q N (o + 10) x (o + 17) y /\ binV (y i) = binV (x i) + 1 /\
      y t = [] /\ y W = x W /\ Fr i t W x y := by
  obtain ⟨N1, y1, _, R1, a1, t1, k1⟩ := iinc_run xs q (o + 10) i t h.inc2 D.it (x i) x rfl ht
  refine ⟨N1, y1, R1, by rw [a1, binV_inc], t1, k1 W D.Wi D.Wt, fun r ri rt _ => k1 r ri rt⟩

theorem zeros_ok : forall (m p : Nat) (x : Nat -> List Bool), binV (x i) = p -> x t = [] -> x W = trs m ->
    (forall e, e < m -> strAt xs k (p + 1 + e) = some false) ->
    Exists fun N => Exists fun y => IRuns xs q N (o + 10) x E y /\ binV (y i) = p + 1 + m /\ y t = [] /\
      y W = [] /\ Fr i t W x y
  | 0, p, x, hx, ht, hW, _ => by
    obtain ⟨N1, y1, R1, a1, t1, w1, k1⟩ := inc_pop xs q o k i t W E Bad h D x ht
    have r2 := irun1_pop_nil xs q (o + 17) W E (o + 18) (o + 18) h.p17 y1 (w1.trans hW)
    refine ⟨N1 + 1, y1, iruns_seq xs q _ _ _ _ _ x y1 y1 R1 r2, by rw [a1, hx], t1, w1.trans hW, k1⟩
  | m + 1, p, x, hx, ht, hW, hb => by
    obtain ⟨N1, y1, R1, a1, t1, w1, k1⟩ := inc_pop xs q o k i t W E Bad h D x ht
    have r2 := irun1_pop_cons xs q (o + 17) W E (o + 18) (o + 18) h.p17 y1 true (trs m) (w1.trans hW)
    let y2 := upd y1 W (trs m)
    have y2i : y2 i = y1 i := upd_other y1 W i _ D.iW
    have r3 := irun1_rdx xs q (o + 18) k i Bad (o + 10) Bad h.r18 y2
    have b0 : strAt xs k (binV (y2 i)) = some false := by
      rw [y2i, a1, hx]; exact hb 0 (Nat.zero_lt_succ m)
    rw [b0] at r3
    obtain ⟨N4, y4, R4, a4, t4, w4, k4⟩ := zeros_ok m (p + 1) y2 (by rw [y2i, a1, hx])
      ((upd_other y1 W t _ D.tW).trans t1) (upd_same y1 W _)
      (fun e he => by
        rw [show p + 1 + 1 + e = p + 1 + (e + 1) by lib_nat]
        exact hb (e + 1) (Nat.succ_lt_succ he))
    refine ⟨N1 + 1 + 1 + N4, y4, ?_, by rw [a4]; lib_nat, t4, w4, ?_⟩
    · exact iruns_seq xs q _ _ _ _ _ x y2 y4
        (iruns_seq xs q _ 1 _ _ _ x y2 y2 (iruns_seq xs q _ 1 _ _ _ x y1 y2 R1 r2) r3) R4
    · intro r ri rt rW
      rw [k4 r ri rt rW]
      exact (upd_other y1 W r _ rW).trans (k1 r ri rt rW)

theorem ones_ok (r : Nat) : forall (d p : Nat) (x : Nat -> List Bool), binV (x i) = p -> x t = [] ->
    x W = trs (d + r) -> (forall e, e < d -> strAt xs k (p + e) = some true) ->
    (forall e, e < r -> strAt xs k (p + d + e) = some false) ->
    Exists fun N => Exists fun y => IRuns xs q N o x E y /\ binV (y i) = p + d + r /\ y t = [] /\
      y W = [] /\ Fr i t W x y
  | 0, p, x, hx, ht, hW, _, hz => by
    cases r with
    | zero =>
      have r1 := irun1_pop_nil xs q o W E (o + 1) (o + 1) h.p0 x hW
      exact ⟨1, x, r1, hx, ht, hW, fun _ _ _ _ => rfl⟩
    | succ m =>
      have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 x true (trs (0 + m)) hW
      let x1 := upd x W (trs (0 + m))
      have x1i : x1 i = x i := upd_other x W i _ D.iW
      have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 x1
      have b0 : strAt xs k (binV (x1 i)) = some false := by
        rw [x1i, hx]; exact hz 0 (Nat.zero_lt_succ m)
      rw [b0] at r2
      obtain ⟨N3, y3, R3, a3, t3, w3, k3⟩ := zeros_ok xs q o k i t W E Bad h D m p x1 (by rw [x1i, hx])
        ((upd_other x W t _ D.tW).trans ht) ((upd_same x W _).trans (congrArg trs (Nat.zero_add m)))
        (fun e he => by
          rw [show p + 1 + e = p + 0 + (e + 1) by lib_nat]
          exact hz (e + 1) (Nat.succ_lt_succ he))
      refine ⟨1 + 1 + N3, y3, ?_, by rw [a3]; lib_nat, t3, w3, ?_⟩
      · exact iruns_seq xs q _ _ _ _ _ x x1 y3 (iruns_seq xs q 1 1 _ _ _ x x1 x1 r1 r2) R3
      · intro r ri rt rW
        rw [k3 r ri rt rW]
        exact upd_other x W r _ rW
  | d + 1, p, x, hx, ht, hW, ho, hz => by
    have hW' : x W = true :: trs (d + r) := by
      rw [hW, show d + 1 + r = (d + r) + 1 by lib_nat]; rfl
    have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 x true (trs (d + r)) hW'
    let x1 := upd x W (trs (d + r))
    have x1i : x1 i = x i := upd_other x W i _ D.iW
    have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 x1
    have b0 : strAt xs k (binV (x1 i)) = some true := by
      rw [x1i, hx]; exact ho 0 (Nat.zero_lt_succ d)
    rw [b0] at r2
    obtain ⟨N3, y3, _, R3, a3, t3, k3⟩ := iinc_run xs q (o + 2) i t h.inc1 D.it (x1 i) x1 rfl
      ((upd_other x W t _ D.tW).trans ht)
    have r4 := irun1_jmp xs q (o + 2 + 7) o h.j9 y3
    obtain ⟨N5, y5, R5, a5, t5, w5, k5⟩ := ones_ok r d (p + 1) y3 (by rw [a3, binV_inc, x1i, hx]) t3
      ((k3 W D.Wi D.Wt).trans (upd_same x W _))
      (fun e he => by
        rw [show p + 1 + e = p + (e + 1) by lib_nat]
        exact ho (e + 1) (Nat.succ_lt_succ he))
      (fun e he => by
        rw [show p + 1 + d + e = p + (d + 1) + e by lib_nat]
        exact hz e he)
    refine ⟨1 + 1 + N3 + 1 + N5, y5, ?_, by rw [a5]; lib_nat, t5, w5, ?_⟩
    · exact iruns_seq xs q _ _ _ _ _ x y3 y5
        (iruns_seq xs q _ 1 _ _ _ x y3 y3 (iruns_seq xs q _ _ _ _ _ x x1 y3 (iruns_seq xs q 1 1 _ _ _ x x1 x1 r1 r2) R3) r4) R5
    · intro r ri rt rW
      rw [k5 r ri rt rW, k3 r ri rt]
      exact upd_other x W r _ rW

theorem zeros_bad (s : Nat) : forall (e p : Nat) (x : Nat -> List Bool), binV (x i) = p -> x t = [] ->
    x W = trs (e + 1 + s) -> (forall j, j < e -> strAt xs k (p + 1 + j) = some false) ->
    strAt xs k (p + 1 + e) = some true ->
    Exists fun N => Exists fun y => IRuns xs q N (o + 10) x Bad y
  | 0, p, x, hx, ht, hW, _, h1 => by
    obtain ⟨N1, y1, R1, a1, _, w1, _⟩ := inc_pop xs q o k i t W E Bad h D x ht
    have hW' : y1 W = true :: trs (0 + s) := by rw [w1, hW, show 0 + 1 + s = (0 + s) + 1 by lib_nat]; rfl
    have r2 := irun1_pop_cons xs q (o + 17) W E (o + 18) (o + 18) h.p17 y1 true (trs (0 + s)) hW'
    let y2 := upd y1 W (trs (0 + s))
    have y2i : y2 i = y1 i := upd_other y1 W i _ D.iW
    have r3 := irun1_rdx xs q (o + 18) k i Bad (o + 10) Bad h.r18 y2
    have b0 : strAt xs k (binV (y2 i)) = some true := by rw [y2i, a1, hx]; exact h1
    rw [b0] at r3
    exact ⟨N1 + 1 + 1, y2, iruns_seq xs q _ 1 _ _ _ x y2 y2 (iruns_seq xs q _ 1 _ _ _ x y1 y2 R1 r2) r3⟩
  | e + 1, p, x, hx, ht, hW, hz, h1 => by
    obtain ⟨N1, y1, R1, a1, t1, w1, _⟩ := inc_pop xs q o k i t W E Bad h D x ht
    have hW' : y1 W = true :: trs (e + 1 + s) := by
      rw [w1, hW, show e + 1 + 1 + s = (e + 1 + s) + 1 by lib_nat]; rfl
    have r2 := irun1_pop_cons xs q (o + 17) W E (o + 18) (o + 18) h.p17 y1 true (trs (e + 1 + s)) hW'
    let y2 := upd y1 W (trs (e + 1 + s))
    have y2i : y2 i = y1 i := upd_other y1 W i _ D.iW
    have r3 := irun1_rdx xs q (o + 18) k i Bad (o + 10) Bad h.r18 y2
    have b0 : strAt xs k (binV (y2 i)) = some false := by
      rw [y2i, a1, hx]; exact hz 0 (Nat.zero_lt_succ e)
    rw [b0] at r3
    obtain ⟨N4, y4, R4⟩ := zeros_bad s e (p + 1) y2 (by rw [y2i, a1, hx])
      ((upd_other y1 W t _ D.tW).trans t1) (upd_same y1 W _)
      (fun j hj => by
        rw [show p + 1 + 1 + j = p + 1 + (j + 1) by lib_nat]
        exact hz (j + 1) (Nat.succ_lt_succ hj))
      (by rw [show p + 1 + 1 + e = p + 1 + (e + 1) by lib_nat]; exact h1)
    exact ⟨N1 + 1 + 1 + N4, y4, iruns_seq xs q _ _ _ _ _ x y2 y4
      (iruns_seq xs q _ 1 _ _ _ x y2 y2 (iruns_seq xs q _ 1 _ _ _ x y1 y2 R1 r2) r3) R4⟩

theorem fld_bad (e s : Nat) : forall (d p : Nat) (x : Nat -> List Bool), binV (x i) = p -> x t = [] ->
    x W = trs (d + (e + 2 + s)) -> (forall j, j < d -> strAt xs k (p + j) = some true) ->
    strAt xs k (p + d) = some false ->
    (forall j, j < e -> strAt xs k (p + d + 1 + j) = some false) -> strAt xs k (p + d + 1 + e) = some true ->
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y
  | 0, p, x, hx, ht, hW, _, h0, hz, h1 => by
    have hW' : x W = true :: trs (e + 1 + s) := by
      rw [hW, show 0 + (e + 2 + s) = (e + 1 + s) + 1 by lib_nat]; rfl
    have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 x true (trs (e + 1 + s)) hW'
    let x1 := upd x W (trs (e + 1 + s))
    have x1i : x1 i = x i := upd_other x W i _ D.iW
    have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 x1
    have b0 : strAt xs k (binV (x1 i)) = some false := by rw [x1i, hx]; exact h0
    rw [b0] at r2
    obtain ⟨N3, y3, R3⟩ := zeros_bad xs q o k i t W E Bad h D s e p x1 (by rw [x1i, hx])
      ((upd_other x W t _ D.tW).trans ht) (upd_same x W _)
      (fun j hj => by rw [show p + 1 + j = p + 0 + 1 + j by lib_nat]; exact hz j hj)
      (by rw [show p + 1 + e = p + 0 + 1 + e by lib_nat]; exact h1)
    exact ⟨1 + 1 + N3, y3, iruns_seq xs q _ _ _ _ _ x x1 y3 (iruns_seq xs q 1 1 _ _ _ x x1 x1 r1 r2) R3⟩
  | d + 1, p, x, hx, ht, hW, ho, h0, hz, h1 => by
    have hW' : x W = true :: trs (d + (e + 2 + s)) := by
      rw [hW, show d + 1 + (e + 2 + s) = (d + (e + 2 + s)) + 1 by lib_nat]; rfl
    have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 x true (trs (d + (e + 2 + s))) hW'
    let x1 := upd x W (trs (d + (e + 2 + s)))
    have x1i : x1 i = x i := upd_other x W i _ D.iW
    have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 x1
    have b0 : strAt xs k (binV (x1 i)) = some true := by
      rw [x1i, hx]; exact ho 0 (Nat.zero_lt_succ d)
    rw [b0] at r2
    obtain ⟨N3, y3, _, R3, a3, t3, k3⟩ := iinc_run xs q (o + 2) i t h.inc1 D.it (x1 i) x1 rfl
      ((upd_other x W t _ D.tW).trans ht)
    have r4 := irun1_jmp xs q (o + 2 + 7) o h.j9 y3
    obtain ⟨N5, y5, R5⟩ := fld_bad e s d (p + 1) y3 (by rw [a3, binV_inc, x1i, hx]) t3
      ((k3 W D.Wi D.Wt).trans (upd_same x W _))
      (fun j hj => by rw [show p + 1 + j = p + (j + 1) by lib_nat]; exact ho (j + 1) (Nat.succ_lt_succ hj))
      (by rw [show p + 1 + d = p + (d + 1) by lib_nat]; exact h0)
      (fun j hj => by rw [show p + 1 + d + 1 + j = p + (d + 1) + 1 + j by lib_nat]; exact hz j hj)
      (by rw [show p + 1 + d + 1 + e = p + (d + 1) + 1 + e by lib_nat]; exact h1)
    exact ⟨1 + 1 + N3 + 1 + N5, y5, iruns_seq xs q _ _ _ _ _ x y3 y5
      (iruns_seq xs q _ 1 _ _ _ x y3 y3 (iruns_seq xs q _ _ _ _ _ x x1 y3 (iruns_seq xs q 1 1 _ _ _ x x1 x1 r1 r2) R3) r4) R5⟩

end

end Found.Pnp945

#print axioms Found.Pnp945.inc_pop
#print axioms Found.Pnp945.zeros_ok
#print axioms Found.Pnp945.ones_ok
#print axioms Found.Pnp945.zeros_bad
#print axioms Found.Pnp945.fld_bad
