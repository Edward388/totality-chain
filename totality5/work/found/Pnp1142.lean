/-
  T330 piece 1142. found/Pnp1142 -- the pc field test with a potential bound (route (a)-2, PNP_MAP
  note 91 (a): Pnp1036 zeros_okB and ones_okB bound every INC of the position by c >= 6 lead + 3,
  which is about 6 log P, so T records cost T w log P; here the accepting runs are bounded with the
  potential 6 ones of the position register, as for a binary counter (Pnp819 ones_inc): one INC
  costs at most 9 + 6 ones before - 6 ones after, so the loop over d ones and r zeros satisfies
  N + 6 ones (y i) <= (d + r + 1) 12 + 6 ones (x i), with no bound P on the position).

  incP, pot2: the arithmetic. inc_popP, zeros_okP, ones_okP.
    * incP, pot2, zA, zB, oA, oB, oC, inc_popP, zeros_okP, ones_okP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1036

namespace Found.Pnp1142

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp801 (irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (binV_inc lead)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp810 (trs)
open Found.Pnp945 (FldAt D3 Fr)
open Found.Pnp819 (ones ones_inc)

theorem incP (N a b c : Nat) (hN : N <= 6 * b + 3) (he : a + b = c + 1) : N + 6 * a <= 9 + 6 * c := by
  have e1 : 6 * b + 3 + 6 * a = 6 * (a + b) + 3 := by lib_nat
  have e2 : 6 * (c + 1) + 3 = 9 + 6 * c := by lib_nat
  exact Nat.le_trans (Nat.add_le_add_right hN _) (by rw [e1, he, e2]; exact Nat.le_refl _)

theorem pot2 (a b A B p0 p1 p2 : Nat) (h1 : a + p1 <= A + p0) (h2 : b + p2 <= B + p1) : a + b + p2 <= A + B + p0 := by
  have e1 : a + b + p2 = a + (b + p2) := by lib_nat
  have e2 : a + (B + p1) = (a + p1) + B := by lib_nat
  have e3 : A + p0 + B = A + B + p0 := by lib_nat
  rw [e1]
  exact Nat.le_trans (Nat.add_le_add_left h2 a) (by rw [e2]; exact Nat.le_trans (Nat.add_le_add_right h1 B) (Nat.le_of_eq e3))

theorem zA (N1 o1 o0 : Nat) (b1 : N1 + o1 <= 9 + o0) : N1 + 1 + o1 <= (0 + 1) * 12 + o0 := by
  have e1 : N1 + 1 + o1 = (N1 + o1) + 1 := by lib_nat
  have e2 : 9 + o0 + 1 + 2 = (0 + 1) * 12 + o0 := by lib_nat
  rw [e1, ← e2]; exact Nat.le_trans (Nat.add_le_add_right b1 1) (Nat.le_add_right _ 2)

theorem zB (N1 N4 o0 o1 o4 m : Nat) (b1 : N1 + o1 <= 9 + o0) (b4 : N4 + o4 <= (m + 1) * 12 + o1) :
    N1 + 1 + 1 + N4 + o4 <= (m + 1 + 1) * 12 + o0 := by
  have p := pot2 N1 (1 + 1 + N4) 9 (2 + (m + 1) * 12) o0 o1 o4 b1
    (by rw [show 1 + 1 + N4 + o4 = 2 + (N4 + o4) by lib_nat, show 2 + (m + 1) * 12 + o1 = 2 + ((m + 1) * 12 + o1) by lib_nat]
        exact Nat.add_le_add_left b4 2)
  have e1 : N1 + (1 + 1 + N4) + o4 = N1 + 1 + 1 + N4 + o4 := by lib_nat
  have e2 : 9 + (2 + (m + 1) * 12) + o0 + 1 = (m + 1 + 1) * 12 + o0 := by lib_nat
  rw [← e1, ← e2]; exact Nat.le_trans p (Nat.le_succ _)

theorem oA (o0 : Nat) : 1 + o0 <= (0 + 0 + 1) * 12 + o0 := by
  rw [show (0 + 0 + 1) * 12 + o0 = 1 + o0 + 11 by lib_nat]; exact Nat.le_add_right _ _

theorem oB (N3 o3 o0 m : Nat) (b3 : N3 + o3 <= (m + 1) * 12 + o0) : 1 + 1 + N3 + o3 <= (0 + (m + 1) + 1) * 12 + o0 := by
  rw [show 1 + 1 + N3 + o3 = 2 + (N3 + o3) by lib_nat, show (0 + (m + 1) + 1) * 12 + o0 = 2 + ((m + 1) * 12 + o0) + 10 by lib_nat]
  exact Nat.le_trans (Nat.add_le_add_left b3 2) (Nat.le_add_right _ _)

theorem oC (N3 N5 o0 o3 o5 d r : Nat) (c3 : N3 + o3 <= 9 + o0) (b5 : N5 + o5 <= (d + r + 1) * 12 + o3) :
    1 + 1 + N3 + 1 + N5 + o5 <= (d + 1 + r + 1) * 12 + o0 := by
  have p := pot2 N3 (1 + N5) 9 (1 + (d + r + 1) * 12) o0 o3 o5 c3
    (by rw [show 1 + N5 + o5 = 1 + (N5 + o5) by lib_nat, show 1 + (d + r + 1) * 12 + o3 = 1 + ((d + r + 1) * 12 + o3) by lib_nat]
        exact Nat.add_le_add_left b5 1)
  have e1 : 1 + 1 + N3 + 1 + N5 + o5 = 2 + (N3 + (1 + N5) + o5) := by lib_nat
  have e2 : (d + 1 + r + 1) * 12 + o0 = 2 + (9 + (1 + (d + r + 1) * 12) + o0) := by lib_nat
  rw [e1, e2]; exact Nat.add_le_add_left p 2

section
variable (xs : List (List Bool)) (q : List IIns) (o k i t W E Bad : Nat) (h : FldAt q o k i t W E Bad)
  (D : D3 i t W)

include h D

theorem inc_popP (x : Nat -> List Bool) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 9 + 6 * ones (x i) /\ IRuns xs q N (o + 10) x (o + 17) y /\
      binV (y i) = binV (x i) + 1 /\ y t = [] /\ y W = x W /\ Fr i t W x y := by
  obtain ⟨N1, y1, b1, R1, a1, t1, k1⟩ := iinc_run xs q (o + 10) i t h.inc2 D.it (x i) x rfl ht
  refine ⟨N1, y1, ?_, R1, by rw [a1, binV_inc], t1, k1 W D.Wi D.Wt, fun r ri rt _ => k1 r ri rt⟩
  rw [a1]; exact incP N1 _ _ _ b1 (ones_inc (x i))

theorem zeros_okP : forall (m p : Nat) (x : Nat -> List Bool), binV (x i) = p -> x t = [] -> x W = trs m ->
    (forall e, e < m -> strAt xs k (p + 1 + e) = some false) ->
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= (m + 1) * 12 + 6 * ones (x i) /\ IRuns xs q N (o + 10) x E y /\
      binV (y i) = p + 1 + m /\ y t = [] /\ y W = [] /\ Fr i t W x y
  | 0, p, x, hx, ht, hW, _ => by
    obtain ⟨N1, y1, b1, R1, a1, t1, w1, k1⟩ := inc_popP xs q o k i t W E Bad h D x ht
    have r2 := irun1_pop_nil xs q (o + 17) W E (o + 18) (o + 18) h.p17 y1 (w1.trans hW)
    exact ⟨N1 + 1, y1, zA _ _ _ b1, iruns_seq xs q _ _ _ _ _ x y1 y1 R1 r2, by rw [a1, hx], t1, w1.trans hW, k1⟩
  | m + 1, p, x, hx, ht, hW, hb => by
    obtain ⟨N1, y1, b1, R1, a1, t1, w1, k1⟩ := inc_popP xs q o k i t W E Bad h D x ht
    have r2 := irun1_pop_cons xs q (o + 17) W E (o + 18) (o + 18) h.p17 y1 true (trs m) (w1.trans hW)
    let y2 := upd y1 W (trs m)
    have y2i : y2 i = y1 i := upd_other y1 W i _ D.iW
    have r3 := irun1_rdx xs q (o + 18) k i Bad (o + 10) Bad h.r18 y2
    have b0 : strAt xs k (binV (y2 i)) = some false := by
      rw [y2i, a1, hx]; exact hb 0 (Nat.zero_lt_succ m)
    rw [b0] at r3
    obtain ⟨N4, y4, b4, R4, a4, t4, w4, k4⟩ := zeros_okP m (p + 1) y2 (by rw [y2i, a1, hx])
      ((upd_other y1 W t _ D.tW).trans t1) (upd_same y1 W _)
      (fun e he => by
        rw [show p + 1 + 1 + e = p + 1 + (e + 1) by lib_nat]
        exact hb (e + 1) (Nat.succ_lt_succ he))
    rw [y2i] at b4
    refine ⟨N1 + 1 + 1 + N4, y4, zB _ _ _ _ _ m b1 b4, ?_, by rw [a4]; lib_nat, t4, w4, ?_⟩
    · exact iruns_seq xs q _ _ _ _ _ x y2 y4
        (iruns_seq xs q _ 1 _ _ _ x y2 y2 (iruns_seq xs q _ 1 _ _ _ x y1 y2 R1 r2) r3) R4
    · intro r ri rt rW
      rw [k4 r ri rt rW]
      exact (upd_other y1 W r _ rW).trans (k1 r ri rt rW)

theorem ones_okP (r : Nat) : forall (d p : Nat) (x : Nat -> List Bool), binV (x i) = p -> x t = [] ->
    x W = trs (d + r) -> (forall e, e < d -> strAt xs k (p + e) = some true) ->
    (forall e, e < r -> strAt xs k (p + d + e) = some false) ->
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= (d + r + 1) * 12 + 6 * ones (x i) /\ IRuns xs q N o x E y /\
      binV (y i) = p + d + r /\ y t = [] /\ y W = [] /\ Fr i t W x y
  | 0, p, x, hx, ht, hW, _, hz => by
    cases r with
    | zero =>
      have r1 := irun1_pop_nil xs q o W E (o + 1) (o + 1) h.p0 x hW
      exact ⟨1, x, oA _, r1, hx, ht, hW, fun _ _ _ _ => rfl⟩
    | succ m =>
      have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 x true (trs (0 + m)) hW
      let x1 := upd x W (trs (0 + m))
      have x1i : x1 i = x i := upd_other x W i _ D.iW
      have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 x1
      have b0 : strAt xs k (binV (x1 i)) = some false := by
        rw [x1i, hx]; exact hz 0 (Nat.zero_lt_succ m)
      rw [b0] at r2
      obtain ⟨N3, y3, b3, R3, a3, t3, w3, k3⟩ := zeros_okP xs q o k i t W E Bad h D m p x1 (by rw [x1i, hx])
        ((upd_other x W t _ D.tW).trans ht) ((upd_same x W _).trans (congrArg trs (Nat.zero_add m)))
        (fun e he => by
          rw [show p + 1 + e = p + 0 + (e + 1) by lib_nat]
          exact hz (e + 1) (Nat.succ_lt_succ he))
      rw [x1i] at b3
      refine ⟨1 + 1 + N3, y3, oB _ _ _ m b3, ?_, by rw [a3]; lib_nat, t3, w3, ?_⟩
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
    obtain ⟨N3, y3, b3, R3, a3, t3, k3⟩ := iinc_run xs q (o + 2) i t h.inc1 D.it (x1 i) x1 rfl
      ((upd_other x W t _ D.tW).trans ht)
    have c3 : N3 + 6 * ones (y3 i) <= 9 + 6 * ones (x i) := by
      rw [a3, ← x1i]; exact incP N3 _ _ _ b3 (ones_inc (x1 i))
    have r4 := irun1_jmp xs q (o + 2 + 7) o h.j9 y3
    obtain ⟨N5, y5, b5, R5, a5, t5, w5, k5⟩ := ones_okP r d (p + 1) y3 (by rw [a3, binV_inc, x1i, hx]) t3
      ((k3 W D.Wi D.Wt).trans (upd_same x W _))
      (fun e he => by
        rw [show p + 1 + e = p + (e + 1) by lib_nat]
        exact ho (e + 1) (Nat.succ_lt_succ he))
      (fun e he => by
        rw [show p + 1 + d + e = p + (d + 1) + e by lib_nat]
        exact hz e he)
    refine ⟨1 + 1 + N3 + 1 + N5, y5, oC _ _ _ _ _ d r c3 b5, ?_, by rw [a5]; lib_nat, t5, w5, ?_⟩
    · exact iruns_seq xs q _ _ _ _ _ x y3 y5
        (iruns_seq xs q _ 1 _ _ _ x y3 y3 (iruns_seq xs q _ _ _ _ _ x x1 y3 (iruns_seq xs q 1 1 _ _ _ x x1 x1 r1 r2) R3) r4) R5
    · intro r ri rt rW
      rw [k5 r ri rt rW, k3 r ri rt]
      exact upd_other x W r _ rW

end

end Found.Pnp1142

#print axioms Found.Pnp1142.incP
#print axioms Found.Pnp1142.pot2
#print axioms Found.Pnp1142.zA
#print axioms Found.Pnp1142.zB
#print axioms Found.Pnp1142.oA
#print axioms Found.Pnp1142.oB
#print axioms Found.Pnp1142.oC
#print axioms Found.Pnp1142.inc_popP
#print axioms Found.Pnp1142.zeros_okP
#print axioms Found.Pnp1142.ones_okP
