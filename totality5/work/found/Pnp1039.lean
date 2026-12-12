/-
  T330 piece 1039. found/Pnp1039 -- a record cut short is rejected within a step bound (route (a)-2,
  route R1, the time count (viii): the end cases of Pnp954 with every INC below P costing at most
  c; e zeros then the end within (e + 1) (c + 3) steps, d ones then a continuation within
  d (c + 3) plus the continuation bound, the pair test within c + 2 steps).

  zeros_endB, ones_thenB, fld_end0B, fld_end1B, outchk_end0B, outchk_end1B: Pnp954 with the bounds.
    * a3B, zeros_endB, ones_thenB, fld_end0B, fld_end1B, outchk_end0B, outchk_end1B.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1036
import found.Pnp954

namespace Found.Pnp1039

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp801 (irun1_jmp irun1_pop_cons)
open Found.Pnp779 (binV_inc lead)
open Found.Pnp802 (iinc_run)
open Found.Pnp810 (trs)
open Found.Pnp945 (FldAt D3)
open Found.Pnp946 (OutChkAt)
open Found.Pnp1036 (inc_popB addB sm)

theorem a3B (a X c : Nat) (ha : a <= c + 3) (d B : Nat) (hb : X <= d * (c + 3) + B) :
    a + X <= (d + 1) * (c + 3) + B :=
  Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_of_eq (by lib_nat))

section
variable (xs : List (List Bool)) (q : List IIns) (o k i t W E Bad : Nat) (h : FldAt q o k i t W E Bad)
  (D : D3 i t W) (P c : Nat) (hI : forall l, binV l < P -> 6 * lead l + 3 <= c)
include h D hI

theorem zeros_endB (s : Nat) : forall (e p : Nat) (x : Nat -> List Bool), binV (x i) = p -> x t = [] ->
    x W = trs (e + 1 + s) -> (forall j, j < e -> strAt xs k (p + 1 + j) = some false) ->
    strAt xs k (p + 1 + e) = none -> p + 1 + e <= P ->
    Exists fun N => Exists fun y => N <= (e + 1) * (c + 3) /\ IRuns xs q N (o + 10) x Bad y
  | 0, p, x, hx, ht, hW, _, h1, hP => by
    obtain ⟨N1, y1, b1, R1, a1, _, w1, _⟩ := inc_popB xs q o k i t W E Bad h D P c hI x ht (by rw [hx]; exact hP)
    have hW' : y1 W = true :: trs (0 + s) := by rw [w1, hW, show 0 + 1 + s = (0 + s) + 1 by lib_nat]; rfl
    have r2 := irun1_pop_cons xs q (o + 17) W E (o + 18) (o + 18) h.p17 y1 true (trs (0 + s)) hW'
    let y2 := upd y1 W (trs (0 + s))
    have y2i : y2 i = y1 i := upd_other y1 W i _ D.iW
    have r3 := irun1_rdx xs q (o + 18) k i Bad (o + 10) Bad h.r18 y2
    have b0 : strAt xs k (binV (y2 i)) = none := by rw [y2i, a1, hx]; exact h1
    rw [b0] at r3
    refine ⟨N1 + 1 + 1, y2, ?_, iruns_seq xs q _ 1 _ _ _ x y2 y2 (iruns_seq xs q _ 1 _ _ _ x y1 y2 R1 r2) r3⟩
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right b1 1) 1)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ 2) c) (Nat.le_of_eq (by lib_nat)))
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
    obtain ⟨N4, y4, b4, R4⟩ := zeros_endB s e (p + 1) y2 (by rw [y2i, a1, hx])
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

theorem ones_thenB (s B : Nat) : forall (d p : Nat) (x : Nat -> List Bool),
    binV (x i) = p -> x t = [] -> x W = trs (d + (s + 1)) ->
    (forall j, j < d -> strAt xs k (p + j) = some true) -> p + d <= P ->
    (forall y : Nat -> List Bool, binV (y i) = p + d -> y t = [] -> y W = trs (s + 1) ->
      Exists fun N => Exists fun z => N <= B /\ IRuns xs q N o y Bad z) ->
    Exists fun N => Exists fun y => N <= d * (c + 3) + B /\ IRuns xs q N o x Bad y
  | 0, p, x, hx, ht, hW, _, _, hk => match hk x (by rw [hx]; rfl) ht (by rw [hW, Nat.zero_add]) with
    | ⟨N, z, b, R⟩ => ⟨N, z, by rw [Nat.zero_mul, Nat.zero_add]; exact b, R⟩
  | d + 1, p, x, hx, ht, hW, ho, hP, hk => by
    have hW' : x W = true :: trs (d + (s + 1)) := by
      rw [hW, show d + 1 + (s + 1) = (d + (s + 1)) + 1 by lib_nat]; rfl
    have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 x true (trs (d + (s + 1))) hW'
    let x1 := upd x W (trs (d + (s + 1)))
    have x1i : x1 i = x i := upd_other x W i _ D.iW
    have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 x1
    have b0 : strAt xs k (binV (x1 i)) = some true := by
      rw [x1i, hx]; exact ho 0 (Nat.zero_lt_succ d)
    rw [b0] at r2
    obtain ⟨N3, y3, b3, R3, a3, t3, k3⟩ := iinc_run xs q (o + 2) i t h.inc1 D.it (x1 i) x1 rfl
      ((upd_other x W t _ D.tW).trans ht)
    have c3 : N3 <= c := Nat.le_trans b3 (hI (x1 i) (by
      rw [x1i, hx]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self p)
        (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le d)) p) hP)))
    have r4 := irun1_jmp xs q (o + 2 + 7) o h.j9 y3
    obtain ⟨N5, y5, b5, R5⟩ := ones_thenB s B d (p + 1) y3 (by rw [a3, binV_inc, x1i, hx]) t3
      ((k3 W D.Wi D.Wt).trans (upd_same x W _))
      (fun j hj => by rw [show p + 1 + j = p + (j + 1) by lib_nat]; exact ho (j + 1) (Nat.succ_lt_succ hj))
      (by rw [show p + 1 + d = p + (d + 1) by lib_nat]; exact hP)
      (fun y hy => by rw [show p + 1 + d = p + (d + 1) by lib_nat] at hy; exact hk y hy)
    refine ⟨1 + 1 + N3 + 1 + N5, y5, a3B _ _ c (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_right c3 3))
      d B b5, iruns_seq xs q _ _ _ _ _ x y3 y5
      (iruns_seq xs q _ 1 _ _ _ x y3 y3 (iruns_seq xs q _ _ _ _ _ x x1 y3 (iruns_seq xs q 1 1 _ _ _ x x1 x1 r1 r2) R3) r4) R5⟩

theorem fld_end0B (s d p : Nat) (x : Nat -> List Bool) (hx : binV (x i) = p) (ht : x t = [])
    (hW : x W = trs (d + (s + 1))) (ho : forall j, j < d -> strAt xs k (p + j) = some true)
    (hn : strAt xs k (p + d) = none) (hP : p + d <= P) :
    Exists fun N => Exists fun y => N <= d * (c + 3) + 2 /\ IRuns xs q N o x Bad y := by
  refine ones_thenB xs q o k i t W E Bad h D P c hI s 2 d p x hx ht hW ho hP (fun y hy ht' hW' => ?_)
  have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 y true (trs s) hW'
  let y1 := upd y W (trs s)
  have y1i : y1 i = y i := upd_other y W i _ D.iW
  have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 y1
  have b0 : strAt xs k (binV (y1 i)) = none := by rw [y1i, hy]; exact hn
  rw [b0] at r2
  exact ⟨1 + 1, y1, Nat.le_refl 2, iruns_seq xs q 1 1 _ _ _ y y1 y1 r1 r2⟩

theorem fld_end1B (e s d p : Nat) (x : Nat -> List Bool) (hx : binV (x i) = p) (ht : x t = [])
    (hW : x W = trs (d + (e + 2 + s))) (ho : forall j, j < d -> strAt xs k (p + j) = some true)
    (h0 : strAt xs k (p + d) = some false)
    (hz : forall j, j < e -> strAt xs k (p + d + 1 + j) = some false) (hn : strAt xs k (p + d + 1 + e) = none)
    (hP : p + d + 1 + e <= P) :
    Exists fun N => Exists fun y => N <= d * (c + 3) + (2 + (e + 1) * (c + 3)) /\ IRuns xs q N o x Bad y := by
  refine ones_thenB xs q o k i t W E Bad h D P c hI (e + 1 + s) _ d p x hx ht
    (by rw [hW, show e + 2 + s = e + 1 + s + 1 by lib_nat]) ho
    (Nat.le_trans (Nat.le_add_right (p + d) (1 + e))
      (Nat.le_trans (Nat.le_of_eq (show p + d + (1 + e) = p + d + 1 + e by lib_nat)) hP)) (fun y hy ht' hW' => ?_)
  have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 y true (trs (e + 1 + s)) hW'
  let y1 := upd y W (trs (e + 1 + s))
  have y1i : y1 i = y i := upd_other y W i _ D.iW
  have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 y1
  have b0 : strAt xs k (binV (y1 i)) = some false := by rw [y1i, hy]; exact h0
  rw [b0] at r2
  obtain ⟨N3, y3, b3, R3⟩ := zeros_endB xs q o k i t W E Bad h D P c hI s e (p + d) y1 (by rw [y1i, hy])
    ((upd_other y W t _ D.tW).trans ht') (upd_same y W _) hz hn hP
  exact ⟨1 + 1 + N3, y3, Nat.add_le_add_left b3 2,
    iruns_seq xs q _ _ _ _ _ y y1 y3 (iruns_seq xs q 1 1 _ _ _ y y1 y1 r1 r2) R3⟩

end

theorem outchk_end0B (xs : List (List Bool)) (q : List IIns) (o k i t Bad : Nat) (h : OutChkAt q o k i t Bad)
    (p : Nat) (ha : strAt xs k p = none) (x : Nat -> List Bool) (hx : binV (x i) = p) :
    Exists fun N => Exists fun y => N <= 1 /\ IRuns xs q N o x Bad y := by
  have r0 := irun1_rdx xs q o k i Bad (o + 1) (o + 9) h.r0 x
  rw [hx, ha] at r0
  exact ⟨1, x, Nat.le_refl 1, r0⟩

theorem outchk_end1B (P c : Nat) (hI : forall l, binV l < P -> 6 * lead l + 3 <= c)
    (xs : List (List Bool)) (q : List IIns) (o k i t Bad : Nat) (h : OutChkAt q o k i t Bad)
    (hit : Nat.beq i t = false) (p : Nat) (a : Bool) (ha : strAt xs k p = some a) (hb : strAt xs k (p + 1) = none)
    (x : Nat -> List Bool) (hx : binV (x i) = p) (ht : x t = []) (hP : p + 1 <= P) :
    Exists fun N => Exists fun y => N <= c + 2 /\ IRuns xs q N o x Bad y := by
  have l0 : binV (x i) < P := by rw [hx]; exact hP
  have r0 := irun1_rdx xs q o k i Bad (o + 1) (o + 9) h.r0 x
  rw [hx, ha] at r0
  cases a with
  | false =>
    obtain ⟨N1, y1, b1, R1, a1, _, _⟩ := iinc_run xs q (o + 1) i t h.incF hit (x i) x rfl ht
    have r2 := irun1_rdx xs q (o + 8) k i Bad (o + 17) Bad h.r8 y1
    rw [a1, binV_inc, hx, hb] at r2
    exact ⟨1 + N1 + 1, y1, Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_right (Nat.le_trans b1 (hI _ l0)) 2),
      iruns_seq xs q _ 1 _ _ _ x y1 y1 (iruns_seq xs q 1 _ _ _ _ x x y1 r0 R1) r2⟩
  | true =>
    obtain ⟨N1, y1, b1, R1, a1, _, _⟩ := iinc_run xs q (o + 9) i t h.incT hit (x i) x rfl ht
    have r2 := irun1_rdx xs q (o + 16) k i Bad (o + 17) (o + 17) h.r16 y1
    rw [a1, binV_inc, hx, hb] at r2
    exact ⟨1 + N1 + 1, y1, Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_right (Nat.le_trans b1 (hI _ l0)) 2),
      iruns_seq xs q _ 1 _ _ _ x y1 y1 (iruns_seq xs q 1 _ _ _ _ x x y1 r0 R1) r2⟩

end Found.Pnp1039

#print axioms Found.Pnp1039.a3B
#print axioms Found.Pnp1039.zeros_endB
#print axioms Found.Pnp1039.ones_thenB
#print axioms Found.Pnp1039.fld_end0B
#print axioms Found.Pnp1039.fld_end1B
#print axioms Found.Pnp1039.outchk_end0B
#print axioms Found.Pnp1039.outchk_end1B
