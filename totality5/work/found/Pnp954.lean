/-
  T330 piece 954. found/Pnp954 -- a record cut short by the end of the string is rejected (route
  (a)-2, route R1: the reads of the field loop of Pnp945 and the pair test of Pnp946 go to Bad past
  the end of the string; so a certificate string that ends inside a record makes the format test
  reach Bad).

  zeros_end: in the zero loop, e zeros and then the end of the string give Bad. fld_end0: d ones
  and then the end give Bad; fld_end1: d ones, a zero, e zeros and then the end give Bad (W holding
  enough ones). outchk_end0, outchk_end1: the pair test reaches Bad when its first bit, or its
  second bit, is past the end.
    * zeros_end, ones_then, fld_end0, fld_end1, outchk_end0, outchk_end1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp946

namespace Found.Pnp954

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp801 (irun1_jmp irun1_pop_cons)
open Found.Pnp779 (binV_inc)
open Found.Pnp802 (iinc_run)
open Found.Pnp810 (trs)
open Found.Pnp945 (FldAt D3 inc_pop)
open Found.Pnp946 (OutChkAt)

section
variable (xs : List (List Bool)) (q : List IIns) (o k i t W E Bad : Nat) (h : FldAt q o k i t W E Bad)
  (D : D3 i t W)
include h D

theorem zeros_end (s : Nat) : forall (e p : Nat) (x : Nat -> List Bool), binV (x i) = p -> x t = [] ->
    x W = trs (e + 1 + s) -> (forall j, j < e -> strAt xs k (p + 1 + j) = some false) ->
    strAt xs k (p + 1 + e) = none ->
    Exists fun N => Exists fun y => IRuns xs q N (o + 10) x Bad y
  | 0, p, x, hx, ht, hW, _, h1 => by
    obtain ⟨N1, y1, R1, a1, _, w1, _⟩ := inc_pop xs q o k i t W E Bad h D x ht
    have hW' : y1 W = true :: trs (0 + s) := by rw [w1, hW, show 0 + 1 + s = (0 + s) + 1 by lib_nat]; rfl
    have r2 := irun1_pop_cons xs q (o + 17) W E (o + 18) (o + 18) h.p17 y1 true (trs (0 + s)) hW'
    let y2 := upd y1 W (trs (0 + s))
    have y2i : y2 i = y1 i := upd_other y1 W i _ D.iW
    have r3 := irun1_rdx xs q (o + 18) k i Bad (o + 10) Bad h.r18 y2
    have b0 : strAt xs k (binV (y2 i)) = none := by rw [y2i, a1, hx]; exact h1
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
    obtain ⟨N4, y4, R4⟩ := zeros_end s e (p + 1) y2 (by rw [y2i, a1, hx])
      ((upd_other y1 W t _ D.tW).trans t1) (upd_same y1 W _)
      (fun j hj => by
        rw [show p + 1 + 1 + j = p + 1 + (j + 1) by lib_nat]
        exact hz (j + 1) (Nat.succ_lt_succ hj))
      (by rw [show p + 1 + 1 + e = p + 1 + (e + 1) by lib_nat]; exact h1)
    exact ⟨N1 + 1 + 1 + N4, y4, iruns_seq xs q _ _ _ _ _ x y2 y4
      (iruns_seq xs q _ 1 _ _ _ x y2 y2 (iruns_seq xs q _ 1 _ _ _ x y1 y2 R1 r2) r3) R4⟩

/-- d ones, then a bit b0 at p + d read with W still nonempty: the common descent of the end lemmas. -/
theorem ones_then (s : Nat) (P : Nat -> (Nat -> List Bool) -> Prop) : forall (d p : Nat) (x : Nat -> List Bool),
    binV (x i) = p -> x t = [] -> x W = trs (d + (s + 1)) ->
    (forall j, j < d -> strAt xs k (p + j) = some true) ->
    (forall y : Nat -> List Bool, binV (y i) = p + d -> y t = [] -> y W = trs (s + 1) ->
      Exists fun N => Exists fun z => IRuns xs q N o y Bad z) ->
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y
  | 0, p, x, hx, ht, hW, _, hk => hk x (by rw [hx]; rfl) ht (by rw [hW, Nat.zero_add])
  | d + 1, p, x, hx, ht, hW, ho, hk => by
    have hW' : x W = true :: trs (d + (s + 1)) := by
      rw [hW, show d + 1 + (s + 1) = (d + (s + 1)) + 1 by lib_nat]; rfl
    have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 x true (trs (d + (s + 1))) hW'
    let x1 := upd x W (trs (d + (s + 1)))
    have x1i : x1 i = x i := upd_other x W i _ D.iW
    have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 x1
    have b0 : strAt xs k (binV (x1 i)) = some true := by
      rw [x1i, hx]; exact ho 0 (Nat.zero_lt_succ d)
    rw [b0] at r2
    obtain ⟨N3, y3, _, R3, a3, t3, k3⟩ := iinc_run xs q (o + 2) i t h.inc1 D.it (x1 i) x1 rfl
      ((upd_other x W t _ D.tW).trans ht)
    have r4 := irun1_jmp xs q (o + 2 + 7) o h.j9 y3
    obtain ⟨N5, y5, R5⟩ := ones_then s P d (p + 1) y3 (by rw [a3, binV_inc, x1i, hx]) t3
      ((k3 W D.Wi D.Wt).trans (upd_same x W _))
      (fun j hj => by rw [show p + 1 + j = p + (j + 1) by lib_nat]; exact ho (j + 1) (Nat.succ_lt_succ hj))
      (fun y hy => by rw [show p + 1 + d = p + (d + 1) by lib_nat] at hy; exact hk y hy)
    exact ⟨1 + 1 + N3 + 1 + N5, y5, iruns_seq xs q _ _ _ _ _ x y3 y5
      (iruns_seq xs q _ 1 _ _ _ x y3 y3 (iruns_seq xs q _ _ _ _ _ x x1 y3 (iruns_seq xs q 1 1 _ _ _ x x1 x1 r1 r2) R3) r4) R5⟩

theorem fld_end0 (s d p : Nat) (x : Nat -> List Bool) (hx : binV (x i) = p) (ht : x t = [])
    (hW : x W = trs (d + (s + 1))) (ho : forall j, j < d -> strAt xs k (p + j) = some true)
    (hn : strAt xs k (p + d) = none) :
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y := by
  refine ones_then xs q o k i t W E Bad h D s (fun _ _ => True) d p x hx ht hW ho (fun y hy ht' hW' => ?_)
  have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 y true (trs s) hW'
  let y1 := upd y W (trs s)
  have y1i : y1 i = y i := upd_other y W i _ D.iW
  have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 y1
  have b0 : strAt xs k (binV (y1 i)) = none := by rw [y1i, hy]; exact hn
  rw [b0] at r2
  exact ⟨1 + 1, y1, iruns_seq xs q 1 1 _ _ _ y y1 y1 r1 r2⟩

theorem fld_end1 (e s d p : Nat) (x : Nat -> List Bool) (hx : binV (x i) = p) (ht : x t = [])
    (hW : x W = trs (d + (e + 2 + s))) (ho : forall j, j < d -> strAt xs k (p + j) = some true)
    (h0 : strAt xs k (p + d) = some false)
    (hz : forall j, j < e -> strAt xs k (p + d + 1 + j) = some false) (hn : strAt xs k (p + d + 1 + e) = none) :
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y := by
  refine ones_then xs q o k i t W E Bad h D (e + 1 + s) (fun _ _ => True) d p x hx ht
    (by rw [hW, show e + 2 + s = e + 1 + s + 1 by lib_nat]) ho (fun y hy ht' hW' => ?_)
  have r1 := irun1_pop_cons xs q o W E (o + 1) (o + 1) h.p0 y true (trs (e + 1 + s)) hW'
  let y1 := upd y W (trs (e + 1 + s))
  have y1i : y1 i = y i := upd_other y W i _ D.iW
  have r2 := irun1_rdx xs q (o + 1) k i Bad (o + 10) (o + 2) h.r1 y1
  have b0 : strAt xs k (binV (y1 i)) = some false := by rw [y1i, hy]; exact h0
  rw [b0] at r2
  obtain ⟨N3, y3, R3⟩ := zeros_end xs q o k i t W E Bad h D s e (p + d) y1 (by rw [y1i, hy])
    ((upd_other y W t _ D.tW).trans ht') (upd_same y W _) hz hn
  exact ⟨1 + 1 + N3, y3, iruns_seq xs q _ _ _ _ _ y y1 y3 (iruns_seq xs q 1 1 _ _ _ y y1 y1 r1 r2) R3⟩

end

theorem outchk_end0 (xs : List (List Bool)) (q : List IIns) (o k i t Bad : Nat) (h : OutChkAt q o k i t Bad)
    (p : Nat) (ha : strAt xs k p = none) (x : Nat -> List Bool) (hx : binV (x i) = p) :
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y := by
  have r0 := irun1_rdx xs q o k i Bad (o + 1) (o + 9) h.r0 x
  rw [hx, ha] at r0
  exact ⟨1, x, r0⟩

theorem outchk_end1 (xs : List (List Bool)) (q : List IIns) (o k i t Bad : Nat) (h : OutChkAt q o k i t Bad)
    (hit : Nat.beq i t = false) (p : Nat) (a : Bool) (ha : strAt xs k p = some a) (hb : strAt xs k (p + 1) = none)
    (x : Nat -> List Bool) (hx : binV (x i) = p) (ht : x t = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y := by
  have r0 := irun1_rdx xs q o k i Bad (o + 1) (o + 9) h.r0 x
  rw [hx, ha] at r0
  cases a with
  | false =>
    obtain ⟨N1, y1, _, R1, a1, _, _⟩ := iinc_run xs q (o + 1) i t h.incF hit (x i) x rfl ht
    have r2 := irun1_rdx xs q (o + 8) k i Bad (o + 17) Bad h.r8 y1
    rw [a1, binV_inc, hx, hb] at r2
    exact ⟨1 + N1 + 1, y1, iruns_seq xs q _ 1 _ _ _ x y1 y1 (iruns_seq xs q 1 _ _ _ _ x x y1 r0 R1) r2⟩
  | true =>
    obtain ⟨N1, y1, _, R1, a1, _, _⟩ := iinc_run xs q (o + 9) i t h.incT hit (x i) x rfl ht
    have r2 := irun1_rdx xs q (o + 16) k i Bad (o + 17) (o + 17) h.r16 y1
    rw [a1, binV_inc, hx, hb] at r2
    exact ⟨1 + N1 + 1, y1, iruns_seq xs q _ 1 _ _ _ x y1 y1 (iruns_seq xs q 1 _ _ _ _ x x y1 r0 R1) r2⟩

end Found.Pnp954

#print axioms Found.Pnp954.zeros_end
#print axioms Found.Pnp954.ones_then
#print axioms Found.Pnp954.fld_end0
#print axioms Found.Pnp954.fld_end1
#print axioms Found.Pnp954.outchk_end0
#print axioms Found.Pnp954.outchk_end1
