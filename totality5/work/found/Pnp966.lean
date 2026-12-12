/-
  T330 piece 966. found/Pnp966 -- the range check of one record (route (a)-2, route R1: clear the
  program position, copy the field width w into the counter W, walk the pc field with the program
  code (Pnp964), then move the record position over the rest of the field and the two output bits;
  a record whose pc is a place of the program passes to the next record, a record with at least
  |P| leading ones is rejected).

  RBodyAt: clears of j and c at o and o + 1, the copy of a (w ones) into W at o + 2 with scratch
  c, the walk at o + 9 with exit R, at R a loop popping W (empty goes to D) with one INC of i and a jump back, and
  two INC of i at D with exit Done. rb_ok: a record at pos with n < |P| ones then a zero, n <= w,
  reaches Done with i at pos + w + 2 and t, W empty, a kept; rb_bad: a record with at least |P|
  leading ones reaches Bad.
    * RBodyAt; skip_rest, rb_pre, rb_ok, rb_bad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp964
import found.Pnp861
import found.Pnp850

namespace Found.Pnp966

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp804 (IIncChain)
open Found.Pnp810 (trs)
open Found.Pnp819 (iinc_chainA)
open Found.Pnp831 (beq_symm)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp964 (WalkAt walk_in walk_out)

structure RBodyAt (q : List IIns) (o k i k2 j c t W a E X A B Pp Pq Pj Pr R D Done Bad : Nat) : Prop where
  cj : ClrAt q o j (o + 1)
  cc : ClrAt q (o + 1) c (o + 2)
  du : DupAt q (o + 2) a W c
  wk : WalkAt q (o + 9) k i k2 j c t W E X A B Pp Pq Pj Pr R Bad
  pr : inthI q R = some (.base (.pop W D (R + 1) (R + 1)))
  ir : IIncChain q (R + 1) i t 1
  jr : inthI q (R + 8) = some (.base (.jmp R))
  id : IIncChain q D i t 2
  ex : Done = D + 14

theorem skip_rest (xs : List (List Bool)) (q : List IIns) (i t W R D : Nat)
    (pr : inthI q R = some (.base (.pop W D (R + 1) (R + 1)))) (ir : IIncChain q (R + 1) i t 1)
    (jr : inthI q (R + 8) = some (.base (.jmp R))) (hit : Nat.beq i t = false)
    (hWi : Nat.beq W i = false) (hWt : Nat.beq W t = false) :
    forall (m pos : Nat) (x : Nat -> List Bool), x W = trs m -> binV (x i) = pos -> x t = [] ->
      Exists fun N => Exists fun y => IRuns xs q N R x D y /\ binV (y i) = pos + m /\ y t = [] /\ y W = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r W = false -> y r = x r
  | 0, pos, x, hW, hx, ht => ⟨1, x, irun1_pop_nil xs q R W D (R + 1) (R + 1) pr x hW, hx, ht, hW, fun _ _ _ _ => rfl⟩
  | m + 1, pos, x, hW, hx, ht => by
    have r0 := irun1_pop_cons xs q R W D (R + 1) (R + 1) pr x true (trs m) hW
    let x1 := upd x W (trs m)
    have kx : forall r, Nat.beq r W = false -> x1 r = x r := fun r hr => upd_other x W r _ hr
    have x1t : x1 t = [] := (kx t (beq_symm W t hWt)).trans ht
    obtain ⟨N1, y1, _, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit 1 (R + 1) (x1 i) x1 ir rfl x1t
    have r2 := irun1_jmp xs q (R + 8) R jr y1
    have y1W : y1 W = trs m := (k1 W hWi hWt).trans (upd_same x W _)
    have y1i : binV (y1 i) = pos + 1 := by rw [i1, kx i (beq_symm W i hWi), hx]
    obtain ⟨N2, y2, R2, i2, t2, w2, k2⟩ := skip_rest xs q i t W R D pr ir jr hit hWi hWt m (pos + 1) y1 y1W y1i t1
    refine ⟨1 + N1 + 1 + N2, y2, iruns_seq xs q _ N2 R R D x y1 y2 (iruns_seq xs q _ 1 R (R + 8) R x y1 y1
      (iruns_seq xs q 1 N1 R (R + 1) (R + 8) x x1 y1 r0 R1) r2) R2, ?_, t2, w2, fun r ri rt rW => ?_⟩
    · rw [i2]; show pos + 1 + m = pos + (m + 1)
      rw [Nat.add_assoc, Nat.add_comm 1 m]
    · rw [k2 r ri rt rW, k1 r ri rt]; exact kx r rW

section
variable (xs : List (List Bool)) (q : List IIns) (o k i k2 j c t W a E X A B Pp Pq Pj Pr R D Done Bad : Nat)
  (h : RBodyAt q o k i k2 j c t W a E X A B Pp Pq Pj Pr R D Done Bad)
  (hjc : Nat.beq j c = false) (htc : Nat.beq t c = false) (hjt : Nat.beq j t = false)
  (hij : Nat.beq i j = false) (hic : Nat.beq i c = false) (hit : Nat.beq i t = false)
  (hWi : Nat.beq W i = false) (hWj : Nat.beq W j = false) (hWc : Nat.beq W c = false) (hWt : Nat.beq W t = false)
  (haW : Nat.beq a W = false) (hac : Nat.beq a c = false) (haj : Nat.beq a j = false)
  (hai : Nat.beq a i = false) (hat : Nat.beq a t = false)

include h hjc hWj hWc haW hac haj in
/-- Clear j and c and copy w ones into W. -/
theorem rb_pre (w : Nat) (x : Nat -> List Bool) (ha : x a = trs w) (hW : x W = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (o + 9) y /\ y j = [] /\ y W = trs w /\
      y a = trs w /\ forall r, Nat.beq r j = false -> Nat.beq r W = false -> Nat.beq r c = false -> y r = x r := by
  obtain ⟨y1, R1, j1, k1⟩ := clr_run xs q o j (o + 1) h.cj (x j) x rfl
  obtain ⟨y0, R0, c0, k0⟩ := clr_run xs q (o + 1) c (o + 2) h.cc (y1 c) y1 rfl
  obtain ⟨y2, R2, a2, W2, _, k2⟩ := dup_run xs q (o + 2) a W c h.du haW hac hWc w y0
    (by rw [k0 a hac, k1 a haj]; exact ha) c0
  have e9 : o + 2 + 7 = o + 9 := Nat.add_assoc o 2 7
  rw [e9] at R2
  refine ⟨_, y2, iruns_seq xs q _ _ o (o + 2) (o + 9) x y0 y2 (iruns_seq xs q _ _ o (o + 1) (o + 2) x y1 y0 R1 R0) R2,
    ?_, ?_, a2, fun r rj rW rc => ?_⟩
  · rw [k2 j (beq_symm a j haj) (beq_symm W j hWj) hjc, k0 j hjc]; exact j1
  · rw [W2, k0 W hWc, k1 W hWj, hW]; exact Found.Pnp785.app_nil' _
  · cases e : Nat.beq r a with
    | true =>
      have ra : r = a := Nat.eq_of_beq_eq_true e
      rw [ra, a2, ← ha]
    | false => rw [k2 r e rW rc, k0 r rc, k1 r rj]

include h hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat in
theorem rb_ok (s : List Bool) (p1 : List IIns) (ins : IIns) (p2 : List IIns) (w mm pos : Nat) (x : Nat -> List Bool)
    (hk2 : nthS xs k2 = some (encP (p1 ++ ins :: p2) s)) (hw : w = p1.length + mm)
    (hx : binV (x i) = pos) (ht : x t = []) (ha : x a = trs w) (hW : x W = [])
    (ho : forall e, e < p1.length -> strAt xs k (pos + e) = some true) (hf : strAt xs k (pos + p1.length) = some false) :
    Exists fun N => Exists fun y => IRuns xs q N o x Done y /\ binV (y i) = pos + (w + 2) /\ y t = [] /\
      y W = [] /\ y a = trs w /\
      forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false -> Nat.beq r t = false ->
        Nat.beq r W = false -> y r = x r := by
  obtain ⟨N1, y1, R1, j1, W1, a1, k1⟩ := rb_pre xs q o k i k2 j c t W a E X A B Pp Pq Pj Pr R D Done Bad h
    hjc hWj hWc haW hac haj w x ha hW
  have y1i : binV (y1 i) = pos := by rw [k1 i hij (beq_symm W i hWi) hic]; exact hx
  have y1t : y1 t = [] := by rw [k1 t (beq_symm j t hjt) (beq_symm W t hWt) htc]; exact ht
  obtain ⟨N2, y2, R2, i2, w2, t2, k2'⟩ := walk_in xs q (o + 9) k i k2 j c t W E X A B Pp Pq Pj Pr R Bad h.wk
    hjc htc hjt hij hic hit hWi hWj hWc hWt s p2 ins mm p1 [] pos y1 hk2 (by rw [j1]; rfl) y1t y1i
    (by rw [W1, hw]) ho hf
  obtain ⟨N3, y3, R3, i3, t3, w3, k3⟩ := skip_rest xs q i t W R D h.pr h.ir h.jr hit hWi hWt mm (pos + p1.length) y2 w2 i2 t2
  obtain ⟨N4, y4, _, R4, i4, t4, k4⟩ := iinc_chainA xs q i t hit 2 D (y3 i) y3 h.id rfl t3
  have e14 : D + 7 * 2 = Done := h.ex.symm
  rw [e14] at R4
  have fr : forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false -> Nat.beq r t = false ->
      Nat.beq r W = false -> y4 r = y1 r := fun r ri rj rc rt rW => by
    rw [k4 r ri rt, k3 r ri rt rW, k2' r ri rj rc rt rW]
  refine ⟨N1 + N2 + N3 + N4, y4, iruns_seq xs q _ N4 o D Done x y3 y4 (iruns_seq xs q _ N3 o R D x y2 y3
    (iruns_seq xs q N1 N2 o (o + 9) R x y1 y2 R1 R2) R3) R4, ?_, t4, ?_, ?_, ?_⟩
  · rw [i4, i3, hw]
    show pos + p1.length + mm + 2 = pos + (p1.length + mm + 2)
    lib_nat
  · rw [k4 W hWi hWt, w3]
  · rw [fr a hai haj hac hat haW]; exact a1
  · intro r ri rj rc rt rW
    rw [fr r ri rj rc rt rW]; exact k1 r rj rW rc

include h hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj in
theorem rb_bad (s : List Bool) (P : List IIns) (w pos : Nat) (x : Nat -> List Bool)
    (hk2 : nthS xs k2 = some (encP P s)) (hx : binV (x i) = pos) (ht : x t = []) (ha : x a = trs w)
    (hW : x W = []) (ho : forall e, e < P.length -> strAt xs k (pos + e) = some true) :
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y := by
  obtain ⟨N1, y1, R1, j1, W1, _, k1⟩ := rb_pre xs q o k i k2 j c t W a E X A B Pp Pq Pj Pr R D Done Bad h
    hjc hWj hWc haW hac haj w x ha hW
  have y1i : binV (y1 i) = pos := by rw [k1 i hij (beq_symm W i hWi) hic]; exact hx
  have y1t : y1 t = [] := by rw [k1 t (beq_symm j t hjt) (beq_symm W t hWt) htc]; exact ht
  obtain ⟨N2, y2, R2⟩ := walk_out xs q (o + 9) k i k2 j c t W E X A B Pp Pq Pj Pr R Bad h.wk
    hjc htc hjt hij hic hit hWi hWj hWc hWt s P [] pos w y1 hk2 (by rw [j1]; rfl) y1t y1i W1 ho
  exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 o (o + 9) Bad x y1 y2 R1 R2⟩

end

end Found.Pnp966

#print axioms Found.Pnp966.skip_rest
#print axioms Found.Pnp966.rb_pre
#print axioms Found.Pnp966.rb_ok
#print axioms Found.Pnp966.rb_bad
