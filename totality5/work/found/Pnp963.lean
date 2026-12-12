/-
  T330 piece 963. found/Pnp963 -- the range check of a pc (route (a)-2, route R1: a record whose pc
  is not a place of the program must be rejected; the skip loop of Pnp847 with a read of the bit
  that opens each instruction, true for an instruction and false for the end of the code, reaches
  Ok when the counter is below the number of instructions and Bad otherwise).

  RangeAt: at o a pop of the counter (empty goes to E), at o + 1 a read of the opening bit (end of
  string or false go to Bad, true to o + 2), the INC block at o + 2 and the instruction skip at
  o + 9 with exit X, a jump back to o at X; at E a read of the opening bit (true goes to Ok, the
  others to Bad). If string k is pre ++ encP P s and the counter holds d ones, the run reaches Ok
  when d < |P| (range_in) and Bad when |P| <= d (range_out).
    * RangeAt; rd_open, rd_end, round, range_in, range_out.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp847
import found.Pnp796

namespace Found.Pnp963

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp822 (encI encP)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp801 (irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp804 (IIncChain)
open Found.Pnp810 (trs)
open Found.Pnp819 (iinc_chainA)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF)
open Found.Pnp844 (hdrB flds)
open Found.Pnp846 (ISkipAt iskip_run)
open Found.Pnp847 (encP_cons)
open Found.Pnp763 (len_app')

structure RangeAt (q : List IIns) (o k i c t cnt E X A B Pp Pq Pj Pr Ok Bad : Nat) : Prop where
  pp : inthI q o = some (.base (.pop cnt E (o + 1) (o + 1)))
  rd : inthI q (o + 1) = some (.rdx k i Bad Bad (o + 2))
  inc : IIncChain q (o + 2) i t 1
  sk : ISkipAt q (o + 9) k i c t X A B Pp Pq Pj Pr
  jb : inthI q X = some (.base (.jmp o))
  fe : inthI q E = some (.rdx k i Bad Bad Ok)

/-- A read at the start of an instruction code goes to the true exit. -/
theorem rd_open (xs : List (List Bool)) (q : List IIns) (o0 k i e z o : Nat) (h : inthI q o0 = some (.rdx k i e z o))
    (pre s : List Bool) (ins : IIns) (p : List IIns) (hk : nthS xs k = some (pre ++ encP (ins :: p) s))
    (x : Nat -> List Bool) (hx : binV (x i) = pre.length) : IRuns xs q 1 o0 x o x := by
  have r := irun1_rdx xs q o0 k i e z o h x
  rw [hx, strAt_nthS xs k _ hk] at r
  have e2 : Found.Pnp774.bitAt (pre ++ encP (ins :: p) s) pre.length = some true := by
    have := Found.Pnp796.bitAt_app_r pre (encP (ins :: p) s) 0
    rw [Nat.add_zero] at this; rw [this]; rfl
  rw [e2] at r; exact r

/-- A read at the end of a program code goes to the false exit. -/
theorem rd_end (xs : List (List Bool)) (q : List IIns) (o0 k i e z o : Nat) (h : inthI q o0 = some (.rdx k i e z o))
    (pre s : List Bool) (hk : nthS xs k = some (pre ++ encP [] s))
    (x : Nat -> List Bool) (hx : binV (x i) = pre.length) : IRuns xs q 1 o0 x z x := by
  have r := irun1_rdx xs q o0 k i e z o h x
  rw [hx, strAt_nthS xs k _ hk] at r
  have e2 : Found.Pnp774.bitAt (pre ++ encP [] s) pre.length = some false := by
    have := Found.Pnp796.bitAt_app_r pre (encP [] s) 0
    rw [Nat.add_zero] at this; rw [this]; rfl
  rw [e2] at r; exact r

section
variable (xs : List (List Bool)) (q : List IIns) (o k i c t cnt E X A B Pp Pq Pj Pr Ok Bad : Nat)
  (h : RangeAt q o k i c t cnt E X A B Pp Pq Pj Pr Ok Bad)
  (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
  (hni : Nat.beq cnt i = false) (hnc : Nat.beq cnt c = false) (hnt : Nat.beq cnt t = false)

include h hic htc hit hni hnc hnt in
/-- One round: from an instruction at the position with a nonzero counter, back at o past it. -/
theorem round (ins : IIns) (p : List IIns) (s pre : List Bool) (d : Nat) (x : Nat -> List Bool)
    (hk : nthS xs k = some (pre ++ encP (ins :: p) s)) (hx : binV (x i) = pre.length) (ht : x t = [])
    (hc : x cnt = trs (d + 1)) :
    Exists fun N => Exists fun y => IRuns xs q N o x o y /\
      binV (y i) = (pre ++ (true :: (hdrB ins ++ unAs (flds ins) []))).length /\ y t = [] /\ y cnt = trs d := by
  have r0 := irun1_pop_cons xs q o cnt E (o + 1) (o + 1) h.pp x true (trs d) hc
  let x1 := upd x cnt (trs d)
  have kx : forall r, Nat.beq r cnt = false -> x1 r = x r := fun r hr => upd_other x cnt r _ hr
  have x1i : x1 i = x i := kx i (beq_symm cnt i hni)
  have x1t : x1 t = [] := (kx t (beq_symm cnt t hnt)).trans ht
  have r1 := rd_open xs q (o + 1) k i Bad Bad (o + 2) h.rd pre s ins p hk x1 (by rw [x1i]; exact hx)
  obtain ⟨N1, y1, _, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit 1 (o + 2) (x1 i) x1 h.inc rfl x1t
  have sp := encP_cons pre s ins p
  have hk1 : nthS xs k = some ((pre ++ [true]) ++ encI ins (encP p s)) := by rw [← sp.1]; exact hk
  obtain ⟨N2, y2, _, R2, i2, t2, k2⟩ := iskip_run xs q (o + 9) k i c t X A B Pp Pq Pj Pr h.sk hic htc hit ins
    (encP p s) (pre ++ [true]) hk1 y1 (by rw [i1, x1i, hx, len_app']; rfl) t1
  have R3 := irun1_jmp xs q X o h.jb y2
  have y2c : y2 cnt = trs d := by
    rw [k2 cnt hni hnc hnt, k1 cnt hni hnt]
    exact upd_same x cnt _
  refine ⟨1 + 1 + N1 + N2 + 1, y2, ?_, ?_, t2, y2c⟩
  · exact iruns_seq xs q _ 1 o X o x y2 y2 (iruns_seq xs q _ N2 o (o + 9) X x y1 y2
      (iruns_seq xs q _ N1 o (o + 2) (o + 9) x x1 y1 (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x1 r0 r1) R1) R2) R3
  · rw [i2, sp.2.2, len_app']
    show pre.length + 1 + (hdrB ins).length + lenF (flds ins) = pre.length + (1 + (hdrB ins).length + lenF (flds ins))
    rw [Nat.add_assoc pre.length 1, Nat.add_assoc pre.length]

include h hic htc hit hni hnc hnt in
theorem range_in (s : List Bool) (p2 : List IIns) (ins : IIns) :
    forall (p1 : List IIns) (pre : List Bool) (x : Nat -> List Bool),
      nthS xs k = some (pre ++ encP (p1 ++ ins :: p2) s) -> binV (x i) = pre.length -> x t = [] ->
      x cnt = trs p1.length -> Exists fun N => Exists fun y => IRuns xs q N o x Ok y
  | [], pre, x, hk, hx, _, hc => by
    have r0 := irun1_pop_nil xs q o cnt E (o + 1) (o + 1) h.pp x hc
    have r1 := rd_open xs q E k i Bad Bad Ok h.fe pre s ins p2 hk x hx
    exact ⟨1 + 1, x, iruns_seq xs q 1 1 o E Ok x x x r0 r1⟩
  | a :: p1, pre, x, hk, hx, ht, hc => by
    obtain ⟨N1, y1, R1, i1, t1, c1⟩ := round xs q o k i c t cnt E X A B Pp Pq Pj Pr Ok Bad h hic htc hit hni hnc hnt
      a (p1 ++ ins :: p2) s pre p1.length x hk hx ht hc
    have hk2 := (encP_cons pre s a (p1 ++ ins :: p2)).2.1
    obtain ⟨N2, y2, R2⟩ := range_in s p2 ins p1 _ y1 (by rw [← hk2]; exact hk) i1 t1 c1
    exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 o o Ok x y1 y2 R1 R2⟩

include h hic htc hit hni hnc hnt in
theorem range_out (s : List Bool) :
    forall (P : List IIns) (pre : List Bool) (d : Nat) (x : Nat -> List Bool),
      nthS xs k = some (pre ++ encP P s) -> binV (x i) = pre.length -> x t = [] ->
      x cnt = trs d -> P.length <= d -> Exists fun N => Exists fun y => IRuns xs q N o x Bad y
  | [], pre, 0, x, hk, hx, _, hc, _ => by
    have r0 := irun1_pop_nil xs q o cnt E (o + 1) (o + 1) h.pp x hc
    have r1 := rd_end xs q E k i Bad Bad Ok h.fe pre s hk x hx
    exact ⟨1 + 1, x, iruns_seq xs q 1 1 o E Bad x x x r0 r1⟩
  | [], pre, d + 1, x, hk, hx, _, hc, _ => by
    have r0 := irun1_pop_cons xs q o cnt E (o + 1) (o + 1) h.pp x true (trs d) hc
    have r1 := rd_end xs q (o + 1) k i Bad Bad (o + 2) h.rd pre s hk (upd x cnt (trs d))
      (by rw [upd_other x cnt i _ (beq_symm cnt i hni)]; exact hx)
    exact ⟨1 + 1, _, iruns_seq xs q 1 1 o (o + 1) Bad x _ _ r0 r1⟩
  | _ :: _, _, 0, _, _, _, _, _, hl => absurd hl (Nat.not_succ_le_zero _)
  | a :: P, pre, d + 1, x, hk, hx, ht, hc, hl => by
    obtain ⟨N1, y1, R1, i1, t1, c1⟩ := round xs q o k i c t cnt E X A B Pp Pq Pj Pr Ok Bad h hic htc hit hni hnc hnt
      a P s pre d x hk hx ht hc
    have hk2 := (encP_cons pre s a P).2.1
    obtain ⟨N2, y2, R2⟩ := range_out s P _ d y1 (by rw [← hk2]; exact hk) i1 t1 c1 (Nat.le_of_succ_le_succ hl)
    exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 o o Bad x y1 y2 R1 R2⟩

end

end Found.Pnp963

#print axioms Found.Pnp963.rd_open
#print axioms Found.Pnp963.rd_end
#print axioms Found.Pnp963.round
#print axioms Found.Pnp963.range_in
#print axioms Found.Pnp963.range_out
