/-
  T330 piece 964. found/Pnp964 -- the range check walking the record (route (a)-2, route R1: the
  pc field of a record is walked bit by bit together with the program code, one instruction per
  one-bit; no count of the pc is needed, so a field of w ones is handled too: the walk reaches Ok
  when the pc is a place of the program and Bad otherwise).

  WalkAt: at o a read of the record bit at position i (end goes to Bad, false to E, true to
  o + 1), a pop of the field counter W at o + 1 (empty goes to Bad), the INC block of i at o + 2,
  a read of the opening bit of the program at position j (end and false go to Bad), the INC block
  of j at o + 10, the instruction skip of j at o + 17 with exit X, a jump back to o at X; at E a
  read of the opening bit (true goes to Ok, others to Bad). If the record has n ones then a zero
  and W holds n + m ones, the walk reaches Ok when n < |P|, with i advanced by n, W holding m ones
  and the other registers kept (walk_in). If the record has at least |P| ones from its position,
  the walk reaches Bad (walk_out).
    * WalkAt; wround, walk_in, walk_out.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp963

namespace Found.Pnp964

open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp822 (encI encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp801 (irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs)
open Found.Pnp804 (IIncChain)
open Found.Pnp819 (iinc_chainA)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF)
open Found.Pnp844 (hdrB flds)
open Found.Pnp846 (ISkipAt iskip_run)
open Found.Pnp847 (encP_cons)
open Found.Pnp963 (rd_open rd_end)
open Found.Pnp763 (len_app')

structure WalkAt (q : List IIns) (o k i k2 j c t W E X A B Pp Pq Pj Pr Ok Bad : Nat) : Prop where
  rr : inthI q o = some (.rdx k i Bad E (o + 1))
  pw : inthI q (o + 1) = some (.base (.pop W Bad (o + 2) (o + 2)))
  ii : IIncChain q (o + 2) i t 1
  rp : inthI q (o + 9) = some (.rdx k2 j Bad Bad (o + 10))
  ij : IIncChain q (o + 10) j t 1
  sk : ISkipAt q (o + 17) k2 j c t X A B Pp Pq Pj Pr
  jb : inthI q X = some (.base (.jmp o))
  fe : inthI q E = some (.rdx k2 j Bad Bad Ok)

section
variable (xs : List (List Bool)) (q : List IIns) (o k i k2 j c t W E X A B Pp Pq Pj Pr Ok Bad : Nat)
  (h : WalkAt q o k i k2 j c t W E X A B Pp Pq Pj Pr Ok Bad)
  (hjc : Nat.beq j c = false) (htc : Nat.beq t c = false) (hjt : Nat.beq j t = false)
  (hij : Nat.beq i j = false) (hic : Nat.beq i c = false) (hit : Nat.beq i t = false)
  (hWi : Nat.beq W i = false) (hWj : Nat.beq W j = false) (hWc : Nat.beq W c = false) (hWt : Nat.beq W t = false)

include h hjc htc hjt hij hic hit hWi hWj hWc hWt in
theorem wround (ins : IIns) (p : List IIns) (s pre : List Bool) (pos m : Nat) (x : Nat -> List Bool)
    (hk2 : nthS xs k2 = some (pre ++ encP (ins :: p) s)) (hy : binV (x j) = pre.length) (ht : x t = [])
    (hx : binV (x i) = pos) (hb : strAt xs k pos = some true) (hW : x W = trs (m + 1)) :
    Exists fun N => Exists fun y => IRuns xs q N o x o y /\
      binV (y j) = (pre ++ (true :: (hdrB ins ++ unAs (flds ins) []))).length /\ y t = [] /\ binV (y i) = pos + 1 /\
      y W = trs m /\ forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false ->
        Nat.beq r t = false -> Nat.beq r W = false -> y r = x r := by
  have r0 := irun1_rdx xs q o k i Bad E (o + 1) h.rr x
  rw [hx, hb] at r0
  have r0' := irun1_pop_cons xs q (o + 1) W Bad (o + 2) (o + 2) h.pw x true (trs m) hW
  let x1 := upd x W (trs m)
  have kx : forall r, Nat.beq r W = false -> x1 r = x r := fun r hr => upd_other x W r _ hr
  have x1i : x1 i = x i := kx i (beq_symm W i hWi)
  have x1t : x1 t = [] := (kx t (beq_symm W t hWt)).trans ht
  obtain ⟨N1, y1, _, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit 1 (o + 2) (x1 i) x1 h.ii rfl x1t
  have y1j : y1 j = x j := (k1 j (beq_symm i j hij) hjt).trans (kx j (beq_symm W j hWj))
  have r1 := rd_open xs q (o + 9) k2 j Bad Bad (o + 10) h.rp pre s ins p hk2 y1 (by rw [y1j]; exact hy)
  obtain ⟨N2, y2, _, R2, j2, t2, k2'⟩ := iinc_chainA xs q j t hjt 1 (o + 10) (y1 j) y1 h.ij rfl t1
  have y2i : y2 i = y1 i := k2' i hij hit
  have sp := encP_cons pre s ins p
  have hk1 : nthS xs k2 = some ((pre ++ [true]) ++ encI ins (encP p s)) := by rw [← sp.1]; exact hk2
  obtain ⟨N3, y3, _, R3, j3, t3, k3⟩ := iskip_run xs q (o + 17) k2 j c t X A B Pp Pq Pj Pr h.sk hjc htc hjt ins
    (encP p s) (pre ++ [true]) hk1 y2 (by rw [j2, y1j, hy, len_app']; rfl) t2
  have R4 := irun1_jmp xs q X o h.jb y3
  have fr : forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false ->
      Nat.beq r t = false -> y3 r = x1 r := fun r ri rj rc rt => by
    rw [k3 r rj rc rt, k2' r rj rt, k1 r ri rt]
  refine ⟨1 + 1 + N1 + 1 + N2 + N3 + 1, y3, ?_, ?_, t3, ?_, ?_, fun r ri rj rc rt rW => (fr r ri rj rc rt).trans (kx r rW)⟩
  · exact iruns_seq xs q _ 1 o X o x y3 y3 (iruns_seq xs q _ N3 o (o + 17) X x y2 y3
      (iruns_seq xs q _ N2 o (o + 10) (o + 17) x y1 y2 (iruns_seq xs q _ 1 o (o + 9) (o + 10) x y1 y1
        (iruns_seq xs q _ N1 o (o + 2) (o + 9) x x1 y1 (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x x1 r0 r0') R1) r1) R2) R3) R4
  · rw [j3, sp.2.2, len_app']
    show pre.length + 1 + (hdrB ins).length + lenF (flds ins) = pre.length + (1 + (hdrB ins).length + lenF (flds ins))
    rw [Nat.add_assoc pre.length 1, Nat.add_assoc pre.length]
  · rw [k3 i hij hic hit, y2i, i1, x1i, hx]
  · rw [fr W hWi hWj hWc hWt]; exact upd_same x W _

include h hjc htc hjt hij hic hit hWi hWj hWc hWt in
theorem walk_in (s : List Bool) (p2 : List IIns) (ins : IIns) (m : Nat) :
    forall (p1 : List IIns) (pre : List Bool) (pos : Nat) (x : Nat -> List Bool),
      nthS xs k2 = some (pre ++ encP (p1 ++ ins :: p2) s) -> binV (x j) = pre.length -> x t = [] ->
      binV (x i) = pos -> x W = trs (p1.length + m) -> (forall e, e < p1.length -> strAt xs k (pos + e) = some true) ->
      strAt xs k (pos + p1.length) = some false -> Exists fun N => Exists fun y => IRuns xs q N o x Ok y /\
        binV (y i) = pos + p1.length /\ y W = trs m /\ y t = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false ->
          Nat.beq r t = false -> Nat.beq r W = false -> y r = x r
  | [], pre, pos, x, hk, hy, ht, hx, hW, _, hf => by
    have r0 := irun1_rdx xs q o k i Bad E (o + 1) h.rr x
    have hf0 : strAt xs k (pos + 0) = some false := hf
    rw [hx, show pos = pos + 0 from rfl, hf0] at r0
    have r1 := rd_open xs q E k2 j Bad Bad Ok h.fe pre s ins p2 hk x hy
    refine ⟨1 + 1, x, iruns_seq xs q 1 1 o E Ok x x x r0 r1, hx, ?_, ht, fun _ _ _ _ _ _ => rfl⟩
    rw [hW]; exact congrArg trs (Nat.zero_add m)
  | a :: p1, pre, pos, x, hk, hy, ht, hx, hW, ho, hf => by
    have hb : strAt xs k pos = some true := by
      have := ho 0 (Nat.zero_lt_succ _); rw [Nat.add_zero] at this; exact this
    have hW' : x W = trs ((p1.length + m) + 1) := by
      rw [hW]; exact congrArg trs (by show p1.length + 1 + m = _; lib_nat)
    obtain ⟨N1, y1, R1, j1, t1, i1, w1, f1⟩ := wround xs q o k i k2 j c t W E X A B Pp Pq Pj Pr Ok Bad h hjc htc hjt hij hic hit hWi hWj hWc hWt
      a (p1 ++ ins :: p2) s pre pos (p1.length + m) x hk hy ht hx hb hW'
    have hk2 := (encP_cons pre s a (p1 ++ ins :: p2)).2.1
    obtain ⟨N2, y2, R2, i2, w2, t2, f2⟩ := walk_in s p2 ins m p1 _ (pos + 1) y1 (by rw [← hk2]; exact hk) j1 t1 i1 w1
      (fun e he => by
        have := ho (e + 1) (Nat.succ_lt_succ he)
        rw [show pos + 1 + e = pos + (e + 1) by rw [Nat.add_assoc, Nat.add_comm 1 e]]; exact this)
      (by rw [show pos + 1 + p1.length = pos + (p1.length + 1) by rw [Nat.add_assoc, Nat.add_comm 1]]; exact hf)
    refine ⟨N1 + N2, y2, iruns_seq xs q N1 N2 o o Ok x y1 y2 R1 R2, ?_, w2, t2,
      fun r ri rj rc rt rW => (f2 r ri rj rc rt rW).trans (f1 r ri rj rc rt rW)⟩
    rw [i2]; show pos + 1 + p1.length = pos + (p1.length + 1)
    rw [Nat.add_assoc, Nat.add_comm 1]

include h hjc htc hjt hij hic hit hWi hWj hWc hWt in
theorem walk_out (s : List Bool) :
    forall (P : List IIns) (pre : List Bool) (pos m : Nat) (x : Nat -> List Bool),
      nthS xs k2 = some (pre ++ encP P s) -> binV (x j) = pre.length -> x t = [] ->
      binV (x i) = pos -> x W = trs m -> (forall e, e < P.length -> strAt xs k (pos + e) = some true) ->
      Exists fun N => Exists fun y => IRuns xs q N o x Bad y
  | [], pre, pos, m, x, hk, hy, ht, hx, hW, _ => by
    have r0 := irun1_rdx xs q o k i Bad E (o + 1) h.rr x
    rw [hx] at r0
    cases eb : strAt xs k pos with
    | none => rw [eb] at r0; exact ⟨1, x, r0⟩
    | some b =>
      cases b with
      | false =>
        rw [eb] at r0
        have r1 := rd_end xs q E k2 j Bad Bad Ok h.fe pre s hk x hy
        exact ⟨1 + 1, x, iruns_seq xs q 1 1 o E Bad x x x r0 r1⟩
      | true =>
        rw [eb] at r0
        cases m with
        | zero =>
          have r1 := irun1_pop_nil xs q (o + 1) W Bad (o + 2) (o + 2) h.pw x hW
          exact ⟨1 + 1, x, iruns_seq xs q 1 1 o (o + 1) Bad x x x r0 r1⟩
        | succ m =>
          have r1 := irun1_pop_cons xs q (o + 1) W Bad (o + 2) (o + 2) h.pw x true (trs m) hW
          let x1 := upd x W (trs m)
          have kx : forall r, Nat.beq r W = false -> x1 r = x r := fun r hr => upd_other x W r _ hr
          have x1t : x1 t = [] := (kx t (beq_symm W t hWt)).trans ht
          obtain ⟨N1, y1, _, R1, _, _, k1⟩ := iinc_chainA xs q i t hit 1 (o + 2) (x1 i) x1 h.ii rfl x1t
          have y1j : y1 j = x j := (k1 j (beq_symm i j hij) hjt).trans (kx j (beq_symm W j hWj))
          have r2 := rd_end xs q (o + 9) k2 j Bad Bad (o + 10) h.rp pre s hk y1 (by rw [y1j]; exact hy)
          exact ⟨1 + 1 + N1 + 1, y1, iruns_seq xs q _ 1 o (o + 9) Bad x y1 y1
            (iruns_seq xs q _ N1 o (o + 2) (o + 9) x x1 y1 (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x x1 r0 r1) R1) r2⟩
  | a :: P, pre, pos, m, x, hk, hy, ht, hx, hW, ho => by
    have hb : strAt xs k pos = some true := by
      have := ho 0 (Nat.zero_lt_succ _); rw [Nat.add_zero] at this; exact this
    cases m with
    | zero =>
      have r0 := irun1_rdx xs q o k i Bad E (o + 1) h.rr x
      rw [hx, hb] at r0
      have r1 := irun1_pop_nil xs q (o + 1) W Bad (o + 2) (o + 2) h.pw x hW
      exact ⟨1 + 1, x, iruns_seq xs q 1 1 o (o + 1) Bad x x x r0 r1⟩
    | succ m =>
      obtain ⟨N1, y1, R1, j1, t1, i1, w1, _⟩ := wround xs q o k i k2 j c t W E X A B Pp Pq Pj Pr Ok Bad h hjc htc hjt hij hic hit hWi hWj hWc hWt
        a P s pre pos m x hk hy ht hx hb hW
      have hk2 := (encP_cons pre s a P).2.1
      obtain ⟨N2, y2, R2⟩ := walk_out s P _ (pos + 1) m y1 (by rw [← hk2]; exact hk) j1 t1 i1 w1
        (fun e he => by
          have := ho (e + 1) (Nat.succ_lt_succ he)
          rw [show pos + 1 + e = pos + (e + 1) by rw [Nat.add_assoc, Nat.add_comm 1 e]]; exact this)
      exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 o o Bad x y1 y2 R1 R2⟩

end

end Found.Pnp964

#print axioms Found.Pnp964.wround
#print axioms Found.Pnp964.walk_in
#print axioms Found.Pnp964.walk_out
