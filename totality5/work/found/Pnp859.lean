/-
  T330 piece 859. found/Pnp859 -- branching on the kind of the fetched instruction (route (a)-2,
  route R1: after the fetch of Pnp852 the position is at the 1 that opens the instruction; three
  INC-and-read steps choose among push with bit 0, push with bit 1, pop, jmp and rdx).

  step_rd: an INC block at P and a read at P + 7 go to the exit chosen by the next bit, with the
  position one further; steps plus 6 ones (y i) at most 10 + 6 ones (x i). TagAt chains such steps
  (prefix and first tag at o, second tag at A or B, push bit at Pd). If string k is
  pre ++ encP (ins :: p) s and the position is at |pre|, the run reaches tagX ins with the position
  at |pre| + |hdrB ins| (the last header bit); steps plus 6 ones (y i) are at most 30 + 6 ones (x i)
  (tag_run).
    * tagX, TagAt; step_rd, cost_chain, tag_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp847

namespace Found.Pnp859

open Found.Pnp20 (Ins)
open Found.Pnp774 (IIns inthI binV strAt bitAt)
open Found.Pnp822 (encI encP)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp799 (IRuns iruns_seq bsel3 irun1_rdx)
open Found.Pnp804 (IIncChain)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp843 (unAs)
open Found.Pnp844 (hdrB flds encI_split)
open Found.Pnp796 (bitAt_app_r)
open Found.Pnp763 (len_app')

def tagX (Pp Pj Pr PdF PdT : Nat) : IIns -> Nat
  | .base (.push _ false) => PdF
  | .base (.push _ true) => PdT
  | .base (.pop _ _ _ _) => Pp
  | .base (.jmp _) => Pj
  | .rdx _ _ _ _ _ => Pr

theorem step_rd (xs : List (List Bool)) (q : List IIns) (P k i t z w : Nat) (hit : Nat.beq i t = false)
    (inc : IIncChain q P i t 1) (rd : inthI q (P + 7 * 1) = some (.rdx k i (P + 7 * 1) z w))
    (x : Nat -> List Bool) (ht : x t = []) (b : Bool) (hb : strAt xs k (binV (x i) + 1) = some b) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 10 + 6 * ones (x i) /\
      IRuns xs q N P x (bsel3 (some b) (P + 7 * 1) z w) y /\ binV (y i) = binV (x i) + 1 /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> y r = x r := by
  obtain ⟨N1, y, b1, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit 1 P (x i) x inc rfl ht
  have R2 := irun1_rdx xs q (P + 7 * 1) k i (P + 7 * 1) z w rd y
  rw [i1, hb] at R2
  refine ⟨N1 + 1, y, ?_, iruns_seq xs q _ 1 P _ _ x y y R1 R2, i1, t1, k1⟩
  have e : N1 + 1 + 6 * ones (y i) = N1 + 6 * ones (y i) + 1 := by lib_nat
  have e2 : 10 + 6 * ones (x i) = 9 * 1 + 6 * ones (x i) + 1 := by lib_nat
  rw [e, e2]
  exact Nat.add_le_add_right b1 1

structure TagAt (q : List IIns) (o k i t A B Pd Pp Pj Pr PdF PdT : Nat) : Prop where
  inc0 : IIncChain q o i t 1
  rd1 : inthI q (o + 7 * 1) = some (.rdx k i (o + 7 * 1) A B)
  incA : IIncChain q A i t 1
  rdA : inthI q (A + 7 * 1) = some (.rdx k i (A + 7 * 1) Pd Pp)
  incB : IIncChain q B i t 1
  rdB : inthI q (B + 7 * 1) = some (.rdx k i (B + 7 * 1) Pj Pr)
  incD : IIncChain q Pd i t 1
  rdD : inthI q (Pd + 7 * 1) = some (.rdx k i (Pd + 7 * 1) PdF PdT)

theorem cost_chain (N1 N2 a b c : Nat) (h1 : N1 + b <= 10 + a) (h2 : N2 + c <= 10 + b) : N1 + N2 + c <= 20 + a := by
  have s := Nat.add_le_add h1 h2
  have e1 : N1 + b + (N2 + c) = N1 + N2 + c + b := by lib_nat
  have e2 : 10 + a + (10 + b) = 20 + a + b := by lib_nat
  rw [e1, e2] at s
  exact Found.Pnp834.le_cancel_r _ _ _ s

theorem tag_run (xs : List (List Bool)) (q : List IIns) (o k i t A B Pd Pp Pj Pr PdF PdT : Nat)
    (h : TagAt q o k i t A B Pd Pp Pj Pr PdF PdT) (hit : Nat.beq i t = false)
    (ins : IIns) (p : List IIns) (s pre : List Bool) (hk : nthS xs k = some (pre ++ encP (ins :: p) s))
    (x : Nat -> List Bool) (hx : binV (x i) = pre.length) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 30 + 6 * ones (x i) /\
      IRuns xs q N o x (tagX Pp Pj Pr PdF PdT ins) y /\ binV (y i) = pre.length + (hdrB ins).length /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> y r = x r := by
  have hs : forall j, strAt xs k (pre.length + (j + 1)) = bitAt (hdrB ins ++ unAs (flds ins) (encP p s)) j := by
    intro j
    rw [strAt_nthS xs k _ hk]
    show bitAt (pre ++ true :: encI ins (encP p s)) (pre.length + (j + 1)) = _
    rw [bitAt_app_r, encI_split]
    rfl
  have rd_at : forall (y : Nat -> List Bool) (j : Nat), binV (y i) = pre.length + j ->
      strAt xs k (binV (y i) + 1) = bitAt (hdrB ins ++ unAs (flds ins) (encP p s)) j := by
    intro y j hy
    rw [hy, Nat.add_assoc]
    exact hs j
  have hx0 : binV (x i) = pre.length + 0 := hx
  cases ins with
  | base bb =>
    cases bb with
    | push r b =>
      obtain ⟨N1, y1, b1, R1, i1, t1, k1⟩ := step_rd xs q o k i t A B hit h.inc0 h.rd1 x ht false (rd_at x 0 hx0)
      obtain ⟨N2, y2, b2, R2, i2, t2, k2⟩ := step_rd xs q A k i t Pd Pp hit h.incA h.rdA y1 t1 false
        (rd_at y1 1 (by rw [i1, hx]))
      obtain ⟨N3, y, b3, R3, i3, t3, k3⟩ := step_rd xs q Pd k i t PdF PdT hit h.incD h.rdD y2 t2 b
        (rd_at y2 2 (by rw [i2, i1, hx]))
      have c12 := cost_chain N1 N2 _ _ _ b1 b2
      refine ⟨N1 + N2 + N3, y, ?_, ?_, ?_, t3, ?_⟩
      · have s3 := Nat.add_le_add c12 b3
        have e1 : N1 + N2 + 6 * ones (y2 i) + (N3 + 6 * ones (y i)) = N1 + N2 + N3 + 6 * ones (y i) + 6 * ones (y2 i) := by
          lib_nat
        have e2 : 20 + 6 * ones (x i) + (10 + 6 * ones (y2 i)) = 30 + 6 * ones (x i) + 6 * ones (y2 i) := by lib_nat
        rw [e1, e2] at s3
        exact Found.Pnp834.le_cancel_r _ _ _ s3
      · cases b with
        | false => exact iruns_seq xs q _ _ o Pd _ x y2 y (iruns_seq xs q _ _ o A Pd x y1 y2 R1 R2) R3
        | true => exact iruns_seq xs q _ _ o Pd _ x y2 y (iruns_seq xs q _ _ o A Pd x y1 y2 R1 R2) R3
      · rw [i3, i2, i1, hx]; rfl
      · intro r ri rt; rw [k3 r ri rt, k2 r ri rt]; exact k1 r ri rt
    | pop r e z w =>
      obtain ⟨N1, y1, b1, R1, i1, t1, k1⟩ := step_rd xs q o k i t A B hit h.inc0 h.rd1 x ht false (rd_at x 0 hx0)
      obtain ⟨N2, y, b2, R2, i2, t2, k2⟩ := step_rd xs q A k i t Pd Pp hit h.incA h.rdA y1 t1 true
        (rd_at y1 1 (by rw [i1, hx]))
      refine ⟨N1 + N2, y, Nat.le_trans (cost_chain N1 N2 _ _ _ b1 b2) (Nat.add_le_add_right (Nat.le_add_right 20 10) _),
        iruns_seq xs q _ _ o A Pp x y1 y R1 R2, by rw [i2, i1, hx]; rfl, t2, ?_⟩
      intro r ri rt; rw [k2 r ri rt]; exact k1 r ri rt
    | jmp l =>
      obtain ⟨N1, y1, b1, R1, i1, t1, k1⟩ := step_rd xs q o k i t A B hit h.inc0 h.rd1 x ht true (rd_at x 0 hx0)
      obtain ⟨N2, y, b2, R2, i2, t2, k2⟩ := step_rd xs q B k i t Pj Pr hit h.incB h.rdB y1 t1 false
        (rd_at y1 1 (by rw [i1, hx]))
      refine ⟨N1 + N2, y, Nat.le_trans (cost_chain N1 N2 _ _ _ b1 b2) (Nat.add_le_add_right (Nat.le_add_right 20 10) _),
        iruns_seq xs q _ _ o B Pj x y1 y R1 R2, by rw [i2, i1, hx]; rfl, t2, ?_⟩
      intro r ri rt; rw [k2 r ri rt]; exact k1 r ri rt
  | rdx kk ii e z w =>
    obtain ⟨N1, y1, b1, R1, i1, t1, k1⟩ := step_rd xs q o k i t A B hit h.inc0 h.rd1 x ht true (rd_at x 0 hx0)
    obtain ⟨N2, y, b2, R2, i2, t2, k2⟩ := step_rd xs q B k i t Pj Pr hit h.incB h.rdB y1 t1 true
      (rd_at y1 1 (by rw [i1, hx]))
    refine ⟨N1 + N2, y, Nat.le_trans (cost_chain N1 N2 _ _ _ b1 b2) (Nat.add_le_add_right (Nat.le_add_right 20 10) _),
      iruns_seq xs q _ _ o B Pr x y1 y R1 R2, by rw [i2, i1, hx]; rfl, t2, ?_⟩
    intro r ri rt; rw [k2 r ri rt]; exact k1 r ri rt

end Found.Pnp859

#print axioms Found.Pnp859.step_rd
#print axioms Found.Pnp859.cost_chain
#print axioms Found.Pnp859.tag_run
