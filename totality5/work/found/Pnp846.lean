/-
  T330 piece 846. found/Pnp846 -- skipping one instruction of a program code (route (a)-2, route
  R1: two tag reads choose one of four skip paths, push, pop, jmp and rdx).

  two_branch: a read of the first header bit at o goes to M, one INC block at M, a read of the
  second header bit at M + 7 goes to the path Pz of Pnp844 with cI = |hb| + 1 INC blocks over the
  rest of the header b1 :: b2 :: hb. ISkipAt lays out the two reads and four paths (push: 2 INC
  blocks and 1 field; pop: 1 and 4; jmp: 1 and 1; rdx: 1 and 5). From the position at |pre| in the
  string pre ++ encI ins rest, the run reaches X with the position at
  |pre| + |hdrB ins| + lenF (flds ins); steps plus 6 ones (y i) are at most
  costF (flds ins) + 30 + 6 ones (x i) (iskip_run).
    * ISkipAt; bit_hdr1, bit_hdr2, two_branch, cost_hb, iskip_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp844

namespace Found.Pnp846

open Found.Pnp20 (Ins)
open Found.Pnp774 (IIns inthI binV strAt bitAt)
open Found.Pnp822 (encI)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp799 (IRuns iruns_seq bsel3 irun1_rdx)
open Found.Pnp804 (IIncChain)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp843 (unAs lenF costF)
open Found.Pnp844 (hdrB flds PathAt encI_split path_run)
open Found.Pnp796 (bitAt_app_r)
open Found.Pnp763 (len_app')

theorem bit_hdr1 (pre rest : List Bool) (b1 b2 : Bool) (hb : List Bool) (l : List Nat) :
    bitAt (pre ++ ((b1 :: b2 :: hb) ++ unAs l rest)) (pre.length + 0) = some b1 := by
  rw [bitAt_app_r]; rfl

theorem bit_hdr2 (pre rest : List Bool) (b1 b2 : Bool) (hb : List Bool) (l : List Nat) :
    bitAt (pre ++ ((b1 :: b2 :: hb) ++ unAs l rest)) (pre.length + 1) = some b2 := by
  rw [bitAt_app_r]; rfl

theorem two_branch (xs : List (List Bool)) (q : List IIns) (o k i c t X z1 w1 z2 w2 : Nat)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (b1 b2 : Bool) (hb : List Bool) (l : List Nat) (rest pre : List Bool)
    (r1 : inthI q o = some (.rdx k i o z1 w1))
    (inc : IIncChain q (bsel3 (some b1) o z1 w1) i t 1)
    (r2 : inthI q (bsel3 (some b1) o z1 w1 + 7) = some (.rdx k i (bsel3 (some b1) o z1 w1 + 7) z2 w2))
    (pz : PathAt q (bsel3 (some b2) (bsel3 (some b1) o z1 w1 + 7) z2 w2) k i c t X (hb.length + 1) l.length)
    (hk : nthS xs k = some (pre ++ ((b1 :: b2 :: hb) ++ unAs l rest))) (x : Nat -> List Bool)
    (hx : binV (x i) = pre.length) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 9 * (hb.length + 1) + costF l + 12 + 6 * ones (x i) /\
      IRuns xs q N o x X y /\ binV (y i) = pre.length + (hb.length + 2) + lenF l /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x r := by
  let M := bsel3 (some b1) o z1 w1
  have R0 : IRuns xs q 1 o x M x := by
    have := irun1_rdx xs q o k i o z1 w1 r1 x
    rw [hx, strAt_nthS xs k _ hk, ← Nat.add_zero pre.length, bit_hdr1] at this
    exact this
  obtain ⟨N1, y1, b1', R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit 1 M (x i) x inc rfl ht
  have R2 : IRuns xs q 1 (M + 7 * 1) y1 (bsel3 (some b2) (M + 7) z2 w2) y1 := by
    have := irun1_rdx xs q (M + 7) k i (M + 7) z2 w2 r2 y1
    rw [i1, hx, strAt_nthS xs k _ hk, bit_hdr2] at this
    exact this
  have hk' : nthS xs k = some ((pre ++ (b1 :: b2 :: hb)) ++ unAs l rest) := by
    rw [Found.Owf140.app_assoc']; exact hk
  have hpos : binV (y1 i) + (hb.length + 1) = (pre ++ (b1 :: b2 :: hb)).length := by
    rw [i1, hx, len_app']
    show pre.length + 1 + (hb.length + 1) = pre.length + (hb.length + 1 + 1)
    rw [Nat.add_assoc, Nat.add_comm 1 (hb.length + 1)]
  obtain ⟨N3, y, b3, R3, i3, t3, k3⟩ :=
    path_run xs q _ k i c t X (hb.length + 1) hic htc hit l rest (pre ++ (b1 :: b2 :: hb)) pz hk' y1 hpos t1
  refine ⟨1 + N1 + 1 + N3, y, ?_, ?_, ?_, t3, ?_⟩
  · have s := Nat.add_le_add b1' b3
    have e1 : N1 + 6 * ones (y1 i) + (N3 + 6 * ones (y i)) = N1 + N3 + 6 * ones (y i) + 6 * ones (y1 i) := by lib_nat
    have e2 : 9 * 1 + 6 * ones (x i) + (9 * (hb.length + 1) + costF l + 1 + 6 * ones (y1 i)) =
        9 * (hb.length + 1) + costF l + 10 + 6 * ones (x i) + 6 * ones (y1 i) := by lib_nat
    rw [e1, e2] at s
    have s' := Nat.add_le_add_right (Found.Pnp834.le_cancel_r _ _ _ s) 2
    have e3 : N1 + N3 + 6 * ones (y i) + 2 = 1 + N1 + 1 + N3 + 6 * ones (y i) := by lib_nat
    have e4 : 9 * (hb.length + 1) + costF l + 10 + 6 * ones (x i) + 2 = 9 * (hb.length + 1) + costF l + 12 + 6 * ones (x i) := by
      lib_nat
    rw [e3, e4] at s'
    exact s'
  · exact iruns_seq xs q _ _ o (bsel3 (some b2) (M + 7) z2 w2) X x y1 y
      (iruns_seq xs q _ 1 o (M + 7 * 1) _ x y1 y1 (iruns_seq xs q 1 N1 o M (M + 7 * 1) x x y1 R0 R1) R2) R3
  · rw [i3, len_app']
    rfl
  · intro r ri rc rt
    rw [k3 r ri rc rt]
    exact k1 r ri rt

structure ISkipAt (q : List IIns) (o k i c t X A B Pp Pq Pj Pr : Nat) : Prop where
  rd1 : inthI q o = some (.rdx k i o A B)
  incA : IIncChain q A i t 1
  rdA : inthI q (A + 7) = some (.rdx k i (A + 7) Pp Pq)
  incB : IIncChain q B i t 1
  rdB : inthI q (B + 7) = some (.rdx k i (B + 7) Pj Pr)
  pP : PathAt q Pp k i c t X 2 1
  pQ : PathAt q Pq k i c t X 1 4
  pJ : PathAt q Pj k i c t X 1 1
  pR : PathAt q Pr k i c t X 1 5

theorem cost_hb (h c a N : Nat) (hh : h <= 1) (hN : N <= 9 * (h + 1) + c + 12 + a) : N <= c + 30 + a := by
  have h1 : 9 * (h + 1) <= 18 := by
    have := Nat.mul_le_mul_left 9 (Nat.add_le_add_right hh 1)
    exact this
  have e : c + 30 + a = 18 + c + 12 + a := by lib_nat
  rw [e]
  exact Nat.le_trans hN (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h1 c) 12) a)

theorem iskip_run (xs : List (List Bool)) (q : List IIns) (o k i c t X A B Pp Pq Pj Pr : Nat)
    (h : ISkipAt q o k i c t X A B Pp Pq Pj Pr)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (ins : IIns) (rest pre : List Bool) (hk : nthS xs k = some (pre ++ encI ins rest)) (x : Nat -> List Bool)
    (hx : binV (x i) = pre.length) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= costF (flds ins) + 30 + 6 * ones (x i) /\
      IRuns xs q N o x X y /\ binV (y i) = pre.length + (hdrB ins).length + lenF (flds ins) /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x r := by
  rw [encI_split] at hk
  cases ins with
  | base b =>
    cases b with
    | push r bb =>
      obtain ⟨N, y, bd, R, p, t', kk⟩ := two_branch xs q o k i c t X A B Pp Pq hic htc hit false false [bb] [r] rest pre
        h.rd1 h.incA h.rdA h.pP hk x hx ht
      exact ⟨N, y, cost_hb 1 _ _ _ (Nat.le_refl 1) bd, R, p, t', kk⟩
    | pop r e z w =>
      obtain ⟨N, y, bd, R, p, t', kk⟩ := two_branch xs q o k i c t X A B Pp Pq hic htc hit false true [] [r, e, z, w] rest pre
        h.rd1 h.incA h.rdA h.pQ hk x hx ht
      exact ⟨N, y, cost_hb 0 _ _ _ (Nat.zero_le 1) bd, R, p, t', kk⟩
    | jmp l =>
      obtain ⟨N, y, bd, R, p, t', kk⟩ := two_branch xs q o k i c t X A B Pj Pr hic htc hit true false [] [l] rest pre
        h.rd1 h.incB h.rdB h.pJ hk x hx ht
      exact ⟨N, y, cost_hb 0 _ _ _ (Nat.zero_le 1) bd, R, p, t', kk⟩
  | rdx kk ii e z w =>
    obtain ⟨N, y, bd, R, p, t', kp⟩ := two_branch xs q o k i c t X A B Pj Pr hic htc hit true true [] [kk, ii, e, z, w] rest pre
      h.rd1 h.incB h.rdB h.pR hk x hx ht
    exact ⟨N, y, cost_hb 0 _ _ _ (Nat.zero_le 1) bd, R, p, t', kp⟩

end Found.Pnp846

#print axioms Found.Pnp846.bit_hdr1
#print axioms Found.Pnp846.bit_hdr2
#print axioms Found.Pnp846.two_branch
#print axioms Found.Pnp846.cost_hb
#print axioms Found.Pnp846.iskip_run
