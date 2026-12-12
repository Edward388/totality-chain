/-
  T330 piece 847. found/Pnp847 -- skipping the first d instructions of a program code (route (a)-2,
  route R1: fetching the instruction at pc from the input string encP p, with pc as a unary
  counter).

  unAs l rest = unAs l [] ++ rest and |unAs l []| = lenF l (unAs_app, len_unAs); codeL p sums the
  code lengths 1 + |hdrB| + lenF of the instructions of p, costP p sums costF + 41. SkipsAt: at o a
  pop of the counter (empty goes to E), an INC block at o + 1 over the 1 that opens an
  instruction, the instruction skip of Pnp846 at o + 8 with exit X, and a jump back to o at X. If
  string k is pre ++ encP (p1 ++ p2) s and the counter holds |p1| ones, the loop reaches E with the
  position at |pre| + codeL p1 and the counter empty; steps plus 6 ones (y i) are at most
  costP p1 + 1 + 6 ones (x i) (skips_run).
    * codeL, costP, SkipsAt; unAs_app, len_unAs, encP_cons, skips_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp846

namespace Found.Pnp847

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp760 (unA)
open Found.Pnp822 (encI encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp804 (IIncChain)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF costF)
open Found.Pnp844 (hdrB flds encI_split)
open Found.Pnp846 (ISkipAt iskip_run)
open Found.Pnp763 (len_app')

theorem unAs_app : forall (l : List Nat) (rest : List Bool), unAs l rest = unAs l [] ++ rest
  | [], _ => rfl
  | a :: l, rest => by
    show unA a (unAs l rest) = unA a (unAs l []) ++ rest
    rw [unAs_app l rest, Found.Pnp843.unA_split.unA_app a (unAs l [] ++ rest),
      Found.Pnp843.unA_split.unA_app a (unAs l []), Found.Owf140.app_assoc']

theorem len_unAs : forall l : List Nat, (unAs l []).length = lenF l
  | [] => rfl
  | a :: l => by
    show (unA a (unAs l [])).length = a + 1 + lenF l
    rw [Found.Pnp843.len_unA, len_unAs l, Nat.add_comm]

def codeL : List IIns -> Nat
  | [] => 0
  | i :: p => 1 + (hdrB i).length + lenF (flds i) + codeL p

def costP : List IIns -> Nat
  | [] => 0
  | i :: p => costF (flds i) + 41 + costP p

theorem encP_cons (pre s : List Bool) (i : IIns) (p : List IIns) :
    pre ++ encP (i :: p) s = (pre ++ [true]) ++ encI i (encP p s) /\
    pre ++ encP (i :: p) s = (pre ++ (true :: (hdrB i ++ unAs (flds i) []))) ++ encP p s /\
    (pre ++ (true :: (hdrB i ++ unAs (flds i) []))).length = pre.length + (1 + (hdrB i).length + lenF (flds i)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Found.Owf140.app_assoc']; rfl
  · rw [Found.Owf140.app_assoc']
    show pre ++ true :: encI i (encP p s) = pre ++ (true :: (hdrB i ++ unAs (flds i) []) ++ encP p s)
    rw [encI_split, unAs_app (flds i) (encP p s), ← Found.Owf140.app_assoc']
    rfl
  · rw [len_app']
    show pre.length + ((hdrB i ++ unAs (flds i) []).length + 1) = _
    rw [len_app', len_unAs, Nat.add_comm _ 1, Nat.add_assoc 1]

structure SkipsAt (q : List IIns) (o k i c t cnt E X A B Pp Pq Pj Pr : Nat) : Prop where
  pp : inthI q o = some (.base (.pop cnt E (o + 1) (o + 1)))
  inc : IIncChain q (o + 1) i t 1
  sk : ISkipAt q (o + 8) k i c t X A B Pp Pq Pj Pr
  jb : inthI q X = some (.base (.jmp o))

theorem cost3 (N1 N2 a b d F : Nat) (h1 : N1 + b <= 9 * 1 + a) (h2 : N2 + d <= F + 30 + b) :
    1 + N1 + N2 + 1 + d <= F + 41 + a := by
  have s := Nat.add_le_add h1 h2
  have e1 : N1 + b + (N2 + d) = N1 + N2 + d + b := by lib_nat
  have e2 : 9 * 1 + a + (F + 30 + b) = F + 39 + a + b := by lib_nat
  rw [e1, e2] at s
  have s' := Nat.add_le_add_right (Found.Pnp834.le_cancel_r _ _ _ s) 2
  have e3 : N1 + N2 + d + 2 = 1 + N1 + N2 + 1 + d := by lib_nat
  have e4 : F + 39 + a + 2 = F + 41 + a := by lib_nat
  rw [e3, e4] at s'
  exact s'

theorem skips_run (xs : List (List Bool)) (q : List IIns) (o k i c t cnt E X A B Pp Pq Pj Pr : Nat)
    (h : SkipsAt q o k i c t cnt E X A B Pp Pq Pj Pr)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (hni : Nat.beq cnt i = false) (hnc : Nat.beq cnt c = false) (hnt : Nat.beq cnt t = false)
    (p2 : List IIns) (s : List Bool) :
    forall (p1 : List IIns) (pre : List Bool) (x : Nat -> List Bool), nthS xs k = some (pre ++ encP (p1 ++ p2) s) ->
      binV (x i) = pre.length -> x t = [] -> x cnt = trs p1.length ->
      Exists fun N => Exists fun y => N + 6 * ones (y i) <= costP p1 + 1 + 6 * ones (x i) /\
        IRuns xs q N o x E y /\ binV (y i) = pre.length + codeL p1 /\ y t = [] /\ y cnt = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> Nat.beq r cnt = false -> y r = x r
  | [], pre, x, _, hx, ht, hc => ⟨1, x, Nat.le_of_eq (by show 1 + 6 * ones (x i) = 0 + 1 + 6 * ones (x i); rw [Nat.zero_add]),
      irun1_pop_nil xs q o cnt E (o + 1) (o + 1) h.pp x hc, hx, ht, hc, fun _ _ _ _ _ => rfl⟩
  | ins :: p1, pre, x, hk, hx, ht, hc => by
    have r0 := irun1_pop_cons xs q o cnt E (o + 1) (o + 1) h.pp x true (trs p1.length) hc
    let x1 := upd x cnt (trs p1.length)
    have kx : forall r, Nat.beq r cnt = false -> x1 r = x r := fun r hr => upd_other x cnt r _ hr
    have x1i : x1 i = x i := kx i (beq_symm cnt i hni)
    have x1t : x1 t = [] := (kx t (beq_symm cnt t hnt)).trans ht
    obtain ⟨N1, y1, b1, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit 1 (o + 1) (x1 i) x1 h.inc rfl x1t
    have sp := encP_cons pre s ins (p1 ++ p2)
    have hk1 : nthS xs k = some ((pre ++ [true]) ++ encI ins (encP (p1 ++ p2) s)) := by rw [← sp.1]; exact hk
    obtain ⟨N2, y2, b2, R2, i2, t2, k2⟩ := iskip_run xs q (o + 8) k i c t X A B Pp Pq Pj Pr h.sk hic htc hit ins
      (encP (p1 ++ p2) s) (pre ++ [true]) hk1 y1 (by rw [i1, x1i, hx, len_app']; rfl) t1
    have R3 := irun1_jmp xs q X o h.jb y2
    have y2c : y2 cnt = trs p1.length := by
      rw [k2 cnt hni hnc hnt, k1 cnt hni hnt]
      exact upd_same x cnt _
    have hk2 : nthS xs k = some ((pre ++ (true :: (hdrB ins ++ unAs (flds ins) []))) ++ encP (p1 ++ p2) s) := by
      rw [← sp.2.1]; exact hk
    have hpos : binV (y2 i) = (pre ++ (true :: (hdrB ins ++ unAs (flds ins) []))).length := by
      rw [i2, sp.2.2, len_app']
      show pre.length + 1 + (hdrB ins).length + lenF (flds ins) = pre.length + (1 + (hdrB ins).length + lenF (flds ins))
      rw [Nat.add_assoc pre.length 1, Nat.add_assoc pre.length]
    obtain ⟨N3, y, b3, R4, i4, t4, c4, k4⟩ :=
      skips_run xs q o k i c t cnt E X A B Pp Pq Pj Pr h hic htc hit hni hnc hnt p2 s p1 _ y2 hk2 hpos t2 y2c
    refine ⟨1 + N1 + N2 + 1 + N3, y, ?_, ?_, ?_, t4, c4, ?_⟩
    · rw [x1i] at b1
      have c3 := cost3 N1 N2 (6 * ones (x i)) (6 * ones (y1 i)) (6 * ones (y2 i)) (costF (flds ins)) b1 b2
      have s := Nat.add_le_add c3 b3
      have e1 : 1 + N1 + N2 + 1 + 6 * ones (y2 i) + (N3 + 6 * ones (y i)) =
          1 + N1 + N2 + 1 + N3 + 6 * ones (y i) + 6 * ones (y2 i) := by lib_nat
      have e2 : costF (flds ins) + 41 + 6 * ones (x i) + (costP p1 + 1 + 6 * ones (y2 i)) =
          costP (ins :: p1) + 1 + 6 * ones (x i) + 6 * ones (y2 i) := by
        show _ = costF (flds ins) + 41 + costP p1 + 1 + 6 * ones (x i) + 6 * ones (y2 i)
        lib_nat
      rw [e1, e2] at s
      exact Found.Pnp834.le_cancel_r _ _ _ s
    · exact iruns_seq xs q _ _ o o E x y2 y
        (iruns_seq xs q _ 1 o X o x y2 y2
          (iruns_seq xs q _ _ o (o + 8) X x y1 y2
            (iruns_seq xs q 1 _ o (o + 1) (o + 8) x x1 y1 r0 R1) R2) R3) R4
    · rw [i4, sp.2.2, Nat.add_assoc]
      rfl
    · intro r ri rc rt rn
      rw [k4 r ri rc rt rn, k2 r ri rc rt, k1 r ri rt]
      exact kx r rn

end Found.Pnp847

#print axioms Found.Pnp847.unAs_app
#print axioms Found.Pnp847.len_unAs
#print axioms Found.Pnp847.encP_cons
#print axioms Found.Pnp847.cost3
#print axioms Found.Pnp847.skips_run
