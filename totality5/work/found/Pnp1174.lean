/-
  T330 piece 1174. found/Pnp1174 -- the scan to the end of a program code (route (a)-2, PNP_MAP
  note 91 progress 10, step (s2b): ScanAt puts at o a read of the bit that opens an instruction
  (1 goes on, 0 is the end of the code and exits at E), a push of 1 on the instruction counter cnt
  at o + 1, an INC block at o + 2, the instruction skip with field counting (Pnp1173) at o + 9 with
  exit X, and a jump back to o at X. If string k is pre ++ encP p s and the position register holds
  |pre|, the loop reaches E with the position at |pre| + codeL p (on the 0 that ends the code), the
  ones of all fields of p pushed on c, |p| ones pushed on cnt, t empty and the other registers
  kept; steps plus 6 ones (y i) are at most costP p + |p| + 1 + 6 ones (x i)).

  sumF: the sum of all fields of a program. ScanAt, cost4, scan_run.
    * sumF, ScanAt; cost4, scan_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1173
import found.Pnp847
import found.Pnp1113

namespace Found.Pnp1174

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp822 (encI encP)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp801 (irun1_jmp irun1_push)
open Found.Pnp804 (IIncChain)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp843 (unAs lenF costF sumA)
open Found.Pnp844 (hdrB flds)
open Found.Pnp846 (ISkipAt)
open Found.Pnp847 (codeL costP encP_cons)
open Found.Pnp796 (bitAt_app_r)
open Found.Pnp763 (len_app')
open Found.Pnp831 (beq_symm)

def sumF : List IIns -> Nat
  | [] => 0
  | i :: p => sumF p + sumA (flds i)

structure ScanAt (q : List IIns) (o k i c t cnt E Bad X A B Pp Pq Pj Pr : Nat) : Prop where
  rd : inthI q o = some (.rdx k i Bad E (o + 1))
  ps : inthI q (o + 1) = some (.base (.push cnt true))
  inc : IIncChain q (o + 2) i t 1
  sk : ISkipAt q (o + 9) k i c t X A B Pp Pq Pj Pr
  jb : inthI q X = some (.base (.jmp o))

theorem cost4 (N1 N2 N3 a b d e F C L : Nat) (h1 : N1 + b <= 9 * 1 + a) (h2 : N2 + d <= F + 30 + b)
    (h3 : N3 + e <= C + L + 1 + d) : 1 + 1 + N1 + N2 + 1 + N3 + e <= F + 41 + C + (L + 1) + 1 + a := by
  have s := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  have e1' : N1 + b + (N2 + d) + (N3 + e) + 3 = (1 + 1 + N1 + N2 + 1 + N3 + e) + (b + d) := by lib_nat
  have e2' : 9 * 1 + a + (F + 30 + b) + (C + L + 1 + d) + 3 = (F + 41 + C + (L + 1) + 1 + a) + (b + d) := by lib_nat
  have s' := Nat.add_le_add_right s 3
  rw [e1', e2'] at s'
  exact Found.Pnp834.le_cancel_r _ _ _ s'

theorem scan_run (xs : List (List Bool)) (q : List IIns) (o k i c t cnt E Bad X A B Pp Pq Pj Pr : Nat)
    (h : ScanAt q o k i c t cnt E Bad X A B Pp Pq Pj Pr)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (hni : Nat.beq cnt i = false) (hnc : Nat.beq cnt c = false) (hnt : Nat.beq cnt t = false) (s : List Bool) :
    forall (p : List IIns) (pre : List Bool) (x : Nat -> List Bool), nthS xs k = some (pre ++ encP p s) ->
      binV (x i) = pre.length -> x t = [] ->
      Exists fun N => Exists fun y => N + 6 * ones (y i) <= costP p + p.length + 1 + 6 * ones (x i) /\
        IRuns xs q N o x E y /\ binV (y i) = pre.length + codeL p /\ y t = [] /\
        y c = trs (sumF p) ++ x c /\ y cnt = trs p.length ++ x cnt /\
        forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> Nat.beq r cnt = false -> y r = x r
  | [], pre, x, hk, hx, ht => by
    have R0 : IRuns xs q 1 o x E x := by
      have := irun1_rdx xs q o k i Bad E (o + 1) h.rd x
      rw [hx, strAt_nthS xs k _ hk, <- Nat.add_zero pre.length, bitAt_app_r] at this
      exact this
    exact ⟨1, x, Nat.le_refl _, R0, hx, ht, rfl, rfl, fun _ _ _ _ _ => rfl⟩
  | ins :: p1, pre, x, hk, hx, ht => by
    have R0 : IRuns xs q 1 o x (o + 1) x := by
      have := irun1_rdx xs q o k i Bad E (o + 1) h.rd x
      rw [hx, strAt_nthS xs k _ hk, <- Nat.add_zero pre.length, bitAt_app_r] at this
      exact this
    have R1 := irun1_push xs q (o + 1) cnt true h.ps x
    let x1 := upd x cnt (true :: x cnt)
    have kx : forall r, Nat.beq r cnt = false -> x1 r = x r := fun r hr => upd_other x cnt r _ hr
    have x1i : x1 i = x i := kx i (beq_symm cnt i hni)
    have x1t : x1 t = [] := (kx t (beq_symm cnt t hnt)).trans ht
    have x1c : x1 c = x c := kx c (beq_symm cnt c hnc)
    obtain ⟨N1, y1, b1, R2, i1, t1, k1⟩ := iinc_chainA xs q i t hit 1 (o + 2) (x1 i) x1 h.inc rfl x1t
    have sp := encP_cons pre s ins p1
    have hk1 : nthS xs k = some ((pre ++ [true]) ++ encI ins (encP p1 s)) := by rw [<- sp.1]; exact hk
    obtain ⟨N2, y2, b2, R3, i2, t2, c2, k2⟩ := Found.Pnp1173.iskip_runC xs q (o + 9) k i c t X A B Pp Pq Pj Pr h.sk
      hic htc hit ins (encP p1 s) (pre ++ [true]) hk1 y1 (by rw [i1, x1i, hx, len_app']; rfl) t1
    have R4 := irun1_jmp xs q X o h.jb y2
    have y2cnt : y2 cnt = true :: x cnt := by
      rw [k2 cnt hni hnc hnt, k1 cnt hni hnt]
      exact upd_same x cnt _
    have y2c : y2 c = trs (sumA (flds ins)) ++ x c := by
      rw [c2, k1 c (beq_symm i c hic) (beq_symm t c htc), x1c]
    have hk2 : nthS xs k = some ((pre ++ (true :: (hdrB ins ++ unAs (flds ins) []))) ++ encP p1 s) := by
      rw [<- sp.2.1]; exact hk
    have hpos : binV (y2 i) = (pre ++ (true :: (hdrB ins ++ unAs (flds ins) []))).length := by
      rw [i2, sp.2.2, len_app']
      show pre.length + 1 + (hdrB ins).length + lenF (flds ins) = pre.length + (1 + (hdrB ins).length + lenF (flds ins))
      rw [Nat.add_assoc pre.length 1, Nat.add_assoc pre.length]
    obtain ⟨N3, y, b3, R5, i5, t5, c5, n5, k5⟩ :=
      scan_run xs q o k i c t cnt E Bad X A B Pp Pq Pj Pr h hic htc hit hni hnc hnt s p1 _ y2 hk2 hpos t2
    refine ⟨1 + 1 + N1 + N2 + 1 + N3, y, ?_, ?_, ?_, t5, ?_, ?_, ?_⟩
    · rw [x1i] at b1
      exact cost4 N1 N2 N3 (6 * ones (x i)) (6 * ones (y1 i)) (6 * ones (y2 i)) (6 * ones (y i)) (costF (flds ins))
        (costP p1) p1.length b1 b2 b3
    · exact iruns_seq xs q _ _ o o E x y2 y
        (iruns_seq xs q _ 1 o X o x y2 y2
          (iruns_seq xs q _ _ o (o + 9) X x y1 y2
            (iruns_seq xs q _ N1 o (o + 2) (o + 9) x x1 y1 (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x x1 R0 R1) R2) R3) R4) R5
    · rw [i5, sp.2.2, Nat.add_assoc]
      rfl
    · rw [c5, y2c, Found.Pnp1113.trs_app]
      rfl
    · rw [n5, y2cnt]
      exact Found.Pnp1113.trs_app p1.length 1 (x cnt)
    · intro r ri rc rt rn
      rw [k5 r ri rc rt rn, k2 r ri rc rt, k1 r ri rt]
      exact kx r rn

end Found.Pnp1174

#print axioms Found.Pnp1174.cost4
#print axioms Found.Pnp1174.scan_run
