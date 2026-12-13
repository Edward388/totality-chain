/-
  T330 piece 1173. found/Pnp1173 -- skipping one instruction while counting the ones of its fields
  (route (a)-2, PNP_MAP note 91 progress 10, step (s2b): the path, two-branch and instruction skips
  of Pnp844 and Pnp846 with the field register c tracked: after the skip, c holds the sum of the
  fields of the instruction in unary on top of its old value; this is the measure of the code that
  the scan to the end of the code collects for the pre-check).

  path_runC, two_branchC, iskip_runC.
    * path_runC, two_branchC, iskip_runC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp846

namespace Found.Pnp1173

open Found.Pnp20 (Ins)
open Found.Pnp774 (IIns inthI binV strAt bitAt)
open Found.Pnp822 (encI)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp799 (IRuns iruns_seq bsel3 irun1_rdx)
open Found.Pnp801 (irun1_jmp)
open Found.Pnp804 (IIncChain)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp843 (unAs lenF costF sumA FieldsAt fields_run)
open Found.Pnp844 (hdrB flds PathAt encI_split)
open Found.Pnp846 (ISkipAt bit_hdr1 bit_hdr2 cost_hb)
open Found.Pnp796 (bitAt_app_r)
open Found.Pnp763 (len_app')
open Found.Pnp335 (beq_symm)

theorem path_runC (xs : List (List Bool)) (q : List IIns) (P k i c t X cI : Nat)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (l : List Nat) (rest pre : List Bool) (h : PathAt q P k i c t X cI l.length)
    (hk : nthS xs k = some (pre ++ unAs l rest)) (x : Nat -> List Bool) (hx : binV (x i) + cI = pre.length)
    (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 9 * cI + costF l + 1 + 6 * ones (x i) /\
      IRuns xs q N P x X y /\ binV (y i) = pre.length + lenF l /\ y t = [] /\ y c = trs (sumA l) ++ x c /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit cI P (x i) x h.ch rfl ht
  obtain ⟨N2, y2, b2, R2, i2, c2, t2, k2⟩ :=
    fields_run xs q k i c t hic htc hit rest l (P + 7 * cI) pre y1 h.fl hk (by rw [i1]; exact hx) t1
  have R3 := irun1_jmp xs q (P + 7 * cI + 17 * l.length) X h.jx y2
  refine ⟨N1 + N2 + 1, y2, ?_, iruns_seq xs q _ 1 P _ X x y2 y2 (iruns_seq xs q _ _ P (P + 7 * cI) _ x y1 y2 R1 R2) R3,
    i2, t2, by rw [c2, k1 c (by rw [beq_symm]; exact hic) (by rw [beq_symm]; exact htc)], ?_⟩
  · have s := Nat.add_le_add b1 b2
    have e1 : N1 + 6 * ones (y1 i) + (N2 + 6 * ones (y2 i)) = N1 + N2 + 6 * ones (y2 i) + 6 * ones (y1 i) := by lib_nat
    have e2 : 9 * cI + 6 * ones (x i) + (costF l + 6 * ones (y1 i)) =
        9 * cI + costF l + 6 * ones (x i) + 6 * ones (y1 i) := by lib_nat
    rw [e1, e2] at s
    have s' := Nat.add_le_add_right (Found.Pnp834.le_cancel_r _ _ _ s) 1
    have e3 : N1 + N2 + 6 * ones (y2 i) + 1 = N1 + N2 + 1 + 6 * ones (y2 i) := by lib_nat
    have e4 : 9 * cI + costF l + 6 * ones (x i) + 1 = 9 * cI + costF l + 1 + 6 * ones (x i) := by lib_nat
    rw [e3, e4] at s'
    exact s'
  · intro r ri rc rt
    rw [k2 r ri rc rt]
    exact k1 r ri rt

theorem two_branchC (xs : List (List Bool)) (q : List IIns) (o k i c t X z1 w1 z2 w2 : Nat)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (b1 b2 : Bool) (hb : List Bool) (l : List Nat) (rest pre : List Bool)
    (r1 : inthI q o = some (.rdx k i o z1 w1))
    (inc : IIncChain q (bsel3 (some b1) o z1 w1) i t 1)
    (r2 : inthI q (bsel3 (some b1) o z1 w1 + 7) = some (.rdx k i (bsel3 (some b1) o z1 w1 + 7) z2 w2))
    (pz : PathAt q (bsel3 (some b2) (bsel3 (some b1) o z1 w1 + 7) z2 w2) k i c t X (hb.length + 1) l.length)
    (hk : nthS xs k = some (pre ++ ((b1 :: b2 :: hb) ++ unAs l rest))) (x : Nat -> List Bool)
    (hx : binV (x i) = pre.length) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 9 * (hb.length + 1) + costF l + 12 + 6 * ones (x i) /\
      IRuns xs q N o x X y /\ binV (y i) = pre.length + (hb.length + 2) + lenF l /\ y t = [] /\ y c = trs (sumA l) ++ x c /\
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
  obtain ⟨N3, y, b3, R3, i3, t3, c3, k3⟩ :=
    path_runC xs q _ k i c t X (hb.length + 1) hic htc hit l rest (pre ++ (b1 :: b2 :: hb)) pz hk' y1 hpos t1
  refine ⟨1 + N1 + 1 + N3, y, ?_, ?_, ?_, t3, by rw [c3, k1 c (by rw [beq_symm]; exact hic) (by rw [beq_symm]; exact htc)], ?_⟩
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

theorem iskip_runC (xs : List (List Bool)) (q : List IIns) (o k i c t X A B Pp Pq Pj Pr : Nat)
    (h : ISkipAt q o k i c t X A B Pp Pq Pj Pr)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (ins : IIns) (rest pre : List Bool) (hk : nthS xs k = some (pre ++ encI ins rest)) (x : Nat -> List Bool)
    (hx : binV (x i) = pre.length) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= costF (flds ins) + 30 + 6 * ones (x i) /\
      IRuns xs q N o x X y /\ binV (y i) = pre.length + (hdrB ins).length + lenF (flds ins) /\ y t = [] /\
      y c = trs (sumA (flds ins)) ++ x c /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x r := by
  rw [encI_split] at hk
  cases ins with
  | base b =>
    cases b with
    | push r bb =>
      obtain ⟨N, y, bd, R, p, t', cc, kk⟩ := two_branchC xs q o k i c t X A B Pp Pq hic htc hit false false [bb] [r] rest pre
        h.rd1 h.incA h.rdA h.pP hk x hx ht
      exact ⟨N, y, cost_hb 1 _ _ _ (Nat.le_refl 1) bd, R, p, t', cc, kk⟩
    | pop r e z w =>
      obtain ⟨N, y, bd, R, p, t', cc, kk⟩ := two_branchC xs q o k i c t X A B Pp Pq hic htc hit false true [] [r, e, z, w] rest pre
        h.rd1 h.incA h.rdA h.pQ hk x hx ht
      exact ⟨N, y, cost_hb 0 _ _ _ (Nat.zero_le 1) bd, R, p, t', cc, kk⟩
    | jmp l =>
      obtain ⟨N, y, bd, R, p, t', cc, kk⟩ := two_branchC xs q o k i c t X A B Pj Pr hic htc hit true false [] [l] rest pre
        h.rd1 h.incB h.rdB h.pJ hk x hx ht
      exact ⟨N, y, cost_hb 0 _ _ _ (Nat.zero_le 1) bd, R, p, t', cc, kk⟩
  | rdx kk ii e z w =>
    obtain ⟨N, y, bd, R, p, t', cc, kp⟩ := two_branchC xs q o k i c t X A B Pj Pr hic htc hit true true [] [kk, ii, e, z, w] rest pre
      h.rd1 h.incB h.rdB h.pR hk x hx ht
    exact ⟨N, y, cost_hb 0 _ _ _ (Nat.zero_le 1) bd, R, p, t', cc, kp⟩

end Found.Pnp1173

#print axioms Found.Pnp1173.path_runC
#print axioms Found.Pnp1173.two_branchC
#print axioms Found.Pnp1173.iskip_runC
