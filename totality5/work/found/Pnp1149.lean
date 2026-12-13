/-
  T330 piece 1149. found/Pnp1149 -- the range stage with a potential bound (route (a)-2, PNP_MAP
  note 91 (d): Pnp1048 range_specB with the records of Pnp1148 and the potential record loop of
  Pnp1130; with the potential 18 ones (i) + |j| + |c| every record costs at most cOk P w plus the
  drop of the potential, so the range stage is a StageSpecB with bound T (cOk P w + 2) + 1 + P0 when
  the starting potential is at most P0: linear in T with a slope that depends on the program and w
  alone, with no bound J on the positions).

  cok_mono, bad_le: the arithmetic. range_specP.
    * cok_mono, bad_le, range_specP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1048
import found.Pnp1130
import found.Pnp1148

namespace Found.Pnp1149

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp847 (costP)
open Found.Pnp961 (InP)
open Found.Pnp967 (RInv RStageAt bits_in bits_out rinv_k)
open Found.Pnp1011 (StageSpecB)
open Found.Pnp819 (ones)
open Found.Pnp1148 (cOk)

theorem cok_mono (p1 P : List IIns) (w : Nat) (h : costP p1 <= costP P) : cOk p1 w <= cOk P w :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3
    (Nat.add_le_add_right (Nat.add_le_add_right h _) _)) _) _

theorem bad_le (C w l : Nat) (hl : l <= w) : 7 * w + 4 + (C + l * 11 + 12) <= 3 * (C + 11 * w + 21) + 7 * w + 4 :=
  Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right 11 hl) C) 12) _)
    (Nat.le.intro (k := 2 * C + 22 * w + 51) (by lib_nat))

theorem range_specP (xs : List (List Bool)) (q : List IIns) (o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad : Nat)
    (h : RStageAt q o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad)
    (hjc : Nat.beq j c = false) (htc : Nat.beq t c = false) (hjt : Nat.beq j t = false)
    (hij : Nat.beq i j = false) (hic : Nat.beq i c = false) (hit : Nat.beq i t = false)
    (hWi : Nat.beq W i = false) (hWj : Nat.beq W j = false) (hWc : Nat.beq W c = false) (hWt : Nat.beq W t = false)
    (haW : Nat.beq a W = false) (hac : Nat.beq a c = false) (haj : Nat.beq a j = false)
    (hai : Nat.beq a i = false) (hat : Nat.beq a t = false)
    (hKi : Nat.beq K i = false) (hKj : Nat.beq K j = false) (hKc : Nat.beq K c = false) (hKt : Nat.beq K t = false)
    (hKW : Nat.beq K W = false) (hKa : Nat.beq K a = false)
    (w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T))
    (P : List IIns) (sP : List Bool) (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (P0 : Nat) :
    StageSpecB xs q o Done Bad
      (fun x => (RInv i t W a w 0 x /\ x K = trs T) /\ 18 * ones (x i) + (x j).length + (x c).length <= P0)
      (RInv i t W a w T) (forall s, s < T -> InP lg P w s) (T * (cOk P w + 2) + 1 + P0) := by
  refine Found.Pnp1130.recloop_specBP xs q o K Done (D + 14) Bad T (cOk P w)
    (fun s x => RInv i t W a w s x) (fun s => InP lg P w s) (fun x => 18 * ones (x i) + (x j).length + (x c).length)
    ?_ ?_ ?_ ?_ (Found.Pnp961.inP_dec lg P w) h.lp P0
  · intro s x x' hI hx
    exact rinv_k i t W a w K hKi hKt hKW hKa s x x' hI hx
  · intro x x' hx
    show 18 * ones (x' i) + (x' j).length + (x' c).length = 18 * ones (x i) + (x j).length + (x c).length
    rw [hx i (beq_symm K i hKi), hx j (beq_symm K j hKj), hx c (beq_symm K c hKc)]
  · intro s x hs hI hG
    obtain ⟨hx, ht, hW, ha⟩ := hI
    obtain ⟨p1, ins, p2, mm, hP, hl, hm, hpc⟩ := hG
    obtain ⟨b1, b2⟩ := bits_in xs k w lg T s hk hs hpc
    rw [hl] at b1 b2 hm
    have hA : costP p1 <= costP P := by
      rw [hP, Found.Pnp1048.costP_app]; exact Nat.le_add_right _ _
    obtain ⟨N, y, bN, R1, yi, yt, yW, ya, yk⟩ := Found.Pnp1148.rb_okP xs q (o + 1) k i k2 j c t W a E X A B
      Pp Pq Pj Pr R D (D + 14) Bad h.bd hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat sP p1 ins
      p2 w mm (s * (w + 2)) x (by rw [← hP]; exact hk2) hm hx ht ha hW b1 b2
    refine ⟨N, y, Nat.le_trans bN (Nat.add_le_add_right (cok_mono p1 P w hA) _), R1,
      ⟨?_, yt, yW, ya⟩, yk K hKi hKj hKc hKt hKW⟩
    rw [yi, Nat.succ_mul]
  · intro s x hs hI hn
    obtain ⟨hx, ht, hW, ha⟩ := hI
    obtain ⟨N, y, bN, R1⟩ := Found.Pnp1148.rb_badP xs q (o + 1) k i k2 j c t W a E X A B Pp Pq Pj Pr R D (D + 14) Bad h.bd
      hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj sP P w (s * (w + 2)) x hk2 hx ht ha hW
      (bits_out xs k w lg T s P hk hs hPw hn)
    exact ⟨N, y, Nat.le_trans bN (Nat.add_le_add_right (bad_le (costP P) w P.length hPw) _), R1⟩

end Found.Pnp1149

#print axioms Found.Pnp1149.cok_mono
#print axioms Found.Pnp1149.bad_le
#print axioms Found.Pnp1149.range_specP
