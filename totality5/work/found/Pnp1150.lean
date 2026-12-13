/-
  T330 piece 1150. found/Pnp1150 -- the range stage with a frame and a potential bound (route
  (a)-2, PNP_MAP note 91 (d): Pnp1149 range_specP carrying the frame RFr of Pnp984, as Pnp1081 does
  for Pnp1048 -- every register outside i, j, c, t, W, K keeps its start value, since a record check
  of Pnp1148 changes only i, j, c, t, W and the loop only K; the bound T (cOk P w + 2) + 1 + P0 is
  unchanged).

  range_specPF.
    * range_specPF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1149
import found.Pnp1081

namespace Found.Pnp1150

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

open Found.Pnp1149 (cok_mono bad_le)
open Found.Pnp984 (RFr)

theorem range_specPF (xs : List (List Bool)) (q : List IIns) (o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad : Nat)
    (h : RStageAt q o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad)
    (hjc : Nat.beq j c = false) (htc : Nat.beq t c = false) (hjt : Nat.beq j t = false)
    (hij : Nat.beq i j = false) (hic : Nat.beq i c = false) (hit : Nat.beq i t = false)
    (hWi : Nat.beq W i = false) (hWj : Nat.beq W j = false) (hWc : Nat.beq W c = false) (hWt : Nat.beq W t = false)
    (haW : Nat.beq a W = false) (hac : Nat.beq a c = false) (haj : Nat.beq a j = false)
    (hai : Nat.beq a i = false) (hat : Nat.beq a t = false)
    (hKi : Nat.beq K i = false) (hKj : Nat.beq K j = false) (hKc : Nat.beq K c = false) (hKt : Nat.beq K t = false)
    (hKW : Nat.beq K W = false) (hKa : Nat.beq K a = false)
    (w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T))
    (P : List IIns) (sP : List Bool) (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (P0 : Nat) (x0 : Nat -> List Bool) :
    StageSpecB xs q o Done Bad
      (fun x => ((RInv i t W a w 0 x /\ RFr i j c t W K x0 x) /\ x K = trs T) /\ 18 * ones (x i) + (x j).length + (x c).length <= P0)
      (fun y => RInv i t W a w T y /\ RFr i j c t W K x0 y) (forall s, s < T -> InP lg P w s) (T * (cOk P w + 2) + 1 + P0) := by
  refine Found.Pnp1130.recloop_specBP xs q o K Done (D + 14) Bad T (cOk P w)
    (fun s x => RInv i t W a w s x /\ RFr i j c t W K x0 x) (fun s => InP lg P w s) (fun x => 18 * ones (x i) + (x j).length + (x c).length)
    ?_ ?_ ?_ ?_ (Found.Pnp961.inP_dec lg P w) h.lp P0
  · intro s x x' hI hx
    exact ⟨rinv_k i t W a w K hKi hKt hKW hKa s x x' hI.1 hx, Found.Pnp984.rfr_k i j c t W K x0 x x' hI.2 hx⟩
  · intro x x' hx
    show 18 * ones (x' i) + (x' j).length + (x' c).length = 18 * ones (x i) + (x j).length + (x c).length
    rw [hx i (beq_symm K i hKi), hx j (beq_symm K j hKj), hx c (beq_symm K c hKc)]
  · intro s x hs hI hG
    obtain ⟨⟨hx, ht, hW, ha⟩, hF⟩ := hI
    obtain ⟨p1, ins, p2, mm, hP, hl, hm, hpc⟩ := hG
    obtain ⟨b1, b2⟩ := bits_in xs k w lg T s hk hs hpc
    rw [hl] at b1 b2 hm
    have hA : costP p1 <= costP P := by
      rw [hP, Found.Pnp1048.costP_app]; exact Nat.le_add_right _ _
    obtain ⟨N, y, bN, R1, yi, yt, yW, ya, yk⟩ := Found.Pnp1148.rb_okP xs q (o + 1) k i k2 j c t W a E X A B
      Pp Pq Pj Pr R D (D + 14) Bad h.bd hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat sP p1 ins
      p2 w mm (s * (w + 2)) x (by rw [← hP]; exact hk2) hm hx ht ha hW b1 b2
    refine ⟨N, y, Nat.le_trans bN (Nat.add_le_add_right (cok_mono p1 P w hA) _), R1,
      ⟨⟨?_, yt, yW, ya⟩, fun r ri rj rc rt rW rK => (yk r ri rj rc rt rW).trans (hF r ri rj rc rt rW rK)⟩,
      yk K hKi hKj hKc hKt hKW⟩
    rw [yi, Nat.succ_mul]
  · intro s x hs hI hn
    obtain ⟨⟨hx, ht, hW, ha⟩, _⟩ := hI
    obtain ⟨N, y, bN, R1⟩ := Found.Pnp1148.rb_badP xs q (o + 1) k i k2 j c t W a E X A B Pp Pq Pj Pr R D (D + 14) Bad h.bd
      hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj sP P w (s * (w + 2)) x hk2 hx ht ha hW
      (bits_out xs k w lg T s P hk hs hPw hn)
    exact ⟨N, y, Nat.le_trans bN (Nat.add_le_add_right (bad_le (costP P) w P.length hPw) _), R1⟩

end Found.Pnp1150

#print axioms Found.Pnp1150.range_specPF
