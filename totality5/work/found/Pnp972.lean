/-
  T330 piece 972. found/Pnp972 -- the format stage passes good strings (route (a)-2, route R1: the
  converse of Pnp957: when every record is good and the string has exactly T records, the format
  loop reaches Done and the end check reaches Fin; with Pnp957 the format stage is a checking stage
  in the sense of Pnp970).

  fmt_ok: from LInv x0 s with r = T - s records left, all good, the loop reaches Done with
  LInv x0 T. stage_ok: with the string length T (w + 2) the stage reaches Fin with LInv x0 T.
    * fmt_ok, stage_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp957

namespace Found.Pnp972

open Found.Pnp20 (upd_same)
open Found.Pnp774 (IIns binV strAt)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp801 (irun1_jmp irun1_pop_nil)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp810 (trs)
open Found.Pnp904 (pop_one)
open Found.Pnp948 (RecG Dst fbody_ok)
open Found.Pnp951 (FmtLoopAt KDst LInv linv_upd)
open Found.Pnp957 (FmtStageAt bitAt_len)

theorem fmt_ok (xs : List (List Bool)) (q : List IIns) (o K Done k i t W a c Bad w T : Nat)
    (h : FmtLoopAt q o K Done k i t W a c Bad) (D : Dst i t W a c) (KD : KDst K i t W a c)
    (x0 : Nat -> List Bool) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> LInv i t W a c K w x0 s x -> x K = trs r ->
      (forall u, s <= u -> u < T -> RecG xs k w u) ->
      Exists fun N => Exists fun y => IRuns xs q N o x Done y /\ LInv i t W a c K w x0 T y
  | 0, s, x, e, hI, hK, _ => by
    have e2 : s = T := e
    exact ⟨1, x, irun1_pop_nil xs q o K Done (o + 1) (o + 1) h.rl.pk x hK, by rw [← e2]; exact hI⟩
  | r + 1, s, x, e, hI, hK, hG => by
    have hs : s < T := Found.Pnp885.lt_of_add s r T e
    have R1 := pop_one xs q o K Done (o + 51) h.rl r x hK
    have hI1 := linv_upd i t W a c K w KD x0 s x hI (trs r)
    obtain ⟨N2, y2, R2, hF, hk⟩ := fbody_ok xs q (o + 1) k i t W a c Bad w s h.bd D _ hI1.1 (hG s (Nat.le_refl s) hs)
    have e50 : o + 1 + 50 = o + 51 := Nat.add_assoc o 1 50
    rw [e50] at R2
    have R3 := irun1_jmp xs q (o + 51) o h.rl.jb y2
    have hI2 : LInv i t W a c K w x0 (s + 1) y2 :=
      ⟨hF, fun r' ri rt rW rc rK => (hk r' ri rt rW rc).trans (hI1.2 r' ri rt rW rc rK)⟩
    have hK2 : y2 K = trs r := by
      rw [hk K (Found.Pnp831.beq_symm i K KD.iK) (Found.Pnp831.beq_symm t K KD.tK)
        (Found.Pnp831.beq_symm W K KD.WK) (Found.Pnp831.beq_symm c K KD.cK)]
      exact upd_same x K _
    obtain ⟨N4, y4, R4, hI4⟩ := fmt_ok xs q o K Done k i t W a c Bad w T h D KD x0 r (s + 1) y2
      (by rw [← e]; lib_nat) hI2 hK2 (fun u hu hu' => hG u (Nat.le_of_succ_le hu) hu')
    exact ⟨1 + (N2 + 1) + N4, y4, iruns_seq xs q _ _ _ _ _ x y2 y4
      (iruns_seq xs q _ _ _ _ _ x _ y2 R1 (iruns_seq xs q _ 1 _ _ _ _ y2 y2 R2 R3)) R4, hI4⟩

theorem stage_ok (xs : List (List Bool)) (q : List IIns) (o K Done k i t W a c Bad Fin w T : Nat)
    (h : FmtStageAt q o K Done k i t W a c Bad Fin) (D : Dst i t W a c) (KD : KDst K i t W a c)
    (s : List Bool) (hs : nthS xs k = some s) (hl : s.length = T * (w + 2))
    (hG : forall u, u < T -> RecG xs k w u) (x0 x : Nat -> List Bool) (hI : LInv i t W a c K w x0 0 x)
    (hK : x K = trs T) :
    Exists fun N => Exists fun y => IRuns xs q N o x Fin y /\ LInv i t W a c K w x0 T y := by
  obtain ⟨N1, y1, R1, hI1⟩ := fmt_ok xs q o K Done k i t W a c Bad w T h.lp D KD x0 T 0 x (Nat.zero_add T) hI hK
    (fun u _ hu => hG u hu)
  have r2 := irun1_rdx xs q Done k i Fin Bad Bad h.ec.rd y1
  have hn : Found.Pnp774.bitAt s (T * (w + 2)) = none := by
    have := bitAt_len s 0
    rw [Nat.add_zero, hl] at this; exact this
  rw [hI1.1.1, strAt_nthS xs k s hs, hn] at r2
  exact ⟨N1 + 1, y1, iruns_seq xs q N1 1 o Done Fin x y1 y1 R1 r2, hI1⟩

end Found.Pnp972

#print axioms Found.Pnp972.fmt_ok
#print axioms Found.Pnp972.stage_ok
