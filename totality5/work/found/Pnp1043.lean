/-
  T330 piece 1043. found/Pnp1043 -- the format stage within a step bound (route (a)-2, route R1, the
  time count (viii): Pnp972 and Pnp973 with the bounds of Pnp1037 and Pnp1042; when T (w + 2) <= P
  and every INC below P costs at most c, the format stage is a StageSpecB with bound
  T (cF w c + 2) + 2).

  fmt_okB: the loop over good records within r (cF w c + 2) + 1 steps. fmt_specB: the format stage
  as a bounded checking stage with condition FmtC.
    * fmt_okB, fmt_specB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1042
import found.Pnp973
import found.Pnp1011

namespace Found.Pnp1043

open Found.Pnp20 (upd_same)
open Found.Pnp774 (IIns binV bitAt)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp801 (irun1_jmp irun1_pop_nil)
open Found.Pnp779 (lead)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp810 (trs)
open Found.Pnp904 (pop_one)
open Found.Pnp948 (RecG Dst)
open Found.Pnp951 (FmtLoopAt KDst LInv linv_upd)
open Found.Pnp957 (FmtStageAt bitAt_len bitAt_lt len_of_good)
open Found.Pnp973 (FmtC)
open Found.Pnp1011 (StageSpecB)
open Found.Pnp1037 (cF)

theorem fmt_okB (P c : Nat) (hI : forall l, binV l < P -> 6 * lead l + 3 <= c)
    (xs : List (List Bool)) (q : List IIns) (o K Done k i t W a c' Bad w T : Nat)
    (h : FmtLoopAt q o K Done k i t W a c' Bad) (D : Dst i t W a c') (KD : KDst K i t W a c')
    (x0 : Nat -> List Bool) (hT : T * (w + 2) <= P) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> LInv i t W a c' K w x0 s x -> x K = trs r ->
      (forall u, s <= u -> u < T -> RecG xs k w u) ->
      Exists fun N => Exists fun y => N <= r * (cF w c + 2) + 1 /\ IRuns xs q N o x Done y /\
        LInv i t W a c' K w x0 T y
  | 0, s, x, e, hI', hK, _ => by
    have e2 : s = T := e
    exact ⟨1, x, by rw [Nat.zero_mul]; exact Nat.le_refl _, irun1_pop_nil xs q o K Done (o + 1) (o + 1) h.rl.pk x hK,
      by rw [← e2]; exact hI'⟩
  | r + 1, s, x, e, hI', hK, hG => by
    have hs : s < T := Found.Pnp885.lt_of_add s r T e
    have hp : (s + 1) * (w + 2) <= P := Nat.le_trans (Nat.mul_le_mul_right _ hs) hT
    have R1 := pop_one xs q o K Done (o + 51) h.rl r x hK
    have hI1 := linv_upd i t W a c' K w KD x0 s x hI' (trs r)
    obtain ⟨N2, y2, b2, R2, hF, hk⟩ := Found.Pnp1037.fbody_okB P c hI xs q (o + 1) k i t W a c' Bad w s h.bd D _
      hI1.1 (hG s (Nat.le_refl s) hs) hp
    have e50 : o + 1 + 50 = o + 51 := Nat.add_assoc o 1 50
    rw [e50] at R2
    have R3 := irun1_jmp xs q (o + 51) o h.rl.jb y2
    have hI2 : LInv i t W a c' K w x0 (s + 1) y2 :=
      ⟨hF, fun r' ri rt rW rc rK => (hk r' ri rt rW rc).trans (hI1.2 r' ri rt rW rc rK)⟩
    have hK2 : y2 K = trs r := by
      rw [hk K (Found.Pnp831.beq_symm i K KD.iK) (Found.Pnp831.beq_symm t K KD.tK)
        (Found.Pnp831.beq_symm W K KD.WK) (Found.Pnp831.beq_symm c' K KD.cK)]
      exact upd_same x K _
    obtain ⟨N4, y4, b4, R4, hI4⟩ := fmt_okB P c hI xs q o K Done k i t W a c' Bad w T h D KD x0 hT r (s + 1) y2
      (by rw [← e]; lib_nat) hI2 hK2 (fun u hu hu' => hG u (Nat.le_of_succ_le hu) hu')
    exact ⟨1 + N2 + 1 + N4, y4, Found.Pnp912.cost_step N2 N4 _ r b2 b4,
      iruns_seq xs q _ _ _ _ _ x y2 y4 (iruns_seq xs q _ 1 _ _ _ x y2 y2 (iruns_seq xs q _ _ _ _ _ x _ y2 R1 R2) R3) R4,
      hI4⟩

theorem fmt_specB (P c : Nat) (hI : forall l, binV l < P -> 6 * lead l + 3 <= c)
    (xs : List (List Bool)) (q : List IIns) (o K Done k i t W a c' Bad Fin w T : Nat)
    (h : FmtStageAt q o K Done k i t W a c' Bad Fin) (D : Dst i t W a c') (KD : KDst K i t W a c')
    (s : List Bool) (hs : nthS xs k = some s) (x0 : Nat -> List Bool) (hT : T * (w + 2) <= P) :
    StageSpecB xs q o Fin Bad (fun x => LInv i t W a c' K w x0 0 x /\ x K = trs T) (LInv i t W a c' K w x0 T)
      (FmtC xs k w T s) (T * (cF w c + 2) + 1 + 1) := by
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N1, y1, b1, R1, hI1⟩ := fmt_okB P c hI xs q o K Done k i t W a c' Bad w T h.lp D KD x0 hT T 0 x
      (Nat.zero_add T) hx.1 hx.2 (fun u _ hu => hc.2 u hu)
    have r2 := irun1_rdx xs q Done k i Fin Bad Bad h.ec.rd y1
    have hn : bitAt s (T * (w + 2)) = none := by
      have := bitAt_len s 0
      rw [Nat.add_zero, hc.1] at this; exact this
    rw [hI1.1.1, strAt_nthS xs k s hs, hn] at r2
    exact ⟨N1 + 1, y1, Nat.add_le_add_right b1 1, iruns_seq xs q N1 1 o Done Fin x y1 y1 R1 r2, hI1⟩
  · obtain ⟨N1, y1, b1, hr⟩ := Found.Pnp1042.fmt_anyB P c hI xs q o K Done k i t W a c' Bad w T h.lp D KD x0 hT T 0 x
      (Nat.zero_add T) hx.1 hx.2
    cases hr with
    | inr hb => exact ⟨N1, y1, Nat.le_trans b1 (Nat.le_succ _), hb⟩
    | inl hd =>
      obtain ⟨R1, hI1, hG⟩ := hd
      have hG' : forall u, u < T -> RecG xs k w u := fun u hu => hG u (Nat.zero_le u) hu
      have hle := len_of_good xs k w s hs T hG'
      have r2 := irun1_rdx xs q Done k i Fin Bad Bad h.ec.rd y1
      rw [hI1.1.1, strAt_nthS xs k s hs] at r2
      cases Nat.lt_or_ge (T * (w + 2)) s.length with
      | inl lt =>
        obtain ⟨b, hb⟩ := bitAt_lt s _ lt
        rw [hb] at r2
        refine ⟨N1 + 1, y1, Nat.add_le_add_right b1 1, ?_⟩
        cases b <;> exact iruns_seq xs q _ 1 _ _ _ x y1 y1 R1 r2
      | inr ge => exact absurd ⟨Nat.le_antisymm ge hle, hG'⟩ hn

end Found.Pnp1043

#print axioms Found.Pnp1043.fmt_okB
#print axioms Found.Pnp1043.fmt_specB
