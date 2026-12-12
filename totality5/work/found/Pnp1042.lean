/-
  T330 piece 1042. found/Pnp1042 -- the format loop over T records within a step bound (route
  (a)-2, route R1, the time count (viii): Pnp955 fmt_any with the record bounds of Pnp1037 and
  Pnp1040; when T (w + 2) <= P and every INC below P costs at most c, the loop reaches Done with
  every record good, or Bad, within r (cF w c + 2) + 1 steps for r records left).

  fmt_anyB: the bounded loop.
    * fmt_anyB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1040
import found.Pnp912

namespace Found.Pnp1042

open Found.Pnp20 (upd_same)
open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_pop_nil)
open Found.Pnp779 (lead)
open Found.Pnp810 (trs)
open Found.Pnp904 (pop_one)
open Found.Pnp948 (RecG Dst)
open Found.Pnp951 (FmtLoopAt KDst LInv linv_upd)
open Found.Pnp1037 (cF)

theorem fmt_anyB (P c : Nat) (hI : forall l, binV l < P -> 6 * lead l + 3 <= c)
    (xs : List (List Bool)) (q : List IIns) (o K Done k i t W a c' Bad w T : Nat)
    (h : FmtLoopAt q o K Done k i t W a c' Bad) (D : Dst i t W a c') (KD : KDst K i t W a c')
    (x0 : Nat -> List Bool) (hT : T * (w + 2) <= P) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> LInv i t W a c' K w x0 s x -> x K = trs r ->
      Exists fun N => Exists fun y => N <= r * (cF w c + 2) + 1 /\
        ((IRuns xs q N o x Done y /\ LInv i t W a c' K w x0 T y /\ forall u, s <= u -> u < T -> RecG xs k w u) \/
          IRuns xs q N o x Bad y)
  | 0, s, x, e, hI', hK => by
    have e2 : s = T := e
    refine ⟨1, x, by rw [Nat.zero_mul]; exact Nat.le_refl _, Or.inl ⟨irun1_pop_nil xs q o K Done (o + 1) (o + 1) h.rl.pk x hK,
      by rw [← e2]; exact hI', fun u hu hu' => absurd (Nat.lt_of_le_of_lt hu (by rw [e2]; exact hu')) (Nat.lt_irrefl _)⟩⟩
  | r + 1, s, x, e, hI', hK => by
    have hs : s < T := Found.Pnp885.lt_of_add s r T e
    have hp : (s + 1) * (w + 2) <= P := Nat.le_trans (Nat.mul_le_mul_right _ hs) hT
    have R1 := pop_one xs q o K Done (o + 51) h.rl r x hK
    have hI1 := linv_upd i t W a c' K w KD x0 s x hI' (trs r)
    cases Found.Pnp1040.body_anyB P c hI xs q (o + 1) k i t W a c' Bad w s h.bd D _ hI1.1 hp with
    | inr hB =>
      obtain ⟨N2, y2, b2, R2⟩ := hB
      exact ⟨1 + N2, y2, Nat.le_trans (Nat.le_succ _) (Found.Pnp912.cost_step N2 0 _ r b2 (Nat.zero_le _)),
        Or.inr (iruns_seq xs q _ _ _ _ _ x _ y2 R1 R2)⟩
    | inl hG =>
      obtain ⟨N2, y2, b2, R2, hF, hk⟩ := Found.Pnp1037.fbody_okB P c hI xs q (o + 1) k i t W a c' Bad w s h.bd D _
        hI1.1 hG hp
      have e50 : o + 1 + 50 = o + 51 := Nat.add_assoc o 1 50
      rw [e50] at R2
      have R3 := irun1_jmp xs q (o + 51) o h.rl.jb y2
      have hI2 : LInv i t W a c' K w x0 (s + 1) y2 :=
        ⟨hF, fun r' ri rt rW rc rK => (hk r' ri rt rW rc).trans (hI1.2 r' ri rt rW rc rK)⟩
      have hK2 : y2 K = trs r := by
        rw [hk K (Found.Pnp831.beq_symm i K KD.iK) (Found.Pnp831.beq_symm t K KD.tK)
          (Found.Pnp831.beq_symm W K KD.WK) (Found.Pnp831.beq_symm c' K KD.cK)]
        exact upd_same x K _
      obtain ⟨N4, y4, b4, hr⟩ := fmt_anyB P c hI xs q o K Done k i t W a c' Bad w T h D KD x0 hT r (s + 1) y2
        (by rw [← e]; lib_nat) hI2 hK2
      have R13 := iruns_seq xs q _ 1 _ _ _ x y2 y2 (iruns_seq xs q _ _ _ _ _ x _ y2 R1 R2) R3
      have bb := Found.Pnp912.cost_step N2 N4 _ r b2 b4
      cases hr with
      | inr hb => exact ⟨1 + N2 + 1 + N4, y4, bb, Or.inr (iruns_seq xs q _ _ _ _ _ x y2 y4 R13 hb)⟩
      | inl hd =>
        obtain ⟨R4, hI4, hG4⟩ := hd
        refine ⟨1 + N2 + 1 + N4, y4, bb, Or.inl ⟨iruns_seq xs q _ _ _ _ _ x y2 y4 R13 R4, hI4, fun u hu hu' => ?_⟩⟩
        cases Nat.lt_or_ge u (s + 1) with
        | inl lt =>
          have us : u = s := Nat.le_antisymm (Nat.le_of_lt_succ lt) hu
          rw [us]; exact hG
        | inr ge => exact hG4 u ge hu'

end Found.Pnp1042

#print axioms Found.Pnp1042.fmt_anyB
