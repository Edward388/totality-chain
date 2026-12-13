/-
  T330 piece 1145. found/Pnp1145 -- the format stage with a potential bound (route (a)-2, PNP_MAP
  note 91 (a): Pnp1043 with the records of Pnp1143 and the loop of Pnp1144; the position starts
  at 0, whose bits hold no ones, so the format stage is a StageSpecB with bound
  T (cP w + 2) + cF w c + 1 + 1: linear in T with a slope that depends on w alone, and the INC cost
  c, about 6 log of the log length, enters once).

  ones_zero (as Pnp1134), okA: the arithmetic. fmt_okP, fmt_specP.
    * ones_zero, okA, fmt_okP, fmt_specP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1043
import found.Pnp1144
import found.Pnp1011

namespace Found.Pnp1145

open Found.Pnp20 (upd_same upd_other)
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

open Found.Pnp1143 (cP)
open Found.Pnp819 (ones)

theorem ones_zero : forall l : List Bool, binV l = 0 -> ones l = 0
  | [], _ => rfl
  | false :: t, h => by
    have h' : 2 * binV t = 0 := h
    have ht : binV t = 0 := by
      cases e : binV t with
      | zero => rfl
      | succ k => rw [e] at h'; exact Nat.noConfusion h'
    exact ones_zero t ht
  | true :: t, h => by
    have h' : 2 * binV t + 1 = 0 := h
    exact Nat.noConfusion h'

theorem okA (N1 o1 T C F : Nat) (b1 : N1 + o1 <= T * (C + 2) + 1 + 0) : N1 + 1 <= T * (C + 2) + F + 1 + 1 := by
  have e : T * (C + 2) + F + 1 + 1 = (T * (C + 2) + 1 + 0) + 1 + F := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right N1 o1) b1) 1) (Nat.le_add_right _ _)

theorem fmt_okP
    (xs : List (List Bool)) (q : List IIns) (o K Done k i t W a c' Bad w T : Nat)
    (h : FmtLoopAt q o K Done k i t W a c' Bad) (D : Dst i t W a c') (KD : KDst K i t W a c')
    (x0 : Nat -> List Bool) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> LInv i t W a c' K w x0 s x -> x K = trs r ->
      (forall u, s <= u -> u < T -> RecG xs k w u) ->
      Exists fun N => Exists fun y => N + 6 * ones (y i) <= r * (cP w + 2) + 1 + 6 * ones (x i) /\ IRuns xs q N o x Done y /\
        LInv i t W a c' K w x0 T y
  | 0, s, x, e, hI', hK, _ => by
    have e2 : s = T := e
    exact ⟨1, x, by rw [Nat.zero_mul, Nat.zero_add]; exact Nat.le_refl _, irun1_pop_nil xs q o K Done (o + 1) (o + 1) h.rl.pk x hK,
      by rw [← e2]; exact hI'⟩
  | r + 1, s, x, e, hI', hK, hG => by
    have hs : s < T := Found.Pnp885.lt_of_add s r T e
    have R1 := pop_one xs q o K Done (o + 51) h.rl r x hK
    have hI1 := linv_upd i t W a c' K w KD x0 s x hI' (trs r)
    obtain ⟨N2, y2, b2, R2, hF, hk⟩ := Found.Pnp1143.fbody_okP xs q (o + 1) k i t W a c' Bad w s h.bd D _
      hI1.1 (hG s (Nat.le_refl s) hs)
    rw [upd_other x K i _ KD.iK] at b2
    have e50 : o + 1 + 50 = o + 51 := Nat.add_assoc o 1 50
    rw [e50] at R2
    have R3 := irun1_jmp xs q (o + 51) o h.rl.jb y2
    have hI2 : LInv i t W a c' K w x0 (s + 1) y2 :=
      ⟨hF, fun r' ri rt rW rc rK => (hk r' ri rt rW rc).trans (hI1.2 r' ri rt rW rc rK)⟩
    have hK2 : y2 K = trs r := by
      rw [hk K (Found.Pnp831.beq_symm i K KD.iK) (Found.Pnp831.beq_symm t K KD.tK)
        (Found.Pnp831.beq_symm W K KD.WK) (Found.Pnp831.beq_symm c' K KD.cK)]
      exact upd_same x K _
    obtain ⟨N4, y4, b4, R4, hI4⟩ := fmt_okP xs q o K Done k i t W a c' Bad w T h D KD x0 r (s + 1) y2
      (by rw [← e]; lib_nat) hI2 hK2 (fun u hu hu' => hG u (Nat.le_of_succ_le hu) hu')
    exact ⟨1 + N2 + 1 + N4, y4, Found.Pnp1144.gA N2 N4 _ _ _ r (cP w) b2 b4,
      iruns_seq xs q _ _ _ _ _ x y2 y4 (iruns_seq xs q _ 1 _ _ _ x y2 y2 (iruns_seq xs q _ _ _ _ _ x _ y2 R1 R2) R3) R4,
      hI4⟩

theorem fmt_specP (P c : Nat) (hI : forall l, binV l < P -> 6 * lead l + 3 <= c)
    (xs : List (List Bool)) (q : List IIns) (o K Done k i t W a c' Bad Fin w T : Nat)
    (h : FmtStageAt q o K Done k i t W a c' Bad Fin) (D : Dst i t W a c') (KD : KDst K i t W a c')
    (s : List Bool) (hs : nthS xs k = some s) (x0 : Nat -> List Bool) (hT : T * (w + 2) <= P) :
    StageSpecB xs q o Fin Bad (fun x => LInv i t W a c' K w x0 0 x /\ x K = trs T) (LInv i t W a c' K w x0 T)
      (FmtC xs k w T s) (T * (cP w + 2) + cF w c + 1 + 1) := by
  have z0 : forall x : Nat -> List Bool, LInv i t W a c' K w x0 0 x -> 6 * ones (x i) = 0 := fun x hx => by
    rw [ones_zero (x i) (hx.1.1.trans (Nat.zero_mul _))]
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N1, y1, b1, R1, hI1⟩ := fmt_okP xs q o K Done k i t W a c' Bad w T h.lp D KD x0 T 0 x
      (Nat.zero_add T) hx.1 hx.2 (fun u _ hu => hc.2 u hu)
    have r2 := irun1_rdx xs q Done k i Fin Bad Bad h.ec.rd y1
    have hn : bitAt s (T * (w + 2)) = none := by
      have := bitAt_len s 0
      rw [Nat.add_zero, hc.1] at this; exact this
    rw [hI1.1.1, strAt_nthS xs k s hs, hn] at r2
    rw [z0 x hx.1] at b1
    exact ⟨N1 + 1, y1, okA N1 _ T (cP w) (cF w c) b1, iruns_seq xs q N1 1 o Done Fin x y1 y1 R1 r2, hI1⟩
  · obtain ⟨N1, y1, hr⟩ := Found.Pnp1144.fmt_anyP P c hI xs q o K Done k i t W a c' Bad w T h.lp D KD x0 hT T 0 x
      (Nat.zero_add T) hx.1 hx.2
    cases hr with
    | inr hb =>
      obtain ⟨b1, hb⟩ := hb
      rw [z0 x hx.1, Nat.add_zero] at b1
      exact ⟨N1, y1, Nat.le_trans b1 (Nat.le_succ _), hb⟩
    | inl hd =>
      obtain ⟨b1, R1, hI1, hG⟩ := hd
      rw [z0 x hx.1] at b1
      have hG' : forall u, u < T -> RecG xs k w u := fun u hu => hG u (Nat.zero_le u) hu
      have hle := len_of_good xs k w s hs T hG'
      have r2 := irun1_rdx xs q Done k i Fin Bad Bad h.ec.rd y1
      rw [hI1.1.1, strAt_nthS xs k s hs] at r2
      cases Nat.lt_or_ge (T * (w + 2)) s.length with
      | inl lt =>
        obtain ⟨b, hb⟩ := bitAt_lt s _ lt
        rw [hb] at r2
        refine ⟨N1 + 1, y1, okA N1 _ T (cP w) (cF w c) b1, ?_⟩
        cases b <;> exact iruns_seq xs q _ 1 _ _ _ x y1 y1 R1 r2
      | inr ge => exact absurd ⟨Nat.le_antisymm ge hle, hG'⟩ hn

end Found.Pnp1145

#print axioms Found.Pnp1145.ones_zero
#print axioms Found.Pnp1145.okA
#print axioms Found.Pnp1145.fmt_okP
#print axioms Found.Pnp1145.fmt_specP
