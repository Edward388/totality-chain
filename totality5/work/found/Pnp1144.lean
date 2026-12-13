/-
  T330 piece 1144. found/Pnp1144 -- the format loop with a potential bound (route (a)-2, PNP_MAP
  note 91 (a): Pnp1042 fmt_anyB with the good records of Pnp1143; on reaching Done after r records
  the run satisfies N + 6 ones (y i) <= r (cP w + 2) + 1 + 6 ones (x i), and on reaching Bad it
  satisfies N <= r (cP w + 2) + cF w c + 1 + 6 ones (x i): the INC cost c of Pnp1036, about 6 log P,
  is paid only once, by the one record that fails).

  gA, gB, bA: the arithmetic. fmt_anyP.
    * gA, gB, bA, fmt_anyP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1042
import found.Pnp1143

namespace Found.Pnp1144

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_pop_nil)
open Found.Pnp779 (lead)
open Found.Pnp810 (trs)
open Found.Pnp904 (pop_one)
open Found.Pnp948 (RecG Dst)
open Found.Pnp951 (FmtLoopAt KDst LInv linv_upd)
open Found.Pnp1037 (cF)
open Found.Pnp1143 (cP)
open Found.Pnp819 (ones)

theorem gA (N2 N4 o0 o2 o4 r C : Nat) (b2 : N2 + o2 <= C + o0) (b4 : N4 + o4 <= r * (C + 2) + 1 + o2) :
    1 + N2 + 1 + N4 + o4 <= (r + 1) * (C + 2) + 1 + o0 := by
  have e1 : 1 + N2 + 1 + N4 + o4 = 2 + N2 + (N4 + o4) := by lib_nat
  have e2 : 2 + N2 + (r * (C + 2) + 1 + o2) = 2 + r * (C + 2) + 1 + (N2 + o2) := by lib_nat
  have e3 : 2 + r * (C + 2) + 1 + (C + o0) = (r + 1) * (C + 2) + 1 + o0 := by lib_nat
  rw [e1]
  exact Nat.le_trans (Nat.add_le_add_left b4 _) (by rw [e2, ← e3]; exact Nat.add_le_add_left b2 _)

theorem gB (N2 N4 o0 o2 r C F : Nat) (b2 : N2 + o2 <= C + o0) (b4 : N4 <= r * (C + 2) + F + 1 + o2) :
    1 + N2 + 1 + N4 <= (r + 1) * (C + 2) + F + 1 + o0 := by
  have e1 : 1 + N2 + 1 + N4 = 2 + N2 + N4 := by lib_nat
  have e2 : 2 + N2 + (r * (C + 2) + F + 1 + o2) = 2 + r * (C + 2) + F + 1 + (N2 + o2) := by lib_nat
  have e3 : 2 + r * (C + 2) + F + 1 + (C + o0) = (r + 1) * (C + 2) + F + 1 + o0 := by lib_nat
  rw [e1]
  exact Nat.le_trans (Nat.add_le_add_left b4 _) (by rw [e2, ← e3]; exact Nat.add_le_add_left b2 _)

theorem bA (N2 r C F o0 : Nat) (b2 : N2 <= F) : 1 + N2 <= (r + 1) * (C + 2) + F + 1 + o0 := by
  have e : (r + 1) * (C + 2) + F + 1 + o0 = 1 + F + ((r + 1) * (C + 2) + o0) := by lib_nat
  rw [e]; exact Nat.le_trans (Nat.add_le_add_left b2 1) (Nat.le_add_right _ _)

theorem fmt_anyP (P c : Nat) (hI : forall l, binV l < P -> 6 * lead l + 3 <= c)
    (xs : List (List Bool)) (q : List IIns) (o K Done k i t W a c' Bad w T : Nat)
    (h : FmtLoopAt q o K Done k i t W a c' Bad) (D : Dst i t W a c') (KD : KDst K i t W a c')
    (x0 : Nat -> List Bool) (hT : T * (w + 2) <= P) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> LInv i t W a c' K w x0 s x -> x K = trs r ->
      Exists fun N => Exists fun y =>
        ((N + 6 * ones (y i) <= r * (cP w + 2) + 1 + 6 * ones (x i) /\ IRuns xs q N o x Done y /\
            LInv i t W a c' K w x0 T y /\ forall u, s <= u -> u < T -> RecG xs k w u) \/
          (N <= r * (cP w + 2) + cF w c + 1 + 6 * ones (x i) /\ IRuns xs q N o x Bad y))
  | 0, s, x, e, hI', hK => by
    have e2 : s = T := e
    refine ⟨1, x, Or.inl ⟨by rw [Nat.zero_mul, Nat.zero_add]; exact Nat.le_refl _,
      irun1_pop_nil xs q o K Done (o + 1) (o + 1) h.rl.pk x hK,
      by rw [← e2]; exact hI', fun u hu hu' => absurd (Nat.lt_of_le_of_lt hu (by rw [e2]; exact hu')) (Nat.lt_irrefl _)⟩⟩
  | r + 1, s, x, e, hI', hK => by
    have hs : s < T := Found.Pnp885.lt_of_add s r T e
    have hp : (s + 1) * (w + 2) <= P := Nat.le_trans (Nat.mul_le_mul_right _ hs) hT
    have R1 := pop_one xs q o K Done (o + 51) h.rl r x hK
    have hI1 := linv_upd i t W a c' K w KD x0 s x hI' (trs r)
    have xi : upd x K (trs r) i = x i := upd_other x K i _ KD.iK
    cases Found.Pnp1040.body_anyB P c hI xs q (o + 1) k i t W a c' Bad w s h.bd D _ hI1.1 hp with
    | inr hB =>
      obtain ⟨N2, y2, b2, R2⟩ := hB
      exact ⟨1 + N2, y2, Or.inr ⟨bA N2 r (cP w) (cF w c) _ b2, iruns_seq xs q _ _ _ _ _ x _ y2 R1 R2⟩⟩
    | inl hG =>
      obtain ⟨N2, y2, b2, R2, hF, hk⟩ := Found.Pnp1143.fbody_okP xs q (o + 1) k i t W a c' Bad w s h.bd D _
        hI1.1 hG
      rw [xi] at b2
      have e50 : o + 1 + 50 = o + 51 := Nat.add_assoc o 1 50
      rw [e50] at R2
      have R3 := irun1_jmp xs q (o + 51) o h.rl.jb y2
      have hI2 : LInv i t W a c' K w x0 (s + 1) y2 :=
        ⟨hF, fun r' ri rt rW rc rK => (hk r' ri rt rW rc).trans (hI1.2 r' ri rt rW rc rK)⟩
      have hK2 : y2 K = trs r := by
        rw [hk K (Found.Pnp831.beq_symm i K KD.iK) (Found.Pnp831.beq_symm t K KD.tK)
          (Found.Pnp831.beq_symm W K KD.WK) (Found.Pnp831.beq_symm c' K KD.cK)]
        exact upd_same x K _
      obtain ⟨N4, y4, hr⟩ := fmt_anyP P c hI xs q o K Done k i t W a c' Bad w T h D KD x0 hT r (s + 1) y2
        (by rw [← e]; lib_nat) hI2 hK2
      have R13 := iruns_seq xs q _ 1 _ _ _ x y2 y2 (iruns_seq xs q _ _ _ _ _ x _ y2 R1 R2) R3
      cases hr with
      | inr hb =>
        obtain ⟨b4, R4⟩ := hb
        exact ⟨1 + N2 + 1 + N4, y4, Or.inr ⟨gB N2 N4 _ _ r (cP w) (cF w c) b2 b4, iruns_seq xs q _ _ _ _ _ x y2 y4 R13 R4⟩⟩
      | inl hd =>
        obtain ⟨b4, R4, hI4, hG4⟩ := hd
        refine ⟨1 + N2 + 1 + N4, y4, Or.inl ⟨gA N2 N4 _ _ _ r (cP w) b2 b4, iruns_seq xs q _ _ _ _ _ x y2 y4 R13 R4, hI4,
          fun u hu hu' => ?_⟩⟩
        cases Nat.lt_or_ge u (s + 1) with
        | inl lt =>
          have us : u = s := Nat.le_antisymm (Nat.le_of_lt_succ lt) hu
          rw [us]; exact hG
        | inr ge => exact hG4 u ge hu'

end Found.Pnp1144

#print axioms Found.Pnp1144.gA
#print axioms Found.Pnp1144.gB
#print axioms Found.Pnp1144.bA
#print axioms Found.Pnp1144.fmt_anyP
