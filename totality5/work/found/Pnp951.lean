/-
  T330 piece 951. found/Pnp951 -- the format loop over all records (route (a)-2, route R1: the
  record loop of Pnp904 with the format body of Pnp948 runs over the T records of the certificate
  string; it reaches Done when every record is good and Bad at the first bad record).

  FmtLoopAt: the loop of Pnp904 at o with counter K (empty goes to Done) and body FmtBodyAt at
  o + 1, ending at o + 51. LInv x0 s x: FInv s x, and the registers other than i, t, W, c, K as in
  x0. If all bits below T (w + 2) of string k are present, K holds r ones, s + r = T and LInv x0 s x,
  the run either reaches Done with LInv x0 T and every record from s to T good, or it reaches Bad
  (fmt_run).
    * FmtLoopAt, KDst, LInv; pres_rec, linv_upd, fmt_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp949
import found.Pnp904

namespace Found.Pnp951

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_pop_nil)
open Found.Pnp810 (trs)
open Found.Pnp904 (RecLoop pop_one)
open Found.Pnp948 (RecG FInv FmtBodyAt Dst fbody_ok)
open Found.Pnp949 (Pres rec_dec fbody_bad)

structure FmtLoopAt (q : List IIns) (o K Done k i t W a c Bad : Nat) : Prop where
  rl : RecLoop q o K Done (o + 51)
  bd : FmtBodyAt q (o + 1) k i t W a c Bad

structure KDst (K i t W a c : Nat) : Prop where
  iK : Nat.beq i K = false
  tK : Nat.beq t K = false
  WK : Nat.beq W K = false
  aK : Nat.beq a K = false
  cK : Nat.beq c K = false

def LInv (i t W a c K w : Nat) (x0 : Nat -> List Bool) (s : Nat) (x : Nat -> List Bool) : Prop :=
  FInv i t W a c w s x /\ forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r W = false ->
    Nat.beq r c = false -> Nat.beq r K = false -> x r = x0 r

theorem pres_rec (xs : List (List Bool)) (k w T s : Nat) (hs : s < T)
    (hP : forall p, p < T * (w + 2) -> Exists fun b => strAt xs k p = some b) : Pres xs k (s * (w + 2)) (w + 2) :=
  fun e he => hP _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left he _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hs))

theorem linv_upd (i t W a c K w : Nat) (KD : KDst K i t W a c) (x0 : Nat -> List Bool) (s : Nat)
    (x : Nat -> List Bool) (h : LInv i t W a c K w x0 s x) (l : List Bool) : LInv i t W a c K w x0 s (upd x K l) := by
  obtain ⟨⟨hx, ht, hW, ha, hc⟩, hf⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun r ri rt rW rc rK => ?_⟩
  · rw [upd_other x K i _ KD.iK]; exact hx
  · rw [upd_other x K t _ KD.tK]; exact ht
  · rw [upd_other x K W _ KD.WK]; exact hW
  · rw [upd_other x K a _ KD.aK]; exact ha
  · rw [upd_other x K c _ KD.cK]; exact hc
  · rw [upd_other x K r _ rK]; exact hf r ri rt rW rc rK

theorem fmt_run (xs : List (List Bool)) (q : List IIns) (o K Done k i t W a c Bad w T : Nat)
    (h : FmtLoopAt q o K Done k i t W a c Bad) (D : Dst i t W a c) (KD : KDst K i t W a c)
    (hP : forall p, p < T * (w + 2) -> Exists fun b => strAt xs k p = some b) (x0 : Nat -> List Bool) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> LInv i t W a c K w x0 s x -> x K = trs r ->
      Exists fun N => Exists fun y =>
        (IRuns xs q N o x Done y /\ LInv i t W a c K w x0 T y /\ forall u, s <= u -> u < T -> RecG xs k w u) \/
          IRuns xs q N o x Bad y
  | 0, s, x, e, hI, hK => by
    have e2 : s = T := e
    refine ⟨1, x, Or.inl ⟨irun1_pop_nil xs q o K Done (o + 1) (o + 1) h.rl.pk x hK, by rw [← e2]; exact hI,
      fun u hu hu' => absurd (Nat.lt_of_le_of_lt hu (by rw [e2]; exact hu')) (Nat.lt_irrefl _)⟩⟩
  | r + 1, s, x, e, hI, hK => by
    have hs : s < T := Found.Pnp885.lt_of_add s r T e
    have R1 := pop_one xs q o K Done (o + 51) h.rl r x hK
    have hI1 := linv_upd i t W a c K w KD x0 s x hI (trs r)
    cases rec_dec xs k w s (pres_rec xs k w T s hs hP) with
    | inr hB =>
      obtain ⟨N2, y2, R2⟩ := fbody_bad xs q (o + 1) k i t W a c Bad w s h.bd D _ hI1.1 hB
      exact ⟨1 + N2, y2, Or.inr (iruns_seq xs q _ _ _ _ _ x _ y2 R1 R2)⟩
    | inl hG =>
      obtain ⟨N2, y2, R2, hF, hk⟩ := fbody_ok xs q (o + 1) k i t W a c Bad w s h.bd D _ hI1.1 hG
      have e50 : o + 1 + 50 = o + 51 := Nat.add_assoc o 1 50
      rw [e50] at R2
      have R3 := irun1_jmp xs q (o + 51) o h.rl.jb y2
      have hI2 : LInv i t W a c K w x0 (s + 1) y2 :=
        ⟨hF, fun r' ri rt rW rc rK => (hk r' ri rt rW rc).trans (hI1.2 r' ri rt rW rc rK)⟩
      have hK2 : y2 K = trs r := by
        rw [hk K (Found.Pnp831.beq_symm i K KD.iK) (Found.Pnp831.beq_symm t K KD.tK)
          (Found.Pnp831.beq_symm W K KD.WK) (Found.Pnp831.beq_symm c K KD.cK)]
        exact upd_same x K _
      obtain ⟨N4, y4, hr⟩ := fmt_run xs q o K Done k i t W a c Bad w T h D KD hP x0 r (s + 1) y2
        (by rw [← e]; lib_nat) hI2 hK2
      have R13 := iruns_seq xs q _ _ _ _ _ x _ y2 R1 (iruns_seq xs q _ 1 _ _ _ _ y2 y2 R2 R3)
      cases hr with
      | inr hb => exact ⟨1 + (N2 + 1) + N4, y4, Or.inr (iruns_seq xs q _ _ _ _ _ x y2 y4 R13 hb)⟩
      | inl hd =>
        obtain ⟨R4, hI4, hG4⟩ := hd
        refine ⟨1 + (N2 + 1) + N4, y4, Or.inl ⟨iruns_seq xs q _ _ _ _ _ x y2 y4 R13 R4, hI4, fun u hu hu' => ?_⟩⟩
        cases Nat.lt_or_ge u (s + 1) with
        | inl lt =>
          have us : u = s := Nat.le_antisymm (Nat.le_of_lt_succ lt) hu
          rw [us]; exact hG
        | inr ge => exact hG4 u ge hu'

end Found.Pnp951

#print axioms Found.Pnp951.pres_rec
#print axioms Found.Pnp951.linv_upd
#print axioms Found.Pnp951.fmt_run
