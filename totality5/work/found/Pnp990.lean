/-
  T330 piece 990. found/Pnp990 -- the acceptance test with a frame (route (a)-2, route R1: the
  acceptance test of Pnp960 is to sit between the range stage and the pc stage, so the registers
  it does not use must keep their values; the count of Pnp811 already keeps them, and the compare
  loop pops only its counter).

  cmp_eqF: the compare loop reaches Acc with the counter empty and every other register kept.
  acc_yesF: the acceptance test reaches Acc with c empty, t empty and every register outside i, c,
  t kept. acc_specF: the acceptance test as a StageSpec from the record start with c, t empty and
  agreement with x0 outside i, c, t, to the same agreement with c, t empty.
    * cmp_eqF, acc_yesF, acc_specF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp960
import found.Pnp970

namespace Found.Pnp990

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp811 (cnt_record)
open Found.Pnp958 (CmpAt cmp_shift)
open Found.Pnp960 (AccChkAt acc_no)
open Found.Pnp970 (StageSpec)

theorem cmp_eqF (xs : List (List Bool)) (q : List IIns) (R Acc Bad : Nat) : forall (H o : Nat) (x : Nat -> List Bool),
    CmpAt q o R H Acc Bad -> x R = trs H -> Exists fun N => Exists fun y => IRuns xs q N o x Acc y /\ y R = [] /\
      forall r, Nat.beq r R = false -> y r = x r
  | 0, o, x, h, hx => ⟨1, x, irun1_pop_nil xs q o R Acc Bad Bad h.fin x hx, hx, fun _ _ => rfl⟩
  | H + 1, o, x, h, hx => by
    have r1 := irun1_pop_cons xs q o R Bad (o + 0 + 1) (o + 0 + 1) (h.ch 0 (Nat.zero_lt_succ H)) x true (trs H) hx
    obtain ⟨N, y, R2, yR, yk⟩ := cmp_eqF xs q R Acc Bad H (o + 1) (upd x R (trs H)) (cmp_shift q o R H Acc Bad h)
      (upd_same x R _)
    exact ⟨1 + N, y, iruns_seq xs q 1 N o (o + 0 + 1) Acc x _ y r1 R2, yR,
      fun r hr => (yk r hr).trans (upd_other x R r _ hr)⟩

theorem acc_yesF (xs : List (List Bool)) (q : List IIns) (o k i c t H Acc Bad : Nat) (h : AccChkAt q o k i c t H Acc Bad)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hpc : (lg s).pc < w) (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2)) (ht : x t = []) (hc : x c = [])
    (hH : (lg s).pc = H) :
    Exists fun N => Exists fun y => IRuns xs q N o x Acc y /\ y c = [] /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x r := by
  obtain ⟨N1, y1, _, R1, _, y1c, y1t, k1⟩ := cnt_record xs q o k i c t (o + 10) h.cn hic htc hit w lg T s hk hs hpc
    ((x i).length + (lg s).pc) x hx ht (Nat.le_refl _)
  rw [hc, Found.Pnp785.app_nil', hH] at y1c
  obtain ⟨N2, y2, R2, y2c, k2⟩ := cmp_eqF xs q c Acc Bad H (o + 10) y1 h.cm y1c
  refine ⟨N1 + N2, y2, iruns_seq xs q N1 N2 o (o + 10) Acc x y1 y2 R1 R2, y2c, ?_, fun r ri rc rt => ?_⟩
  · rw [k2 t htc]; exact y1t
  · rw [k2 r rc]; exact k1 r ri rc rt

theorem acc_specF (xs : List (List Bool)) (q : List IIns) (o k i c t H Acc Bad : Nat) (h : AccChkAt q o k i c t H Acc Bad)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hpc : (lg s).pc < w) (x0 : Nat -> List Bool) :
    StageSpec xs q o Acc Bad
      (fun x => binV (x i) = s * (w + 2) /\ x t = [] /\ x c = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> x r = x0 r)
      (fun y => y c = [] /\ y t = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x0 r)
      ((lg s).pc = H) := by
  refine ⟨fun x hx hH => ?_, fun x hx hn => acc_no xs q o k i c t H Acc Bad h hic htc hit w lg T s hk hs hpc x
    hx.1 hx.2.1 hx.2.2.1 hn⟩
  obtain ⟨N, y, R, yc, yt, yk⟩ := acc_yesF xs q o k i c t H Acc Bad h hic htc hit w lg T s hk hs hpc x hx.1 hx.2.1
    hx.2.2.1 hH
  exact ⟨N, y, R, yc, yt, fun r ri rc rt => (yk r ri rc rt).trans (hx.2.2.2 r ri rc rt)⟩

end Found.Pnp990

#print axioms Found.Pnp990.cmp_eqF
#print axioms Found.Pnp990.acc_yesF
#print axioms Found.Pnp990.acc_specF
