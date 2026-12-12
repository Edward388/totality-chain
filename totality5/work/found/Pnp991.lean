/-
  T330 piece 991. found/Pnp991 -- the acceptance test on the last record (route (a)-2, route R1:
  after the range stage register 30 is at the end of the log; clearing it and running the format
  loop again for T - 1 records puts it at the start of record T - 1, where the acceptance test of
  Pnp990 reads the pc; the registers outside 30 to 34 keep their values).

  LastAt: clears of 30, 33, 34, a copy of register 19 into 34, one pop of 34, the format loop with
  counter 34, and the acceptance test on registers 30, 33, 31. Fr5 x0 x: x agrees with x0 outside
  30 to 34. last_spec: from RInv T (registers 30, 31, 32, 2) with T = T' + 1 ones in 19 and Fr5
  x0, a StageSpec to Fr5 x0 with condition: the pc of record T' is H.
    * LastAt, Fr5; last_pre, last_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp990
import found.Pnp972
import found.Pnp973
import found.Pnp861
import found.Pnp967
import found.Pnp927

namespace Found.Pnp991

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_cons)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp948 (Dst)
open Found.Pnp951 (FmtLoopAt KDst LInv)
open Found.Pnp960 (AccChkAt)
open Found.Pnp967 (RInv)
open Found.Pnp970 (StageSpec)
open Found.Pnp990 (acc_specF)

structure LastAt (q : List IIns) (o k H Acc Bad Dn : Nat) : Prop where
  c30 : ClrAt q o 30 (o + 1)
  c33 : ClrAt q (o + 1) 33 (o + 2)
  c34 : ClrAt q (o + 2) 34 (o + 3)
  du : DupAt q (o + 3) 19 34 33
  pp : inthI q (o + 10) = some (.base (.pop 34 Bad (o + 11) (o + 11)))
  lp : FmtLoopAt q (o + 11) 34 Dn k 30 31 32 2 33 Bad
  ac : AccChkAt q Dn k 30 33 31 H Acc Bad

def Fr5 (x0 x : Nat -> List Bool) : Prop :=
  forall r, Nat.beq r 30 = false -> Nat.beq r 31 = false -> Nat.beq r 32 = false -> Nat.beq r 33 = false ->
    Nat.beq r 34 = false -> x r = x0 r

theorem last_pre (xs : List (List Bool)) (q : List IIns) (o k H Acc Bad Dn : Nat) (h : LastAt q o k H Acc Bad Dn)
    (w : Nat) (lg : Nat -> Ev) (T' : Nat) (hk : nthS xs k = some (encLog w lg (T' + 1)))
    (hpw : forall u, u < T' + 1 -> (lg u).pc < w) (x0 x : Nat -> List Bool)
    (hI : RInv 30 31 32 2 w (T' + 1) x) (h19 : x 19 = trs (T' + 1)) (hF : Fr5 x0 x) :
    Exists fun N => Exists fun y => IRuns xs q N o x Dn y /\ binV (y 30) = T' * (w + 2) /\ y 31 = [] /\ y 33 = [] /\
      Fr5 x0 y := by
  obtain ⟨_, x31, x32, x2⟩ := hI
  obtain ⟨y1, R1, y130, k1⟩ := clr_run xs q o 30 (o + 1) h.c30 (x 30) x rfl
  obtain ⟨y2, R2, y233, k2⟩ := clr_run xs q (o + 1) 33 (o + 2) h.c33 (y1 33) y1 rfl
  obtain ⟨y3, R3, y334, k3⟩ := clr_run xs q (o + 2) 34 (o + 3) h.c34 (y2 34) y2 rfl
  have e19 : y3 19 = trs (T' + 1) := by rw [k3 19 rfl, k2 19 rfl, k1 19 rfl]; exact h19
  obtain ⟨y4, R4, y419, y434, y433, k4⟩ := dup_run xs q (o + 3) 19 34 33 h.du rfl rfl rfl (T' + 1) y3 e19
    (by rw [k3 33 rfl]; exact y233)
  rw [y334, Found.Pnp785.app_nil'] at y434
  have R5 := irun1_pop_cons xs q (o + 10) 34 Bad (o + 11) (o + 11) h.pp y4 true (trs T') y434
  let y5 := upd y4 34 (trs T')
  have k5 : forall r, Nat.beq r 34 = false -> y5 r = y4 r := fun r hr => upd_other y4 34 r _ hr
  have DD : Dst 30 31 32 2 33 := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have KD : KDst 34 30 31 32 2 33 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have l0 : LInv 30 31 32 2 33 34 w y5 0 y5 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ _ _ _ => rfl⟩
    · rw [k5 30 rfl, k4 30 rfl rfl rfl, k3 30 rfl, k2 30 rfl, y130, Nat.zero_mul]; rfl
    · rw [k5 31 rfl, k4 31 rfl rfl rfl, k3 31 rfl, k2 31 rfl, k1 31 rfl]; exact x31
    · rw [k5 32 rfl, k4 32 rfl rfl rfl, k3 32 rfl, k2 32 rfl, k1 32 rfl]; exact x32
    · rw [k5 2 rfl, k4 2 rfl rfl rfl, k3 2 rfl, k2 2 rfl, k1 2 rfl]; exact x2
    · rw [k5 33 rfl]; exact y433
  have hG : forall u, 0 <= u -> u < T' -> Found.Pnp948.RecG xs k w u := fun u _ hu =>
    Found.Pnp973.log_recG xs k w lg (T' + 1) hk (fun t ht => Nat.le_of_lt (hpw t ht)) u (Nat.lt_succ_of_lt hu)
  obtain ⟨N6, y6, R6, ⟨⟨y630, y631, _, _, y633⟩, k6⟩⟩ := Found.Pnp972.fmt_ok xs q (o + 11) 34 Dn k 30 31 32 2 33 Bad w T'
    h.lp DD KD y5 T' 0 y5 (Nat.zero_add T') l0 (upd_same y4 34 _) hG
  refine ⟨_, y6, iruns_seq xs q _ N6 o (o + 11) Dn x y5 y6
    (iruns_seq xs q _ 1 o (o + 10) (o + 11) x y4 y5
      (iruns_seq xs q _ _ o (o + 3) (o + 10) x y3 y4
        (iruns_seq xs q _ _ o (o + 2) (o + 3) x y2 y3 (iruns_seq xs q _ _ o (o + 1) (o + 2) x y1 y2 R1 R2) R3)
        (by have e : o + 3 + 7 = o + 10 := Nat.add_assoc o 3 7
            rw [e] at R4; exact R4)) R5) R6, y630, y631, y633, fun r r30 r31 r32 r33 r34 => ?_⟩
  rw [k6 r r30 r31 r32 r33 r34, k5 r r34]
  cases Nat.decEq r 19 with
  | isTrue e =>
    rw [e, y419, ← h19, ← hF 19 rfl rfl rfl rfl rfl]
  | isFalse ne =>
    rw [k4 r (Found.Pnp927.ne_beq r 19 ne) r34 r33, k3 r r34, k2 r r33, k1 r r30]
    exact hF r r30 r31 r32 r33 r34

theorem last_spec (xs : List (List Bool)) (q : List IIns) (o k H Acc Bad Dn : Nat) (h : LastAt q o k H Acc Bad Dn)
    (w : Nat) (lg : Nat -> Ev) (T' : Nat) (hk : nthS xs k = some (encLog w lg (T' + 1)))
    (hpw : forall u, u < T' + 1 -> (lg u).pc < w) (x0 : Nat -> List Bool) :
    StageSpec xs q o Acc Bad (fun x => RInv 30 31 32 2 w (T' + 1) x /\ x 19 = trs (T' + 1) /\ Fr5 x0 x) (Fr5 x0)
      ((lg T').pc = H) := by
  have A := fun y => acc_specF xs q Dn k 30 33 31 H Acc Bad h.ac rfl rfl rfl w lg (T' + 1) T' hk (Nat.lt_succ_self T')
    (hpw T' (Nat.lt_succ_self T')) y
  refine ⟨fun x hx hH => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N1, y1, R1, p30, p31, p33, f1⟩ := last_pre xs q o k H Acc Bad Dn h w lg T' hk hpw x0 x hx.1 hx.2.1 hx.2.2
    obtain ⟨N2, y2, R2, _, _, f2⟩ := (A y1).1 y1 ⟨p30, p31, p33, fun _ _ _ _ => rfl⟩ hH
    exact ⟨_, y2, iruns_seq xs q N1 N2 o Dn Acc x y1 y2 R1 R2,
      fun r r30 r31 r32 r33 r34 => (f2 r r30 r33 r31).trans (f1 r r30 r31 r32 r33 r34)⟩
  · obtain ⟨N1, y1, R1, p30, p31, p33, _⟩ := last_pre xs q o k H Acc Bad Dn h w lg T' hk hpw x0 x hx.1 hx.2.1 hx.2.2
    obtain ⟨N2, y2, R2⟩ := (A y1).2 y1 ⟨p30, p31, p33, fun _ _ _ _ => rfl⟩ hn
    exact ⟨_, y2, iruns_seq xs q N1 N2 o Dn Bad x y1 y2 R1 R2⟩

end Found.Pnp991

#print axioms Found.Pnp991.last_pre
#print axioms Found.Pnp991.last_spec
