/-
  T330 piece 1078. found/Pnp1078 -- the run to the last record within a step bound (route (a)-2,
  route R1, the time count (viii): the clears of registers 30, 33, 34 cost their lengths plus one,
  the copy of T' + 1 ones costs 7 (T' + 1) + 2 steps, one pop, and the format loop over T' records
  at most T' (cF w c + 2) + 1 steps (Pnp1043); after it register 30, cleared before the loop, has
  at most that many bits (Pnp1016)).

  lpB: the bound. last_preB: last_pre of Pnp991 with the bound and the length of register 30.
    * lpB, last_preB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp991
import found.Pnp1043
import found.Pnp1016

namespace Found.Pnp1078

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

open Found.Pnp991 (LastAt Fr5)
open Found.Pnp1037 (cF)

def lpB (L T' w c : Nat) : Nat := L + 1 + (L + 1) + (L + 1) + (7 * (T' + 1) + 2) + 1 + (T' * (cF w c + 2) + 1)

theorem last_preB (P c : Nat) (hIc : forall l, binV l < P -> 6 * Found.Pnp779.lead l + 3 <= c)
    (xs : List (List Bool)) (q : List IIns) (o k H Acc Bad Dn : Nat) (h : LastAt q o k H Acc Bad Dn)
    (w : Nat) (lg : Nat -> Ev) (T' : Nat) (hk : nthS xs k = some (encLog w lg (T' + 1)))
    (hpw : forall u, u < T' + 1 -> (lg u).pc < w) (x0 x : Nat -> List Bool)
    (hI : RInv 30 31 32 2 w (T' + 1) x) (h19 : x 19 = trs (T' + 1)) (hF : Fr5 x0 x)
    (L : Nat) (l30 : (x 30).length <= L) (l33 : (x 33).length <= L) (l34 : (x 34).length <= L)
    (hT : T' * (w + 2) <= P) :
    Exists fun N => Exists fun y => N <= lpB L T' w c /\ IRuns xs q N o x Dn y /\ (y 30).length <= T' * (cF w c + 2) + 1 /\ binV (y 30) = T' * (w + 2) /\ y 31 = [] /\ y 33 = [] /\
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
  obtain ⟨N6, y6, b6, R6, ⟨⟨y630, y631, _, _, y633⟩, k6⟩⟩ := Found.Pnp1043.fmt_okB P c hIc xs q (o + 11) 34 Dn k 30 31 32 2 33 Bad w T'
    h.lp DD KD y5 hT T' 0 y5 (Nat.zero_add T') l0 (upd_same y4 34 _) hG
  have L6 : (y6 30).length <= T' * (cF w c + 2) + 1 := by
    refine Nat.le_trans (Found.Pnp1016.iruns_len xs q N6 _ _ y5 y6 R6 30) ?_
    rw [k5 30 rfl, k4 30 rfl rfl rfl, k3 30 rfl, k2 30 rfl, y130]
    exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add N6)) b6
  have b1 : (x 30).length + 1 + ((y1 33).length + 1) + ((y2 34).length + 1) + (7 * (T' + 1) + 2) + 1 + N6 <= lpB L T' w c := by
    rw [k1 33 rfl, k2 34 rfl, k1 34 rfl]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right l30 1) (Nat.add_le_add_right l33 1)) (Nat.add_le_add_right l34 1)) _) 1) b6
  refine ⟨_, y6, b1, iruns_seq xs q _ N6 o (o + 11) Dn x y5 y6
    (iruns_seq xs q _ 1 o (o + 10) (o + 11) x y4 y5
      (iruns_seq xs q _ _ o (o + 3) (o + 10) x y3 y4
        (iruns_seq xs q _ _ o (o + 2) (o + 3) x y2 y3 (iruns_seq xs q _ _ o (o + 1) (o + 2) x y1 y2 R1 R2) R3)
        (by have e : o + 3 + 7 = o + 10 := Nat.add_assoc o 3 7
            rw [e] at R4; exact R4)) R5) R6, L6, y630, y631, y633, fun r r30 r31 r32 r33 r34 => ?_⟩
  rw [k6 r r30 r31 r32 r33 r34, k5 r r34]
  cases Nat.decEq r 19 with
  | isTrue e =>
    rw [e, y419, ← h19, ← hF 19 rfl rfl rfl rfl rfl]
  | isFalse ne =>
    rw [k4 r (Found.Pnp927.ne_beq r 19 ne) r34 r33, k3 r r34, k2 r r33, k1 r r30]
    exact hF r r30 r31 r32 r33 r34

end Found.Pnp1078

#print axioms Found.Pnp1078.last_preB
