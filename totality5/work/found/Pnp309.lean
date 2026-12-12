/-
  T330 piece 309. found/Pnp309 -- a decision program as a succinct tableau instance
  (route W, step W4c (2)).

  For a register program D deciding L within T0 steps (DecT), take the track machine MZ D of
  Pnp294 with k1 + 1 = K (MZ D) tracks (hK), its rule, its start-row table, and the acceptance bit
  N D. For every L1 >= 2 with Tz T0 |x| <= 2^L1, L x is true exactly when the succinct instance
  SSa of width L1 + 1 for x holds (lx_ss): Pnp296 gives the tableau CNF of depth 2^L1 and width
  2^(L1+1) - 1, and Pnp308 turns it into the succinct instance.
    * kk, NN, qq, hK, four_le, wt_le, lx_ss.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp308
import found.Pnp296

namespace Found.Pnp309

open Found.Pnp8 (cnfv)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp43
open Found.Pnp44 (lay)
open Found.Owf295 (val)
open Found.Pnp280 (DecT)
open Found.Pnp292 (RD)
open Found.Pnp294 (DC MZ d0 Tz jsZ)
open Found.Pnp297 (ones ones_val)
open Found.Pnp302 (pow2_pos)
open Found.Pnp308 (SSa ss_iff)

def kk (D : List Ins) : Nat := (MZ D).m + 1 + (MZ D).k
def NN (D : List Ins) : Nat := (DC D).length + 5
def qq (D : List Ins) : List Bool := (d0 D []).q

theorem hK (D : List Ins) : K (MZ D) = kk D + 1 :=
  Nat.add_right_comm ((MZ D).m + 1) 1 (MZ D).k

theorem four_le : forall n : Nat, 4 <= pow2 (n + 2)
  | n => by
    show 2 + 2 <= pow2 (n + 1) + pow2 (n + 1)
    have p2 : 2 <= pow2 (n + 1) := Nat.add_le_add (pow2_pos n) (pow2_pos n)
    exact Nat.add_le_add p2 p2

theorem wt_le (L1 : Nat) (h : 2 <= L1) : pow2 L1 + 2 <= val (ones L1) + val (ones L1) := by
  have ⟨e, he⟩ := Found.Pnp308.le_dest 2 L1 h
  have h4 : 4 <= pow2 L1 := by rw [he, Nat.add_comm 2 e]; exact four_le e
  have ho := ones_val L1
  have h3 : 3 <= val (ones L1) := by
    rw [<- ho] at h4
    exact Nat.le_of_succ_le_succ h4
  rw [<- ho]
  show val (ones L1) + 1 + 2 <= _
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left h3 _

theorem lx_ss (D : List Ins) (T0 : Nat -> Nat) (L : List Bool -> Bool) (hD : DecT D T0 L) (x : List Bool)
    (L1 : Nat) (h2 : 2 <= L1) (hT : Tz T0 x.length <= pow2 L1) :
    L x = true <-> SSa (rule (MZ D)) (kk D) (MZ D).m (RD (DC D)) (NN D) (qq D) L1 x := by
  have h1 := Found.Pnp296.lx_cnfG D T0 L hD x (pow2 L1) (val (ones L1) + val (ones L1)) hT (wt_le L1 h2)
  rw [hK D] at h1
  have h3 := ss_iff (rule (MZ D)) (kk D) (MZ D).m (RD (DC D)) (NN D) (qq D) L1 x (lay (MZ D) (d0 D x))
    (fun j b => Found.Pnp306.lay_pin D x j b) (Nat.le_trans (Nat.le_succ 1) h2)
  exact h1.trans h3.symm

end Found.Pnp309

#print axioms Found.Pnp309.hK
#print axioms Found.Pnp309.four_le
#print axioms Found.Pnp309.wt_le
#print axioms Found.Pnp309.lx_ss
