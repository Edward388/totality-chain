/-
  T330 piece 2912. found/Pnp2912 -- cell 3, step C2c-8b-3: the step count of the whole zeta program.
  zN_le: when |L| 2^k < 2^(w+1), the program zP of Pnp2908 runs at most zB w k |L| steps, where
  zB w k m = k (6 + (24 k + 23) m) + 36 2^k + 1 + (3 (w + 1) + 1) + 2^k (bv (w + 1) m + 8 (w + 1 + m) + 16) + 8
             + (w + 2) + (3 k + 1) + k (2^k (36 (w + 1) + 66) + 12) + 1,
  that is 2^k times a polynomial in k, w and m: the split passes (Pnp2911.splLT_le), the conversion (Pnp2911.cvT_le)
  and the zeta rounds (Pnp2895.loopN_le).
    * cnt_mks, tbl_wds, zB, zN_le, zeta_allB.
  CIC dependence: none.
-/
import found.Pnp2911
import found.Pnp2909
import found.Pnp2895
namespace Found.Pnp2912
set_option autoImplicit false
open Found.Pnp2879 (RunsI)
open Found.Pnp2869 (rep)
open Found.Pnp2897 (mks lensB len_mks)
open Found.Pnp2899 (tblM ps)
open Found.Pnp2902 (AllLen len_mksM splLT)
open Found.Pnp2893 (pw2 loopN)
open Found.Pnp2892 (TblN)
open Found.Pnp2894 (pw2_pos)
open Found.Pnp2895 (loopN_le)
open Found.Pnp2889 (tbl)
open Found.Pnp2891 (mapT mapV)
open Found.Pnp2914 (WdB)
open Found.Pnp2874 (flat)
open Found.Pnp2906 (wds cvT Below blk_wds)
open Found.Pnp2908 (LeN zP zN hlen len_bs below_of)
open Found.Pnp2909 (leN_insL zeta_allL)
open Found.Pnp2910 (cntM)
open Found.Pnp2911 (bv splLT_le cvT_le)
open LibAccZetaTree (zeta insL)

theorem cnt_mks (k : Nat) (L : List (List Nat)) : cntM [mks 0 k L] = L.length := by
  show (mks 0 k L).length + 0 = L.length
  rw [len_mks]
  rfl

theorem tbl_wds (w k : Nat) (L : List (List Nat)) (hB : L.length * pw2 k < 2 ^ (w + 1)) :
    TblN w (0 + 1) (pw2 k) (wds (w + 1) (ps k [mks 0 k L])) := by
  have hB0 : L.length < 2 ^ (w + 1) := by
    have m : L.length * 1 <= L.length * pw2 k := Nat.mul_le_mul_left L.length (pw2_pos k)
    rw [Nat.mul_one] at m
    exact Nat.lt_of_le_of_lt m hB
  have hbl : Below (2 ^ (w + 1)) (ps k [mks 0 k L]) := by
    refine below_of _ L.length hB0 _ ?_
    rw [hlen]
    exact leN_insL k L
  have t := blk_wds w (ps k [mks 0 k L]) hbl
  rw [len_bs] at t
  exact t

/-- the step bound. -/
def zB (w k m : Nat) : Nat :=
  k * (6 + (24 * k + 23) * m) + 36 * pw2 k + 1 + (3 * (w + 1) + 1) +
    (pw2 k * (bv (w + 1) m + (8 * (w + 1 + m) + 16)) + 8) + ((w + 1) + 1) + (3 * k + 1) +
    (k * (pw2 k * (0 + 1) * (36 * (w + 1) + 66) + 12) + 1)

/-- **The step count of the zeta program.** -/
theorem zN_le (w k : Nat) (L : List (List Nat)) (hB : L.length * pw2 k < 2 ^ (w + 1)) : zN w k L <= zB w k L.length := by
  have hl : AllLen (k + 0) [mks 0 k L] := And.intro (len_mksM 0 k L) True.intro
  have s1 := splLT_le k 0 k [mks 0 k L] hl (Nat.le_refl k)
  rw [cnt_mks] at s1
  have s1' : splLT k [mks 0 k L] <= k * (6 + (24 * k + 23) * L.length) + 36 * pw2 k + 1 := by
    have q : 36 * pw2 k * [mks 0 k L].length = 36 * pw2 k := Nat.mul_one _
    rw [q] at s1
    exact Nat.le_trans (Nat.le_add_right _ _) s1
  have hle : LeN L.length (lensB (ps k [mks 0 k L])) := by
    rw [hlen]
    exact leN_insL k L
  have s2 := cvT_le (w + 1) L.length (ps k [mks 0 k L]) hle
  rw [len_bs] at s2
  have s3 := loopN_le w k 0 (wds (w + 1) (ps k [mks 0 k L])) (tbl_wds w k L hB)
  show splLT k [mks 0 k L] + (3 * (w + 1) + 1) + cvT (w + 1) (ps k [mks 0 k L]) + ((w + 1) + 1) + (3 * k + 1) +
    loopN k (wds (w + 1) (ps k [mks 0 k L])) <= zB w k L.length
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right s1' _) s2) _) _) s3

/-- **The zeta program with its step bound.** -/
theorem zeta_allB (w k : Nat) (L : List (List Nat)) (c c2 : List Bool) (x : Nat -> List Bool)
    (hc : c.length = k) (hc2 : c2.length = k) (hB : L.length * pw2 k < 2 ^ (w + 1))
    (h9 : x 9 = tblM [mks 0 k L] []) (h11 : x 11 = c) (h12 : x 12 = c2) (h13 : x 13 = rep (w + 1) true)
    (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) (h10 : x 10 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool => Exists fun ws : List (List Bool) =>
      n <= zB w k L.length /\ RunsI zP n 0 x 374 y /\ y 9 = tbl [ws] [] /\ mapV ws = flat (zeta (insL L k)) /\
      WdB w ws /\ (forall i, 13 < i -> y i = x i) := by
  have ⟨y, ws, r, a, b, d, c'⟩ := zeta_allL w k L c c2 x hc hc2 hB h9 h11 h12 h13 h0 h1 h2 h3 h4 h5 h6 h7 h8 h10
  exact ⟨zN w k L, y, ws, zN_le w k L hB, r, a, b, d, c'⟩

end Found.Pnp2912

#print axioms Found.Pnp2912.cnt_mks
#print axioms Found.Pnp2912.tbl_wds
#print axioms Found.Pnp2912.zN_le
#print axioms Found.Pnp2912.zeta_allB
