/-
  T330 piece 2910. found/Pnp2910 -- cell 3, step C2c-8b-1: the exact cost of one split pass.
  For a table whose masks all have l + 1 bits, with nb blocks and cnt masks in all, one split pass costs
  tpT = 4 + 36 nb + (24 l + 23) cnt steps (tpT_eq). Pieces: a block move costs |B| (8 l + 7) + 3 (bmvN_len), one block of
  the forward loop costs 20 + 16 (l + 1) |M| (tpN_eq), the reversal loop costs 1 + 8 nb + (8 l + 7) cnt (revT_len) and
  does not depend on the block order (revT_revB). A pass keeps the number of masks (cnt_msp) and doubles the blocks.
    * len_nilL, bits_len, bmvN_len, len_hd, tpN_eq, cntM, fwdT_eq, revT_revB, revT_len, all_msp, len_msp, cnt_msp,
      tpT_eq.
  CIC dependence: none.
-/
import found.Pnp2902
import lib.Semi
namespace Found.Pnp2910
set_option autoImplicit false
open Found.Pnp2886 (bmvN)
open Found.Pnp2897 (hd0 hd1 msp)
open Found.Pnp2898 (NE splN splN_eq bits)
open Found.Pnp2887 (revAppL)
open Found.Pnp2899 (len_revAppL)
open Found.Pnp2900 (tpN fwdT revB AllNE)
open Found.Pnp2901 (revN1 revT tpT)
open Found.Pnp2902 (LenM AllLen ne_len len_hd0 len_hd1 len_rev)

theorem len_nilL : ([] : List (List Bool)).length = 0 := rfl

theorem bits_len (l : Nat) : forall (M : List (List Bool)), LenM l M -> bits M = l * M.length
  | [], _ => rfl
  | q :: M, h => by
    show q.length + bits M = l * (M.length + 1)
    rw [h.1, bits_len l M h.2]
    generalize M.length = n
    lib_nat

theorem bmvN_len (l : Nat) : forall (B : List (List Bool)), LenM l B -> bmvN B = B.length * (8 * l + 7) + 3
  | [], _ => by
    show bmvN [] = 0 * (8 * l + 7) + 3
    rw [Nat.zero_mul]; rfl
  | q :: B, h => by
    show (4 * q.length + 2) + 1 + (2 + (4 * q.length + 1)) + 1 + bmvN B = (B.length + 1) * (8 * l + 7) + 3
    rw [h.1, bmvN_len l B h.2]
    generalize B.length = n
    lib_nat

theorem len_hd : forall (M : List (List Bool)), NE M -> (hd0 M).length + (hd1 M).length = M.length
  | [], _ => rfl
  | [] :: _, h => nomatch h
  | (false :: q) :: M, h => by
    show ((hd0 M).length + 1) + (hd1 M).length = M.length + 1
    rw [← len_hd M h]
    generalize (hd0 M).length = a
    generalize (hd1 M).length = b
    lib_nat
  | (true :: q) :: M, h => by
    show (hd0 M).length + ((hd1 M).length + 1) = M.length + 1
    rw [← len_hd M h]
    generalize (hd0 M).length = a
    generalize (hd1 M).length = b
    lib_nat

/-- **One block of the forward loop.** -/
theorem tpN_eq (l : Nat) (M : List (List Bool)) (h : LenM (l + 1) M) : tpN M = 20 + 16 * (l + 1) * M.length := by
  have ne := ne_len l M h
  show 1 + 1 + 1 + 1 + 1 + splN M + 1 + 1 + bmvN (revAppL (hd0 M) []) + 1 + 1 + 1 + bmvN (revAppL (hd1 M) []) + 1 + 1 =
    20 + 16 * (l + 1) * M.length
  rw [splN_eq M ne, bits_len (l + 1) M h, bmvN_len l _ (len_rev l _ [] (len_hd0 l M h) True.intro),
    bmvN_len l _ (len_rev l _ [] (len_hd1 l M h) True.intro), len_revAppL, len_revAppL, len_nilL, ← len_hd M ne]
  generalize (hd0 M).length = a
  generalize (hd1 M).length = b
  lib_nat

/-- the number of masks in all blocks. -/
def cntM : List (List (List Bool)) -> Nat
  | [] => 0
  | B :: bs => B.length + cntM bs

theorem fwdT_eq (l : Nat) : forall (bs : List (List (List Bool))), AllLen (l + 1) bs ->
    fwdT bs = 1 + 20 * bs.length + 16 * (l + 1) * cntM bs
  | [], _ => rfl
  | M :: bs, h => by
    show tpN M + fwdT bs = 1 + 20 * (bs.length + 1) + 16 * (l + 1) * (M.length + cntM bs)
    rw [tpN_eq l M h.1, fwdT_eq l bs h.2]
    generalize M.length = a
    generalize bs.length = b
    generalize cntM bs = c
    lib_nat

theorem revT_revB : forall (X A : List (List (List Bool))), revT (revB X A) + 1 = revT X + revT A
  | [], A => Nat.add_comm (revT A) 1
  | B :: X, A => by
    show revT (revB X (B :: A)) + 1 = (revN1 B + revT X) + revT A
    rw [revT_revB X (B :: A)]
    show revT X + (revN1 B + revT A) = (revN1 B + revT X) + revT A
    generalize revT X = a
    generalize revN1 B = b
    generalize revT A = c
    lib_nat

theorem revT_len (l : Nat) : forall (X : List (List (List Bool))), AllLen l X ->
    revT X = 1 + 8 * X.length + cntM X * (8 * l + 7)
  | [], _ => by
    show 1 = 1 + 8 * 0 + 0 * (8 * l + 7)
    rw [Nat.zero_mul]
  | B :: X, h => by
    show (1 + 1 + 1 + bmvN B + 1 + 1) + revT X = 1 + 8 * (X.length + 1) + (B.length + cntM X) * (8 * l + 7)
    rw [bmvN_len l B h.1, revT_len l X h.2]
    generalize B.length = a
    generalize X.length = b
    generalize cntM X = c
    lib_nat

theorem all_msp (l : Nat) : forall (bs : List (List (List Bool))), AllLen (l + 1) bs -> AllLen l (msp bs)
  | [], _ => True.intro
  | B :: bs, h => And.intro (len_hd0 l B h.1) (And.intro (len_hd1 l B h.1) (all_msp l bs h.2))

theorem len_msp : forall (bs : List (List (List Bool))), (msp bs).length = bs.length + bs.length
  | [] => rfl
  | _ :: bs => by
    show (msp bs).length + 1 + 1 = (bs.length + 1) + (bs.length + 1)
    rw [len_msp bs]
    generalize bs.length = n
    lib_nat

theorem cnt_msp (l : Nat) : forall (bs : List (List (List Bool))), AllLen (l + 1) bs -> cntM (msp bs) = cntM bs
  | [], _ => rfl
  | B :: bs, h => by
    show (hd0 B).length + ((hd1 B).length + cntM (msp bs)) = B.length + cntM bs
    rw [cnt_msp l bs h.2, ← len_hd B (ne_len l B h.1)]
    generalize (hd0 B).length = a
    generalize (hd1 B).length = b
    generalize cntM bs = c
    lib_nat

/-- **The exact cost of one split pass.** -/
theorem tpT_eq (l : Nat) (bs : List (List (List Bool))) (h : AllLen (l + 1) bs) :
    tpT bs = 4 + 36 * bs.length + (24 * l + 23) * cntM bs := by
  have e : revT (revB (msp bs) []) = revT (msp bs) := Nat.succ.inj (revT_revB (msp bs) [])
  show 1 + fwdT bs + 1 + revT (revB (msp bs) []) = _
  rw [e, fwdT_eq l bs h, revT_len l (msp bs) (all_msp l bs h), len_msp, cnt_msp l bs h]
  generalize bs.length = a
  generalize cntM bs = c
  lib_nat

end Found.Pnp2910

#print axioms Found.Pnp2910.len_nilL
#print axioms Found.Pnp2910.bits_len
#print axioms Found.Pnp2910.bmvN_len
#print axioms Found.Pnp2910.len_hd
#print axioms Found.Pnp2910.tpN_eq
#print axioms Found.Pnp2910.fwdT_eq
#print axioms Found.Pnp2910.revT_revB
#print axioms Found.Pnp2910.revT_len
#print axioms Found.Pnp2910.all_msp
#print axioms Found.Pnp2910.len_msp
#print axioms Found.Pnp2910.cnt_msp
#print axioms Found.Pnp2910.tpT_eq
