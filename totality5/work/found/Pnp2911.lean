/-
  T330 piece 2911. found/Pnp2911 -- cell 3, step C2c-8b-2: bounds on the split passes and the conversion.
  splLT_le: j split passes on a table with nb blocks and c masks of j + e <= K bits cost at most
  j (6 + (24 K + 23) c) + 36 2^j nb + 1 steps (with 36 nb to spare). cvT_le: the conversion of a table with nb blocks of
  at most N empty masks each, to words of W bits, costs at most nb (N (6 (W + N) + 6) + 11 W + 4 N + 11 + 8 (W + N) + 16)
  + 8 steps. Pieces: aK_le, incB_le, the counter loop cntN_le, cvBN_le, cvF_le, the reversal rvN_revB, rvN_wds.
    * len_rvB, cnt_rvB, splLT_le, aK_le, incB_le, cntN_le, incN_lenle, cvBN_le, bv_mono, cvF_le, rvN_revB, cancel3,
      rvN_wds, cvT_le.
  CIC dependence: none.
-/
import found.Pnp2910
import found.Pnp2908
import lib.Semi
namespace Found.Pnp2911
set_option autoImplicit false
open Found.Pnp20 (revApp)
open Found.Pnp2883 (len_revApp)
open Found.Pnp2886 (bmvN)
open Found.Pnp2887 (revAppL)
open Found.Pnp2897 (msp lensB)
open Found.Pnp2899 (rvB len_revAppL)
open Found.Pnp2900 (revB)
open Found.Pnp2901 (tpT)
open Found.Pnp2902 (AllLen all_pass splLT)
open Found.Pnp2893 (pw2)
open Found.Pnp2869 (incB aK rep)
open Found.Pnp2903 (incN len_rep)
open Found.Pnp2904 (cntN incSt)
open Found.Pnp2905 (wd cvBN cvF revC)
open Found.Pnp2906 (rvN wds cvT revC_wds)
open Found.Pnp2908 (LeN)
open Found.Pnp2910 (cntM tpT_eq len_msp cnt_msp)

theorem len_rvB : forall (bs : List (List (List Bool))), (rvB bs).length = bs.length
  | [] => rfl
  | _ :: bs => congrArg (fun t => t + 1) (len_rvB bs)

theorem cnt_rvB : forall (bs : List (List (List Bool))), cntM (rvB bs) = cntM bs
  | [] => rfl
  | B :: bs => by
    show (revAppL B []).length + cntM (rvB bs) = B.length + cntM bs
    rw [len_revAppL, cnt_rvB bs]
    rfl

/-- **The split passes cost at most j (6 + (24 K + 23) c) + 36 2^j nb + 1 steps.** -/
theorem splLT_le (K e : Nat) : forall (j : Nat) (bs : List (List (List Bool))), AllLen (j + e) bs -> j + e <= K ->
    splLT j bs + 36 * bs.length <= j * (6 + (24 * K + 23) * cntM bs) + 36 * pw2 j * bs.length + 1
  | 0, bs, _, _ => by
    show 1 + 36 * bs.length <= 0 * (6 + (24 * K + 23) * cntM bs) + 36 * 1 * bs.length + 1
    rw [Nat.zero_mul]
    generalize bs.length = nb
    exact Nat.le_of_eq (by lib_nat)
  | j + 1, bs, h, hK => by
    rw [Nat.add_right_comm j 1 e] at h hK
    have hK' : j + e <= K := Nat.le_trans (Nat.le_succ (j + e)) hK
    have ih := splLT_le K e j (rvB (msp bs)) (all_pass (j + e) bs h) hK'
    rw [len_rvB, len_msp, cnt_rvB, cnt_msp (j + e) bs h] at ih
    show 1 + tpT bs + 1 + splLT j (rvB (msp bs)) + 36 * bs.length <=
      (j + 1) * (6 + (24 * K + 23) * cntM bs) + 36 * (pw2 j + pw2 j) * bs.length + 1
    rw [tpT_eq (j + e) bs h]
    have m : (24 * (j + e) + 23) * cntM bs <= (24 * K + 23) * cntM bs :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hK') 23)
    generalize splLT j (rvB (msp bs)) = T at ih
    generalize (24 * (j + e) + 23) * cntM bs = A at m
    generalize (24 * K + 23) * cntM bs = Bk at m ih
    generalize bs.length = nb at ih
    generalize pw2 j = p at ih
    calc 1 + (4 + 36 * nb + A) + 1 + T + 36 * nb = (6 + A) + (T + 36 * (nb + nb)) := by lib_nat
      _ <= (6 + Bk) + (j * (6 + Bk) + 36 * p * (nb + nb) + 1) := Nat.add_le_add (Nat.add_le_add_left m 6) ih
      _ = (j + 1) * (6 + Bk) + 36 * (p + p) * nb + 1 := by lib_nat

theorem aK_le : forall (c : List Bool), aK c <= c.length
  | [] => Nat.le_refl 0
  | false :: _ => Nat.zero_le _
  | true :: l => Nat.succ_le_succ (aK_le l)

theorem incB_le : forall (c : List Bool), (incB c).length <= c.length + 1
  | [] => Nat.le_refl 1
  | false :: l => Nat.le_succ (l.length + 1)
  | true :: l => Nat.succ_le_succ (incB_le l)

/-- **The counter loop.** -/
theorem cntN_le : forall (n : Nat) (c : List Bool), cntN n c <= n * (6 * (c.length + n) + 6) + 2
  | 0, c => by
    show 2 <= 0 * (6 * (c.length + 0) + 6) + 2
    rw [Nat.zero_mul]
    exact Nat.le_refl 2
  | n + 1, c => by
    have ih := cntN_le n (incB c)
    have hb := incB_le c
    have ha := aK_le c
    show 1 + 1 + ((3 * aK c + 2) + (3 * aK c + 1)) + 1 + cntN n (incB c) <= (n + 1) * (6 * (c.length + (n + 1)) + 6) + 2
    have m1 : n * (6 * ((incB c).length + n) + 6) <= n * (6 * ((c.length + 1) + n) + 6) :=
      Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.add_le_add_right hb n)) 6)
    have m0 : 1 + 1 + ((3 * aK c + 2) + (3 * aK c + 1)) + 1 <= 1 + 1 + ((3 * c.length + 2) + (3 * c.length + 1)) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 3 ha) 2)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 3 ha) 1)) (1 + 1)) 1
    have s := Nat.add_le_add m0 (Nat.le_trans ih (Nat.add_le_add_right m1 2))
    refine Nat.le_trans s ?_
    generalize c.length = L
    refine Nat.le_trans (Nat.le_add_right _ (6 * n + 6)) (Nat.le_of_eq ?_)
    lib_nat

theorem incN_lenle : forall (n : Nat) (c : List Bool), (incN n c).length <= c.length + n
  | 0, _ => Nat.le_refl _
  | n + 1, c => Nat.le_trans (incB_le (incN n c)) (Nat.add_le_add_right (incN_lenle n c) 1)

/-- the bound for one block of the conversion. -/
def bv (W n : Nat) : Nat := n * (6 * (W + n) + 6) + 11 * W + 4 * n + 11

theorem cvBN_le (W n : Nat) : cvBN W n <= bv W n := by
  have h1 := cntN_le n (rep W false)
  rw [len_rep] at h1
  have h2 := incN_lenle n (rep W false)
  rw [len_rep] at h2
  show 1 + ((4 * W + 1) + (3 * W + 1)) + cntN n (rep W false) + 1 + 1 + (2 + (4 * (incN n (rep W false)).length + 1)) + 1
    <= n * (6 * (W + n) + 6) + 11 * W + 4 * n + 11
  generalize cntN n (rep W false) = t at h1
  generalize (incN n (rep W false)).length = u at h2
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left h1 _) 1) 1) (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h2) 2) 1)) 1)
    (Nat.le_of_eq ?_)
  lib_nat

theorem bv_mono (W n N : Nat) (h : n <= N) : bv W n <= bv W N :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul h (Nat.add_le_add_right
    (Nat.mul_le_mul_left 6 (Nat.add_le_add_left h W)) 6)) _) (Nat.mul_le_mul_left 4 h)) 11

theorem cvF_le (W N : Nat) : forall (bs : List (List (List Bool))), LeN N (lensB bs) ->
    cvF W bs <= bs.length * bv W N + 1
  | [], _ => by
    show 1 <= 0 * bv W N + 1
    rw [Nat.zero_mul]
    exact Nat.le_refl 1
  | B :: bs, h => by
    show cvBN W B.length + cvF W bs <= (bs.length + 1) * bv W N + 1
    have s := Nat.add_le_add (Nat.le_trans (cvBN_le W B.length) (bv_mono W B.length N h.1)) (cvF_le W N bs h.2)
    refine Nat.le_trans s (Nat.le_of_eq ?_)
    generalize bv W N = v
    generalize bs.length = nb
    lib_nat

theorem rvN_revB : forall (X A : List (List (List Bool))), rvN (revB X A) + 3 = rvN X + rvN A
  | [], A => Nat.add_comm (rvN A) 3
  | B :: X, A => by
    show rvN (revB X (B :: A)) + 3 = (2 + 1 + 1 + 1 + bmvN B + 1 + rvN X) + rvN A
    rw [rvN_revB X (B :: A)]
    show rvN X + (2 + 1 + 1 + 1 + bmvN B + 1 + rvN A) = _
    generalize rvN X = a
    generalize bmvN B = b
    generalize rvN A = c
    lib_nat

theorem cancel3 (a b : Nat) (h : a + 3 = b + 3) : a = b := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))

theorem rvN_wds (W N : Nat) : forall (bs : List (List (List Bool))), LeN N (lensB bs) ->
    rvN (wds W bs) <= bs.length * (8 * (W + N) + 16) + 3
  | [], _ => by
    show 2 + 1 <= 0 * (8 * (W + N) + 16) + 3
    rw [Nat.zero_mul]
    exact Nat.le_refl 3
  | B :: bs, h => by
    show 2 + 1 + 1 + 1 + bmvN [wd W B.length] + 1 + rvN (wds W bs) <= (bs.length + 1) * (8 * (W + N) + 16) + 3
    have hw : (wd W B.length).length <= W + N := by
      show (revApp (incN B.length (rep W false)) []).length <= W + N
      rw [len_revApp]
      have q := incN_lenle B.length (rep W false)
      rw [len_rep] at q
      exact Nat.le_trans q (Nat.add_le_add_left h.1 W)
    show 2 + 1 + 1 + 1 + ((4 * (wd W B.length).length + 2) + 1 + (2 + (4 * (wd W B.length).length + 1)) + 1 + 3) + 1 +
      rvN (wds W bs) <= _
    have ih := rvN_wds W N bs h.2
    generalize (wd W B.length).length = u at hw
    generalize rvN (wds W bs) = r at ih
    generalize bs.length = nb at ih
    have s : 2 + 1 + 1 + 1 + ((4 * u + 2) + 1 + (2 + (4 * u + 1)) + 1 + 3) + 1 + r <=
        2 + 1 + 1 + 1 + ((4 * (W + N) + 2) + 1 + (2 + (4 * (W + N) + 1)) + 1 + 3) + 1 + (nb * (8 * (W + N) + 16) + 3) :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hw) 2) 1)
        (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hw) 1) 2)) 1) 3) _) 1) ih
    refine Nat.le_trans s (Nat.le_of_eq ?_)
    generalize W + N = q
    lib_nat

/-- **The conversion costs at most nb (bv W N + 8 (W + N) + 16) + 8 steps.** -/
theorem cvT_le (W N : Nat) (bs : List (List (List Bool))) (h : LeN N (lensB bs)) :
    cvT W bs <= bs.length * (bv W N + (8 * (W + N) + 16)) + 8 := by
  have e : rvN (revC W bs []) = rvN (wds W bs) := by
    rw [revC_wds]
    exact cancel3 _ _ (rvN_revB (wds W bs) [])
  show 1 + 1 + cvF W bs + 1 + 1 + rvN (revC W bs []) <= _
  rw [e]
  have s := Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (cvF_le W N bs h) (1 + 1)) 1) 1)
    (rvN_wds W N bs h)
  refine Nat.le_trans s (Nat.le_of_eq ?_)
  generalize bv W N = v
  generalize bs.length = nb
  generalize W + N = q
  lib_nat

end Found.Pnp2911

#print axioms Found.Pnp2911.len_rvB
#print axioms Found.Pnp2911.cnt_rvB
#print axioms Found.Pnp2911.splLT_le
#print axioms Found.Pnp2911.aK_le
#print axioms Found.Pnp2911.incB_le
#print axioms Found.Pnp2911.cntN_le
#print axioms Found.Pnp2911.incN_lenle
#print axioms Found.Pnp2911.cvBN_le
#print axioms Found.Pnp2911.bv_mono
#print axioms Found.Pnp2911.cvF_le
#print axioms Found.Pnp2911.rvN_revB
#print axioms Found.Pnp2911.cancel3
#print axioms Found.Pnp2911.rvN_wds
#print axioms Found.Pnp2911.cvT_le
