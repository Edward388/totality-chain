/-
  T330 generated piece Sl3564 (gen_seedless.py from found/Pnp3564, seedless count of Pnp3613/Pnp3614). found/Sl3564 -- H67 route (i), step 8f-5c-1: the scan of the final phase meets the step conditions.
  Along the string scan hFs of Pnp3557 every state is encSt u Q t with a current point of length k and a found point
  of length at most k (scS_p, len_nxR), so every state has at most bS u Q k bits (lenE). Hence with the step bound
  LF >= bS u Q k and the call budget mF >= pe e (bS u Q k + 1) the scan from such a state satisfies GoodF of Pnp3366,
  the condition the decider program needs for its final phase (scan_good).
    * lenE_eq, bS, lenE, scS_p, scan_good.
  CIC dependence: none.
-/
import found.Sl3563
import found.Sl3389
import found.Pnp3614
namespace Found.Sl3564
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Owf140 (enc_len)
open Found.Owf305 (bitv)
open Found.Pnp3555 (scS)
open Found.Sl3556 (scY)
open Found.Sl3557 (stF hFs hFs_val)
open Found.Sl3558 (encSt)
open Found.Pnp3366 (GoodF)

theorem lenE_eq (u Q : List Bool) (t : Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool)) :
    (encSt u Q t).length = (u.length + u.length) + (Q.length + Q.length) + (t.2.length + t.2.length) +
      (t.1.2.1.length + t.1.2.1.length) + (bitv t.1.1 + bitv t.1.1) + 18 := by
  unfold encSt stF
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, tr_len]
  show u.length + u.length + 2 + (t.2.length + t.2.length + 2 + (bitv t.1.1 + bitv t.1.1 + 2 +
    (t.1.2.1.length + t.1.2.1.length + 2 + (1 + 1 + 2 + (1 + 1 + 2 + (Q.length + Q.length + 2 + 0)))))) = _
  lib_nat

/-- the state bound. -/
def bS (u Q : List Bool) (k : Nat) : Nat := (u.length + u.length) + (Q.length + Q.length) + (k + k) + (k + k) + 20

theorem bitv_le : forall b : Bool, bitv b <= 1
  | false => Nat.zero_le 1
  | true => Nat.le_refl 1

theorem lenE (u Q : List Bool) (k : Nat) (t : Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool))
    (hy : t.2.length = k) (hp : t.1.2.1.length <= k) : (encSt u Q t).length <= bS u Q k := by
  rw [lenE_eq, hy]
  have h1 : t.1.2.1.length + t.1.2.1.length <= k + k := Nat.add_le_add hp hp
  have h2 : bitv t.1.1 + bitv t.1.1 <= 1 + 1 := Nat.add_le_add (bitv_le _) (bitv_le _)
  have e : (u.length + u.length) + (Q.length + Q.length) + (k + k) + (k + k) + (1 + 1) + 18 = bS u Q k := by
    unfold bS; lib_nat
  rw [<- e]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h1 _) h2) 18

/-- the found point keeps length at most k. -/
theorem scS_p (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) (k : Nat) (s : Prod Bool (Prod (List Bool) (Prod Bool Bool)))
    (y : List Bool) (b : Bool) (hs : s.2.1.length <= k) (hy : y.length = k) : (scS V d s (y, b)).2.1.length <= k := by
  obtain ⟨fnd, p, b1, b2⟩ := s
  cases fnd with
  | true => exact hs
  | false =>
    show (cond (Nat.beq (cond (Found.Pnp2600.votes y V) 1 0) (cond b 1 0)) (false, p, b1, cond (Found.Pnp1293.beqL y d) b b2)
      (true, y, b, cond (Found.Pnp1293.beqL y d) b b2)).2.1.length <= k
    cases Nat.beq (cond (Found.Pnp2600.votes y V) 1 0) (cond b 1 0) with
    | true => exact hs
    | false => exact Nat.le_of_eq hy

/-- **the scan meets the step conditions of the final phase.** -/
theorem scan_good (dd u Q : List Bool) (L k : Nat) (e : Found.Pnp3.PE) (mF LF : Nat) (hu : u.length = L)
    (hL : bS u Q k <= LF) (hm : Found.Pnp3.pe e (bS u Q k + 1) <= mF) :
    forall (bs : List Bool) (t : Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool)),
      t.2.length = k -> t.1.2.1.length <= k -> GoodF (fun _ => True) e (hFs dd) mF LF (encSt u Q t) bs
  | [], _, _, _ => True.intro
  | b :: bs, t, hy, hp => by
    have eq : hFs dd (b :: encSt u Q t) = encSt u Q (scY (Found.Pnp2665.toV L u) dd Found.Pnp3384.nxR t b) :=
      hFs_val dd L b u t.2 t.1.2.1 t.1.1 t.1.2.2.1 t.1.2.2.2 Q hu
    have hy' : (scY (Found.Pnp2665.toV L u) dd Found.Pnp3384.nxR t b).2.length = k := by
      show (Found.Pnp3384.nxR t.2).length = k
      rw [Found.Sl3389.len_nxR]; exact hy
    have hp' : (scY (Found.Pnp2665.toV L u) dd Found.Pnp3384.nxR t b).1.2.1.length <= k :=
      scS_p (Found.Pnp2665.toV L u) dd k t.1 t.2 b hp hy
    have hv := lenE u Q k t hy hp
    refine ⟨True.intro, Nat.le_trans (Found.Pnp3.pe_mono _ _ (Nat.succ_le_succ hv) e) hm, Nat.le_trans hv hL, ?_, ?_⟩
    · rw [eq]; exact Nat.le_trans (lenE u Q k _ hy' hp') hL
    · rw [eq]; exact scan_good dd u Q L k e mF LF hu hL hm bs _ hy' hp'

end Found.Sl3564

#print axioms Found.Sl3564.lenE_eq
#print axioms Found.Sl3564.bitv_le
#print axioms Found.Sl3564.lenE
#print axioms Found.Sl3564.scS_p
#print axioms Found.Sl3564.scan_good
