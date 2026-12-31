/-
  T330 generated piece Sn3447 (gen_seedless.py from found/Nc3447, seedless count of Pnp3613/Pnp3614). found/Sn3447 -- H67 route (i), near-linear decider, step (c4g-14c-8b): the context length of a
  round.
  The scan keeps the best point no longer than the current point (pt_inv), so the best point of a round has length at
  most k (bpt_len). The pair list grows by one pair per round (len_Pseq) and all its points have length at most k
  when those of P0 do (pts_Pseq). The code of a pair list with points of length at most q is at most |P| (4q + 8)
  long (pchain_le), and the context cSP n L l hh P has length cspL n L l hh |P| |pchain P| (len_cSP), monotone in the
  last two arguments (cspL_mono). So the context of round j is bounded by cspL with |P0| + j pairs (cSP_Pseq).
    * pt_inv, bpt_len, len_Pseq, pts_Pseq, pchain_le, cspL, len_cSP, cspL_mono, cSP_Pseq.
  CIC dependence: none.
-/
import found.Sn3442
import found.Pnp2684
import found.Pnp1897
import found.Owf440
import lib.Semi
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3447
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp8 (allBits)
open Found.Pnp3379 (cSP)
open Found.Pnp3368 (scanP pickA)
open Found.Pnp3384 (nxR)
open Found.Sl3386 (candN)
open Found.Sl3389 (len_nxR)
open Found.Sl3440 (len_zs)
open Found.Sn3442 (bpt Pseq)
open Found.Pnp2629 (pchain)
open Found.Pnp625 (zs)
open Found.Owf140 (enc_len)

/-- **the scan keeps the best point no longer than the current point.** -/
theorem pt_inv (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) :
    forall (bs : List Bool) (a : Prod Nat (List Bool)) (y : List Bool), a.2.length <= y.length ->
      (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR (a, y) bs).1.2.length <= y.length
  | [], _, _, h => h
  | b :: bs, a, y, h => by
    have hp : (pickA (fun p : Prod Nat (List Bool) => p.1) a (candN n L l M hh g P y b)).2.length <= (nxR y).length := by
      rw [len_nxR]
      show (cond (Nat.ble a.1 (candN n L l M hh g P y b).1) a (candN n L l M hh g P y b)).2.length <= y.length
      cases Nat.ble a.1 (candN n L l M hh g P y b).1 with
      | true => exact h
      | false => exact Nat.le_refl _
    have ih := pt_inv n L l M hh g P bs _ (nxR y) hp
    rw [len_nxR] at ih
    exact ih

/-- **the best point of a round has length at most k.** -/
theorem bpt_len (n L l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P : List (Prod (List Bool) Bool)) : (bpt n L l M hh g f k P).length <= k := by
  have h := pt_inv n L l M hh g P ((allBits k).map f) (M + 1, []) (zs k) (Nat.zero_le _)
  rw [len_zs] at h
  exact h

/-- **the pair list grows by one pair per round.** -/
theorem len_Pseq (n L l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P0 : List (Prod (List Bool) Bool)) : forall j : Nat, (Pseq n L l M hh g f k P0 j).length = P0.length + j
  | 0 => rfl
  | j + 1 => by
    show (Pseq n L l M hh g f k P0 j ++ _).length = P0.length + (j + 1)
    rw [Found.Pnp2467.len_app, len_Pseq n L l M hh g f k P0 j]
    rfl

/-- **all points of the pair list have length at most k.** -/
theorem pts_Pseq (n L l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P0 : List (Prod (List Bool) Bool)) (h0 : forall p, List.Mem p P0 -> p.1.length <= k) :
    forall j : Nat, forall p, List.Mem p (Pseq n L l M hh g f k P0 j) -> p.1.length <= k
  | 0 => h0
  | j + 1 => fun p hp => by
    cases Found.Pnp1897.mem_snoc p _ (Pseq n L l M hh g f k P0 j) hp with
    | inl hl => exact pts_Pseq n L l M hh g f k P0 h0 j p hl
    | inr he => rw [he]; exact bpt_len n L l M hh g f k _

theorem pc_step (a q r R : Nat) (ha : a <= q) (hr : r <= R) : a + a + 2 + 1 + (a + a + 2 + 1) + 2 + r <= 4 * q + 8 + R := by
  have e : a + a + 2 + 1 + (a + a + 2 + 1) + 2 + r = 4 * a + 8 + r := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 4 ha) 8) hr

/-- **the code length of a pair list.** -/
theorem pchain_le (q : Nat) : forall ps : List (Prod (List Bool) Bool), (forall p, List.Mem p ps -> p.1.length <= q) ->
    (pchain ps).length <= ps.length * (4 * q + 8)
  | [], _ => Nat.zero_le _
  | p :: ps, h => by
    show (enc (enc p.1 [p.2]) (pchain ps)).length <= (ps.length + 1) * (4 * q + 8)
    rw [enc_len, enc_len, Nat.succ_mul ps.length (4 * q + 8), Nat.add_comm (ps.length * (4 * q + 8)) (4 * q + 8)]
    exact pc_step _ q _ _ (h p (.head _)) (pchain_le q ps (fun p' h' => h p' (.tail _ h')))

/-- the length of the context, from the number of pairs and the code length of the pairs. -/
def cspL (n L l hh p c : Nat) : Nat :=
  hh + hh + 2 + (l * L + l * L + 2 + (l + l + 2 +
    (((n + 1) + (n + 1) + 2 + (L + L + 2 + (p + p + 2 + c))) + ((n + 1) + (n + 1) + 2 + (L + L + 2 + (p + p + 2 + c))) + 2 +
      ((l * L + 1) + (l * L + 1) + 2 + 0))))

/-- **the length of the context.** -/
theorem len_cSP (n L l hh : Nat) (P : List (Prod (List Bool) Bool)) :
    (cSP n L l hh P).length = cspL n L l hh P.length (pchain P).length := by
  show (enc (tr hh) (enc (tr (l * L)) (enc (tr l) (enc (enc (tr (n + 1)) (enc (tr L) (enc (tr P.length) (pchain P))))
    (enc (false :: Found.Pnp2654.zs (l * L)) []))))).length = _
  have hz : (false :: Found.Pnp2654.zs (l * L)).length = l * L + 1 := congrArg Nat.succ (Found.Pnp2654.zs_len _)
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, tr_len, tr_len, tr_len,
    tr_len, tr_len, hz]
  rfl

/-- **the context length is monotone.** -/
theorem cspL_mono (n L l hh p p' c c' : Nat) (hp : p <= p') (hc : c <= c') : cspL n L l hh p c <= cspL n L l hh p' c' := by
  have h3 : (n + 1) + (n + 1) + 2 + (L + L + 2 + (p + p + 2 + c)) <= (n + 1) + (n + 1) + 2 + (L + L + 2 + (p' + p' + 2 + c')) :=
    Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Found.Owf440.two p p' hp) hc) _) _
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_right (Found.Owf440.two _ _ h3) _) _) _) _

/-- **the context of round j.** -/
theorem cSP_Pseq (n L l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P0 : List (Prod (List Bool) Bool)) (h0 : forall p, List.Mem p P0 -> p.1.length <= k) (j N : Nat) (hj : j <= N) :
    (cSP n L l hh (Pseq n L l M hh g f k P0 j)).length <=
      cspL n L l hh (P0.length + N) ((P0.length + N) * (4 * k + 8)) := by
  rw [len_cSP]
  have hl : (Pseq n L l M hh g f k P0 j).length <= P0.length + N :=
    Nat.le_trans (Nat.le_of_eq (len_Pseq n L l M hh g f k P0 j)) (Nat.add_le_add_left hj _)
  exact cspL_mono n L l hh _ _ _ _ hl
    (Nat.le_trans (pchain_le k _ (pts_Pseq n L l M hh g f k P0 h0 j)) (Nat.mul_le_mul_right _ hl))

end Found.Sn3447

#print axioms Found.Sn3447.pt_inv
#print axioms Found.Sn3447.bpt_len
#print axioms Found.Sn3447.len_Pseq
#print axioms Found.Sn3447.pts_Pseq
#print axioms Found.Sn3447.pc_step
#print axioms Found.Sn3447.pchain_le
#print axioms Found.Sn3447.len_cSP
#print axioms Found.Sn3447.cspL_mono
#print axioms Found.Sn3447.cSP_Pseq
