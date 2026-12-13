/-
  T330 piece 1433. found/Pnp1433 -- soundness of the records of one block (route (a)-2, step (viii),
  PNP_MAP note 91 progress 89): natB n is the little-endian binary form of n (binV_natB). allA_at:
  when all records accept, each record does. blk_sound: when all T records of a block accept, with the
  slot bits of the tape table and the claim entries of every register meaning the last touchers
  (EntOk, Pnp1429), the decode of record r is register r of the window configuration, for every r < T
  (rec_sound at the position value P + 8 W r). cfgD is the decoded configuration (decode of record r
  below T, the window configuration elsewhere, the window pc); eqv_D: then it is equivalent to the
  window configuration, so the block simulation of Pnp1432 runs the true window (run_eqv, Pnp1262)).

  incL, natB, cfgD; binV_incL, binV_natB, allA_at, blk_sound, eqv_D.
    * natB, cfgD; blk_sound, eqv_D.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1431
import found.Pnp1429

namespace Found.Pnp1433

open Found.Pnp20 (Cfg Eqv)
open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp743 (Val)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1424 (fW)
open Found.Pnp1428 (wAcc)
open Found.Pnp1429 (EntOk rec_sound)
open Found.Pnp1430 (wAccN decN fN wAcc_N)
open Found.Pnp1431 (accR allA and_l and_r)

/-- Add one to a little-endian binary list. -/
def incL : List Bool -> List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: incL t

/-- The binary form of n. -/
def natB : Nat -> List Bool
  | 0 => []
  | n + 1 => incL (natB n)

theorem binV_incL : forall l : List Bool, binV (incL l) = binV l + 1
  | [] => rfl
  | false :: _ => rfl
  | true :: t => by
    show 2 * binV (incL t) = 2 * binV t + 1 + 1
    rw [binV_incL t, Nat.mul_succ]

theorem binV_natB : forall n, binV (natB n) = n
  | 0 => rfl
  | n + 1 => by show binV (incL (natB n)) = n + 1; rw [binV_incL, binV_natB n]

theorem allA_at (xs : List (List Bool)) (k s W : Nat) (jv : List Bool) (P : Nat) (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool) :
    forall n, allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n = true -> forall i, i < n ->
      accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh i = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h' : (allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n && accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n) = true := h
    cases Nat.lt_or_ge i n with
    | inl u => exact allA_at xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n (and_l _ _ h') i u
    | inr u =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) u
      rw [e]; exact and_r _ _ h'

/-- Soundness of the records of one block. -/
theorem blk_sound (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K T : Nat) (hTK : T <= K) (hW : 1 <= W)
    (P1 P2 C0 C1 Ps : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + W)
    (jv : List Bool) (P : Nat) (c : Found.Pnp20.Cfg) (vals : List Val) (hc : forall r, r < T -> c.regs r = []) (nk : Nat)
    (F0 F1 : Nat -> Bool) (L0 L1 : Nat -> List Bool) (U0 U1 : Nat -> Nat)
    (e0 : forall r, r < T -> EntOk xs k W s K psK vals nk (C0 r) (Ps r) jv r 0 (F0 r) (L0 r) (U0 r))
    (e1 : forall r, r < T -> EntOk xs k W s K psK vals nk (C1 r) (Ps r) jv r 1 (F1 r) (L1 r) (U1 r))
    (hacc : allA xs k s W jv P C0 C1 Ps psK P1 P2 P1 T = true) :
    forall r, r < T -> decN xs k (P + 8 * W * r) W (C0 r) (C1 r) (Ps r) jv =
      (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (binV jv)).regs r := by
  intro r hr
  have ha := allA_at xs k s W jv P C0 C1 Ps psK P1 P2 P1 T hacc r hr
  have hw : wAcc xs k s W jv (natB (P + 8 * W * r)) (psK r) (P1 r) (P2 r) (C0 r) (C1 r) (P1 r) = true := by
    rw [wAcc_N, binV_natB]; exact and_l _ _ ha
  have t := rec_sound xs k psK s W K r (Nat.lt_of_lt_of_le hr hTK) hW (P1 r) (P2 r) (hl1 r) (hl2 r) (hv1 r) (hv2 r) jv
    (natB (P + 8 * W * r)) (C0 r) (C1 r) (Ps r) c vals (hc r hr) nk (F0 r) (F1 r) (L0 r) (L1 r) (U0 r) (U1 r)
    (e0 r hr) (e1 r hr) hw
  unfold fW at t
  rw [binV_natB] at t
  exact t

/-- The decoded configuration of a block. -/
def cfgD (wc : Cfg) (xs : List (List Bool)) (k P W T : Nat) (C0 C1 Ps : Nat -> List Bool) (jv : List Bool) : Cfg :=
  Cfg.mk wc.pc (fun r => bif Nat.blt r T then decN xs k (P + 8 * W * r) W (C0 r) (C1 r) (Ps r) jv else wc.regs r)

theorem eqv_D (wc : Cfg) (xs : List (List Bool)) (k P W T : Nat) (C0 C1 Ps : Nat -> List Bool) (jv : List Bool)
    (h : forall r, r < T -> decN xs k (P + 8 * W * r) W (C0 r) (C1 r) (Ps r) jv = wc.regs r) :
    Eqv (cfgD wc xs k P W T C0 C1 Ps jv) wc := by
  refine ⟨rfl, fun r => ?_⟩
  show (bif Nat.blt r T then decN xs k (P + 8 * W * r) W (C0 r) (C1 r) (Ps r) jv else wc.regs r) = wc.regs r
  cases hb : Nat.blt r T with
  | true => exact h r (Nat.le_of_ble_eq_true hb)
  | false => rfl

end Found.Pnp1433

#print axioms Found.Pnp1433.binV_incL
#print axioms Found.Pnp1433.binV_natB
#print axioms Found.Pnp1433.allA_at
#print axioms Found.Pnp1433.blk_sound
#print axioms Found.Pnp1433.eqv_D
