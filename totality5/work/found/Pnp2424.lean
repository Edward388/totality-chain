/-
  T330 piece 2424. found/Pnp2424 -- the run of the diagonal decider (cell 3, step (S0')).

  g_closed: every jump of gP k lands inside it (the concrete head gH k, the end test, the scan and the universal
  verifier shifted to their places, Pnp2418.reloc_closed with Pnp2421.e_closed, Pnp2418.sc_closed and
  Pnp2404.u_closed). vG k z w is the answer of the decider: on the end case (endB k z, takeR z = some c) it is the
  negation of the scan bit scanB k (Z0 c) 0 (Ef B), and otherwise it is uR k z w. g_run: started on the input
  register file of enc z w, gP k runs to its end within gB k z w steps, the run stays inside the program, and
  outBit of 16 is vG k z w.
    * g_closed, vG, gB, g_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2423
import lib.Semi

namespace Found.Pnp2424

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg)
open Found.Pnp21 (shift Runs)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR)
open Found.Pnp67 (relocP)
open Found.Pnp68 (Inside)
open Found.Pnp2360 (dupP)
open Found.Pnp2367 (closedB)
open Found.Pnp2400 (uP uR)
open Found.Pnp2404 (closed_app closed_mono closed_shift u_closed)
open Found.Pnp2409 (eP eB endB)
open Found.Pnp2412 (Z0)
open Found.Pnp2413 (uBd)
open Found.Pnp2414 (scP)
open Found.Pnp2416 (scanB)
open Found.Pnp2417 (Ef Bv)
open Found.Pnp2418 (cl_jmp cl_push reloc_closed sc_closed)
open Found.Pnp2420 (gpre gpB)
open Found.Pnp2421 (gH gP S0 U0 ENDG g_len e_closed)
open Found.Pnp2422 (g_front)
open Found.Pnp2423 (gEnd g_end g_non)

set_option maxRecDepth 20000 in
theorem g_closed (k : Nat) : closedB (gP k).length (gP k) = true := by
  rw [g_len]
  have hS : S0 k + (scP k).length <= U0 k := Nat.le_succ _
  have hU : U0 k <= ENDG k := Nat.le_add_right _ _
  have hS0 : S0 k <= ENDG k := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hS) hU
  have hE : 95 + (eP k).length <= ENDG k := Nat.le_trans (Nat.add_le_add_right (Found.Pnp2367.ble_le 95 96 rfl) _) hS0
  have h95 : 95 <= ENDG k := Nat.le_trans (Nat.le_add_right 95 _) hE
  have hEnd : ENDG k <= ENDG k := Nat.le_refl _
  have u1 : closedB (ENDG k) ((uP k).map (shift (U0 k)) ++ []) = true :=
    closed_app _ [] rfl _ (closed_shift _ (U0 k) _ (u_closed k))
  have u2 := closed_app (ENDG k) _ u1 [Ins.jmp 90] (closed_mono 95 _ h95 _ rfl)
  have u3 := closed_app (ENDG k) _ u2 ((relocP 300 (scP k)).map (shift (S0 k)))
    (closed_mono _ _ (Nat.le_trans hS hU) _ (closed_shift _ (S0 k) _ (reloc_closed _ 300 (scP k) (sc_closed k))))
  have u4 := closed_app (ENDG k) _ u3 [Ins.jmp 70] (closed_mono 95 _ h95 _ rfl)
  have u5 := closed_app (ENDG k) _ u4 ((relocP 200 (eP k)).map (shift 95))
    (closed_mono _ _ hE _ (closed_shift _ 95 _ (reloc_closed _ 200 (eP k) (e_closed k))))
  have h6 : closedB (ENDG k) [Ins.jmp (S0 k), Ins.pop 316 93 93 91, Ins.push 16 false, Ins.jmp (ENDG k),
      Ins.push 16 true, Ins.jmp (ENDG k)] = true :=
    cl_jmp _ _ hS0 _ (closed_app _ _ (cl_push _ _ _ _ (cl_jmp _ _ hEnd _ (cl_push _ _ _ _ (cl_jmp _ _ hEnd _ rfl))))
      [Ins.pop 316 93 93 91] (closed_mono 95 _ h95 _ rfl))
  have h5 := closed_app (ENDG k) _ h6 ((dupP 193 313 94 95).map (shift 72)) (closed_mono 95 _ h95 _ rfl)
  have h3 : closedB (ENDG k) [Ins.jmp 95, Ins.pop 216 71 71 72, Ins.jmp (U0 k)] = true :=
    cl_jmp _ _ h95 _ (closed_app _ _ (cl_jmp _ _ hU _ rfl) [Ins.pop 216 71 71 72] (closed_mono 95 _ h95 _ rfl))
  have h4 := closed_app (ENDG k) _ h5 _ h3
  have hH := closed_app (ENDG k) _ h4 gpre (closed_mono 95 _ h95 _ rfl)
  exact closed_app (ENDG k) _ u5 (gH k) hH

def vG (k : Nat) (z w : List Bool) : Bool :=
  match endB k z with
  | true => (match Found.Pnp2394.takeR z with
    | some c => !scanB k (Z0 c) 0 (Ef (Bv k (Z0 c)))
    | none => false)
  | false => uR k z w

def gB (k : Nat) (z w : List Bool) : Nat :=
  gpB z + 1 + eB k z [] + 1 + (match endB k z with
    | true => (match Found.Pnp2394.takeR z with
      | some c => gEnd k z c
      | none => 0)
    | false => 1 + 1 + uBd k z w)

theorem g_run (k : Nat) (z w : List Bool) :
    Exists fun M => Exists fun q => M <= gB k z w /\ Runs (gP k) M 0 (inpR (enc z w)) (gP k).length q /\
      Inside (gP k) M (Cfg.mk 0 (inpR (enc z w))) /\ Found.Owf4.outBit (q 16) = vG k z w := by
  obtain ⟨M, q, bM, rq, o216, q13, q193, hlo, hhi⟩ := g_front k z w
  have fin : forall (M' : Nat) (q' : Nat -> List Bool), M' <= gB k z w ->
      Runs (gP k) M' 0 (inpR (enc z w)) (ENDG k) q' -> Found.Owf4.outBit (q' 16) = vG k z w ->
      Exists fun M => Exists fun q => M <= gB k z w /\ Runs (gP k) M 0 (inpR (enc z w)) (gP k).length q /\
        Inside (gP k) M (Cfg.mk 0 (inpR (enc z w))) /\ Found.Owf4.outBit (q 16) = vG k z w := by
    intro M' q' b r o
    rw [← g_len] at r
    obtain ⟨N', hN', r', hin⟩ := Found.Pnp2367.runs_inside (gP k) (g_closed k) M' _ q' r
    exact ⟨N', q', Nat.le_trans hN' b, r', hin, o⟩
  cases he : endB k z with
  | true =>
    cases ht : Found.Pnp2394.takeR z with
    | none =>
      have h : endB k z = false := by
        show (match Found.Pnp2394.takeR z with
          | none => false
          | some c => Nat.ble 1 (Found.Pnp2408.halfIt (Found.Pnp2409.Rof k c) z.length)) = false
        rw [ht]
      rw [he] at h
      cases h
    | some c =>
      rw [he] at o216
      obtain ⟨M', q', b', r', o'⟩ := g_end k z w c ht M q rq o216 q193 hlo hhi
      refine fin M' q' ?_ r' ?_
      · show M' <= gpB z + 1 + eB k z [] + 1 + (match endB k z with
          | true => (match Found.Pnp2394.takeR z with
            | some c => gEnd k z c
            | none => 0)
          | false => 1 + 1 + uBd k z w)
        rw [he, ht]
        exact Nat.le_trans b' (Nat.add_le_add_right bM _)
      · show Found.Owf4.outBit (q' 16) = (match endB k z with
          | true => (match Found.Pnp2394.takeR z with
            | some c => !scanB k (Z0 c) 0 (Ef (Bv k (Z0 c)))
            | none => false)
          | false => uR k z w)
        rw [he, ht, o']
        rfl
  | false =>
    rw [he] at o216
    obtain ⟨M', q', b', r', o'⟩ := g_non k z w M q rq o216 q13 hlo
    refine fin M' q' ?_ r' ?_
    · show M' <= gpB z + 1 + eB k z [] + 1 + (match endB k z with
        | true => (match Found.Pnp2394.takeR z with
          | some c => gEnd k z c
          | none => 0)
        | false => 1 + 1 + uBd k z w)
      rw [he]
      exact Nat.le_trans b' (Nat.add_le_add_right bM _)
    · show Found.Owf4.outBit (q' 16) = (match endB k z with
        | true => (match Found.Pnp2394.takeR z with
          | some c => !scanB k (Z0 c) 0 (Ef (Bv k (Z0 c)))
          | none => false)
        | false => uR k z w)
      rw [he]
      exact o'

end Found.Pnp2424

#print axioms Found.Pnp2424.g_closed
#print axioms Found.Pnp2424.g_run
