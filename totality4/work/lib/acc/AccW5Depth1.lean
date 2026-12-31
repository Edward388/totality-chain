/-
  lib/acc/AccW5Depth1.lean — T46 shared library (P vs NP cell 5' round 1720, depth-1 case of accg_gates). The AND of
  n inputs is a projection of width-5 reachability: keep only the edge 0 -> 0 of each layer (w5_and). With
  LibAccW5Sub.sub_compAcc and LibAccOneGateAnd.one_gate_and, no circuit of one layer of ACC gates of modulus M computes
  width-5 reachability on n + 2 > M layers, with any number of wires (w5_depth1).
    cstA, ixA, ed_and, beq5, w5_and, sum_ext, w5_depth1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOneGateAnd
import lib.acc.AccW5Sub
import lib.acc.AccW5Mod5

namespace LibAccW5Depth1
set_option autoImplicit false
open LibMod (md dv md_unique)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDepGen (Lay)
open LibAccW5Par (okC lastK strip)
open LibAccW5Split (len wC bI)
open LibAccW5SplitG (layG upG gok CompG AccG)
open LibAccW5Reach (orN ed rch orN_congr lt25)
open LibAccWin5 (allB)
open LibAccW5Sub (xP sub_compAcc)

/-- constant edges: every edge except 0 -> 0 of each layer. -/
def cstA (t : Nat) : Bool := !Nat.beq (md 25 t) 0

/-- the edge 0 -> 0 of layer l reads input l. -/
def ixA (t : Nat) : Nat := dv 25 t

theorem ed_and (z : Nat → Bool) (l c b : Nat) (hc : c < 5) (hb : b < 5) :
    ed (xP cstA (fun _ => false) ixA z) l c b = cond (!Nat.beq (5 * c + b) 0) false (z l) := by
  have u1 := md_unique (lt25 c b hc hb) (show 25 * l + 5 * c + b = 25 * l + (5 * c + b) by lib_nat)
  show cond (!Nat.beq (md 25 (25 * l + 5 * c + b)) 0) false (z (dv 25 (25 * l + 5 * c + b))) = _
  rw [u1.1, u1.2]

theorem beq5 : ∀ c, Nat.beq (5 * c + 0) 0 = Nat.beq c 0
  | 0 => rfl
  | _ + 1 => rfl

/-- **AND is a projection of width-5 reachability.** -/
theorem w5_and (z : Nat → Bool) : ∀ n, rch (xP cstA (fun _ => false) ixA z) n 0 0 = allB z n
  | 0 => rfl
  | n + 1 => by
    show orN (fun c => rch (xP cstA (fun _ => false) ixA z) n 0 c && ed (xP cstA (fun _ => false) ixA z) n c 0) 5 =
      (allB z n && z n)
    rw [orN_congr _ (fun c => (rch (xP cstA (fun _ => false) ixA z) n 0 c && z n) && Nat.beq c 0) 5 (fun c hc => by
      rw [ed_and z n c 0 hc (Nat.succ_pos 4), beq5]
      cases Nat.beq c 0 <;> cases rch (xP cstA (fun _ => false) ixA z) n 0 c <;> cases z n <;> rfl),
      LibAccW5Mask.orN_pick _ 0 5 (Nat.succ_pos 4), w5_and z n]

theorem sum_ext (w : Nat → Nat) (z : Nat → Bool) (R N : Nat) (hR : R ≤ N) :
    gsum (fun t => cond (Nat.blt t R) (w t) 0 * bI (z t)) N = gsum (fun t => w t * bI (z t)) R := by
  rw [← LibAccLayNorm.ext_sum (fun t => w t * bI (z t)) R N hR]
  exact gsum_congr _ _ N (fun t _ => by cases Nat.blt t R <;> first | exact Nat.zero_mul _ | rfl)

/-- **depth 1**: one layer of ACC gates does not compute width-5 reachability on n + 2 > M layers. -/
theorem w5_depth1 (M : Nat) (hM : 0 < M) (n W : Nat) (hn : M < n + 2) : ¬ CompG (AccG M) (n + 2) 1 W := fun hC =>
  match sub_compAcc M hM n 1 W (n + 2) (Nat.succ_pos _) hC cstA (fun _ => false) ixA (fun t ht _ =>
      LibAccW5Split.lt_of_mul 25 (dv 25 t) t (md 25 t) (n + 2) (LibMod.spec 25 t) ht) with
  | ⟨[], _, _, _, _, _, hv⟩ => by
    have e := hv (fun t => Nat.beq t 0) 0 0 (Nat.succ_pos 4) (Nat.succ_pos 4)
    rw [w5_and] at e
    have e2 : allB (fun t => Nat.beq t 0) (n + 2) = false :=
      LibAccOneGateAnd.allB_false _ (n + 2) 1 (Nat.succ_lt_succ (Nat.succ_pos n)) rfl
    rw [e2] at e
    exact Nat.noConfusion e
  | ⟨[((R, w, h), K)], hok, _, _, _, hg, hv⟩ =>
    LibAccOneGateAnd.one_gate_and M (n + 2) hM hn (fun t => cond (Nat.blt t R) (w 0 t) 0) (h 0)
      (hg.1 0 hok.2.2)
      (fun z => by
        have e := hv z 0 0 (Nat.succ_pos 4) (Nat.succ_pos 4)
        rw [w5_and] at e
        rw [sum_ext (w 0) z R (n + 2) hok.2.1]
        exact e)
  | ⟨_ :: _ :: _, _, _, hl, _, _, _⟩ =>
    absurd hl (fun h2 => Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h2))

end LibAccW5Depth1

#print axioms LibAccW5Depth1.ed_and
#print axioms LibAccW5Depth1.beq5
#print axioms LibAccW5Depth1.w5_and
#print axioms LibAccW5Depth1.sum_ext
#print axioms LibAccW5Depth1.w5_depth1
