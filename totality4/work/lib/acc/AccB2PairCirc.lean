/-
  lib/acc/AccB2PairCirc.lean — T46 shared library, P vs NP cell 5' (round 1516). The pair circuit of AccB2PairUp as a
  circuit object in the weight-list model of AccB2Six11 (a gate is a weight list and a constant, on when the
  weighted sum plus the constant is nonzero mod 6; wires are the nonzero weights). pc n has one gate per pair of
  inputs i < j with weights 1 at i and j and constant 4. pc_on: the number of gates on equals onAll. pc_circ:
  psiP (npairs x) (onCount (inp x) (pc x.length)) = hi x, bit 1 of the count of ones, for every input list x.
  pc_wires: wires (pc n) + n = n * n, that is, n (n - 1) wires.
    zeros, units, hd, sh, pc, inp, nz, dot_zeros, hd_sh, headCount, sh_count, onCount_app, pc_on, pc_circ, nz_zeros,
    w_hd_sh, w_units, w_sh, w_app, pc_wires
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Six11
import lib.acc.AccB2PairUp
namespace LibAccB2PairCirc
set_option autoImplicit false
open LibAccB2Six11 (dot gateOn onCount wires)
open LibAccB2PairUp (B gate pairOn onAll npairs hi psiP)

def zeros : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: zeros n

/-- the unit weight lists of length n -/
def units : Nat → List (List Nat)
  | 0 => []
  | n + 1 => (1 :: zeros n) :: (units n).map (fun e => 0 :: e)

/-- gates pairing a new first input with each later input -/
def hd (es : List (List Nat)) : List (List Nat × Nat) := es.map (fun e => (1 :: e, 4))

/-- gates that do not read the new first input -/
def sh (gs : List (List Nat × Nat)) : List (List Nat × Nat) := gs.map (fun g => (0 :: g.1, g.2))

/-- the pair circuit on n inputs -/
def pc : Nat → List (List Nat × Nat)
  | 0 => []
  | n + 1 => hd (units n) ++ sh (pc n)

def inp : List Bool → List Nat
  | [] => []
  | b :: w => B b :: inp w

/-- number of nonzero weights mod 6 -/
def nz (l : List Nat) : Nat := (l.filter (fun a => !(Nat.beq (a % 6) 0))).length

theorem dot_zeros : ∀ (n : Nat) (xs : List Nat), dot (zeros n) xs = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => by
    show 0 * x + dot (zeros n) xs = 0
    rw [dot_zeros n xs, Nat.zero_mul]

theorem hd_sh (a c : Nat) (xs : List Nat) : ∀ es : List (List Nat),
    onCount (a :: c :: xs) (hd (es.map (fun e => 0 :: e))) = onCount (a :: xs) (hd es)
  | [] => rfl
  | e :: es => by
    show cond (gateOn (a :: c :: xs) (1 :: 0 :: e, 4)) 1 0 + onCount (a :: c :: xs) (hd (es.map (fun e => 0 :: e)))
      = cond (gateOn (a :: xs) (1 :: e, 4)) 1 0 + onCount (a :: xs) (hd es)
    have e1 : gateOn (a :: c :: xs) (1 :: 0 :: e, 4) = gateOn (a :: xs) (1 :: e, 4) := by
      show (!(Nat.beq ((1 * a + (0 * c + dot e xs) + 4) % 6) 0)) = (!(Nat.beq ((1 * a + dot e xs + 4) % 6) 0))
      rw [Nat.zero_mul, Nat.zero_add]
    rw [e1, hd_sh a c xs es]

theorem headCount (b : Bool) : ∀ w : List Bool, onCount (B b :: inp w) (hd (units w.length)) = pairOn b w
  | [] => rfl
  | c :: w => by
    show cond (gateOn (B b :: B c :: inp w) (1 :: 1 :: zeros w.length, 4)) 1 0
        + onCount (B b :: B c :: inp w) (hd ((units w.length).map (fun e => 0 :: e)))
      = B (gate b c) + pairOn b w
    have e1 : gateOn (B b :: B c :: inp w) (1 :: 1 :: zeros w.length, 4) = gate b c := by
      show (!(Nat.beq ((1 * B b + (1 * B c + dot (zeros w.length) (inp w)) + 4) % 6) 0)) = gate b c
      rw [dot_zeros]; cases b <;> cases c <;> rfl
    rw [hd_sh, headCount b w, e1]; rfl

theorem sh_count (a : Nat) (xs : List Nat) : ∀ gs : List (List Nat × Nat),
    onCount (a :: xs) (sh gs) = onCount xs gs
  | [] => rfl
  | (v, k) :: gs => by
    show cond (gateOn (a :: xs) (0 :: v, k)) 1 0 + onCount (a :: xs) (sh gs)
      = cond (gateOn xs (v, k)) 1 0 + onCount xs gs
    have e1 : gateOn (a :: xs) (0 :: v, k) = gateOn xs (v, k) := by
      show (!(Nat.beq ((0 * a + dot v xs + k) % 6) 0)) = (!(Nat.beq ((dot v xs + k) % 6) 0))
      rw [Nat.zero_mul, Nat.zero_add]
    rw [e1, sh_count a xs gs]

theorem onCount_app (x : List Nat) (g2 : List (List Nat × Nat)) : ∀ g1 : List (List Nat × Nat),
    onCount x (g1 ++ g2) = onCount x g1 + onCount x g2
  | [] => (Nat.zero_add _).symm
  | g :: gs => by
    show cond (gateOn x g) 1 0 + onCount x (gs ++ g2) = cond (gateOn x g) 1 0 + onCount x gs + onCount x g2
    rw [onCount_app x g2 gs, Nat.add_assoc]

/-- the gates on in the circuit object are the gates on of AccB2PairUp -/
theorem pc_on : ∀ x : List Bool, onCount (inp x) (pc x.length) = onAll x
  | [] => rfl
  | b :: w => by
    show onCount (B b :: inp w) (hd (units w.length) ++ sh (pc w.length)) = pairOn b w + onAll w
    rw [onCount_app, headCount, sh_count, pc_on w]

/-- the pair circuit object computes bit 1 of the count of ones -/
theorem pc_circ (x : List Bool) : psiP (npairs x) (onCount (inp x) (pc x.length)) = hi x := by
  rw [pc_on]; exact LibAccB2PairUp.pair_circ x

theorem nz_zeros : ∀ n : Nat, nz (zeros n) = 0
  | 0 => rfl
  | n + 1 => by show nz (zeros n) = 0; exact nz_zeros n

theorem w_hd_sh : ∀ es : List (List Nat), wires (hd (es.map (fun e => 0 :: e))) = wires (hd es)
  | [] => rfl
  | e :: es => by
    show nz (1 :: 0 :: e) + wires (hd (es.map (fun e => 0 :: e))) = nz (1 :: e) + wires (hd es)
    rw [w_hd_sh es]; rfl

theorem w_units : ∀ n : Nat, wires (hd (units n)) = n + n
  | 0 => rfl
  | n + 1 => by
    show nz (1 :: 1 :: zeros n) + wires (hd ((units n).map (fun e => 0 :: e))) = n + 1 + (n + 1)
    have e1 : nz (1 :: 1 :: zeros n) = 2 := by
      show nz (zeros n) + 1 + 1 = 2
      rw [nz_zeros]
    rw [w_hd_sh, w_units n, e1, Nat.add_comm 2 (n + n)]
    show n + n + 1 + 1 = n + 1 + n + 1
    rw [Nat.add_right_comm n 1 n]

theorem w_sh : ∀ gs : List (List Nat × Nat), wires (sh gs) = wires gs
  | [] => rfl
  | (v, k) :: gs => by
    show nz (0 :: v) + wires (sh gs) = nz v + wires gs
    rw [w_sh gs]; rfl

theorem w_app (g2 : List (List Nat × Nat)) : ∀ g1 : List (List Nat × Nat),
    wires (g1 ++ g2) = wires g1 + wires g2
  | [] => (Nat.zero_add _).symm
  | g :: gs => by
    show nz g.1 + wires (gs ++ g2) = nz g.1 + wires gs + wires g2
    rw [w_app g2 gs, Nat.add_assoc]

/-- the pair circuit has n (n - 1) wires -/
theorem pc_wires : ∀ n : Nat, wires (pc n) + n = n * n
  | 0 => rfl
  | n + 1 => by
    show wires (hd (units n) ++ sh (pc n)) + (n + 1) = (n + 1) * (n + 1)
    have e : (n + 1) * (n + 1) = n * n + n + (n + 1) := by rw [Nat.mul_succ, Nat.succ_mul]
    rw [w_app, w_units, w_sh, e, ← pc_wires n]
    generalize wires (pc n) = W
    rw [Nat.add_comm (n + n) W, Nat.add_assoc W n n]

end LibAccB2PairCirc
#print axioms LibAccB2PairCirc.dot_zeros
#print axioms LibAccB2PairCirc.hd_sh
#print axioms LibAccB2PairCirc.headCount
#print axioms LibAccB2PairCirc.sh_count
#print axioms LibAccB2PairCirc.onCount_app
#print axioms LibAccB2PairCirc.pc_on
#print axioms LibAccB2PairCirc.pc_circ
#print axioms LibAccB2PairCirc.nz_zeros
#print axioms LibAccB2PairCirc.w_hd_sh
#print axioms LibAccB2PairCirc.w_units
#print axioms LibAccB2PairCirc.w_sh
#print axioms LibAccB2PairCirc.w_app
#print axioms LibAccB2PairCirc.pc_wires
