/-
  lib/acc/AccEncGBit.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: single bits of the field code.
  Position j·2^t + r of encG F t p (j < |F|, r < 2^t) is dotB of the r-th mask of cube t with the t-bit code of
  p(dec F j) (bit_encG); the masks of cube (t+1) are false/true followed by the masks of cube t (getW_cube_lo,
  getW_cube_hi). Additive index forms only (no subtraction).
    bitAt_app_l, bitAt_app_r, getW, getW_app_l, getW_app_r, getW_consL, len_consL, bitAt_mpN, bitAt_bindR, getW_cube_lo,
    getW_cube_hi, bit_encG
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAmpGFP2

namespace LibAccEncGBit
open DetChain LibRing LibPoly LibAccEwSplit LibAccEwParity LibAccHadAgree LibAccNWGen LibAccAdvice LibAccEncW
open LibAccFieldTable LibKumTower LibAccEncG

theorem bitAt_app_l : ∀ (u v : List Bool) (i : Nat), i < u.length → bitAt (u ++ v) i = bitAt u i
  | [], _, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: u, v, i + 1, h => bitAt_app_l u v i (Nat.le_of_succ_le_succ h)

theorem bitAt_app_r : ∀ (u v : List Bool) (i : Nat), bitAt (u ++ v) (u.length + i) = bitAt v i
  | [], v, i => by show bitAt v (0 + i) = bitAt v i; rw [Nat.zero_add]
  | _ :: u, v, i => by
    have e : (u.length + 1) + i = (u.length + i) + 1 := by generalize u.length = l; lib_nat
    show bitAt (_ :: (u ++ v)) ((u.length + 1) + i) = bitAt v i
    rw [e]
    exact bitAt_app_r u v i

def getW : List (List Bool) → Nat → List Bool
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, i + 1 => getW l i

theorem getW_app_l : ∀ (u v : List (List Bool)) (i : Nat), i < u.length → getW (u ++ v) i = getW u i
  | [], _, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: u, v, i + 1, h => getW_app_l u v i (Nat.le_of_succ_le_succ h)

theorem getW_app_r : ∀ (u v : List (List Bool)) (i : Nat), getW (u ++ v) (u.length + i) = getW v i
  | [], v, i => by show getW v (0 + i) = getW v i; rw [Nat.zero_add]
  | _ :: u, v, i => by
    have e : (u.length + 1) + i = (u.length + i) + 1 := by generalize u.length = l; lib_nat
    show getW (_ :: (u ++ v)) ((u.length + 1) + i) = getW v i
    rw [e]
    exact getW_app_r u v i

theorem getW_consL (b : Bool) : ∀ (L : List (List Bool)) (i : Nat), i < L.length → getW (consL b L) i = b :: getW L i
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: L, i + 1, h => getW_consL b L i (Nat.le_of_succ_le_succ h)

theorem len_consL (b : Bool) : ∀ L : List (List Bool), (consL b L).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_consL b L)

theorem bitAt_mpN (g : List Bool → Bool) : ∀ (ws : List (List Bool)) (r : Nat), r < ws.length → bitAt (mpN g ws) r = g (getW ws r)
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: ws, r + 1, h => bitAt_mpN g ws r (Nat.le_of_succ_le_succ h)

theorem bitAt_bindR {R : Type} (z : R) (f : R → List Bool) (B : Nat) (hf : ∀ x, (f x).length = B) :
    ∀ (xs : List R) (j r : Nat), j < xs.length → r < B → bitAt (bindR f xs) (j * B + r) = bitAt (f (getL z xs j)) r
  | [], _, _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | x :: xs, 0, r, _, hr => by
    show bitAt (f x ++ bindR f xs) (0 * B + r) = bitAt (f x) r
    rw [Nat.zero_mul, Nat.zero_add]
    exact bitAt_app_l _ _ r ((hf x).symm ▸ hr)
  | x :: xs, j + 1, r, hj, hr => by
    show bitAt (f x ++ bindR f xs) ((j + 1) * B + r) = bitAt (f (getL z xs j)) r
    have e : (j + 1) * B + r = (f x).length + (j * B + r) := by rw [hf x]; lib_nat
    rw [e, bitAt_app_r]
    exact bitAt_bindR z f B hf xs j r (Nat.le_of_succ_le_succ hj) hr

theorem getW_cube_lo (t r : Nat) (hr : r < 2 ^ t) : getW (cube (t + 1)) r = false :: getW (cube t) r := by
  show getW (consL false (cube t) ++ consL true (cube t)) r = _
  have hl : r < (consL false (cube t)).length := by rw [len_consL, LibAccEwAvg.len_cube]; exact hr
  rw [getW_app_l _ _ r hl, getW_consL false (cube t) r (by rw [LibAccEwAvg.len_cube]; exact hr)]

theorem getW_cube_hi (t r : Nat) (hr : r < 2 ^ t) : getW (cube (t + 1)) (2 ^ t + r) = true :: getW (cube t) r := by
  show getW (consL false (cube t) ++ consL true (cube t)) (2 ^ t + r) = _
  have e : 2 ^ t + r = (consL false (cube t)).length + r := by rw [len_consL, LibAccEwAvg.len_cube]
  rw [e, getW_app_r, getW_consL true (cube t) r (by rw [LibAccEwAvg.len_cube]; exact hr)]

/-- **A single bit of the field code.** -/
theorem bit_encG {R : Type} (F : FFData R) (t : Nat) (p : List R) (j r : Nat) (hj : j < F.els.length) (hr : r < 2 ^ t) :
    bitAt (encG F t p) (j * 2 ^ t + r) = dotB (getW (cube t) r) (symb F t p (dec F j)) := by
  show bitAt (bindR (fun x => mpN (fun w => dotB w (symb F t p x)) (cube t)) F.els) (j * 2 ^ t + r) = _
  rw [bitAt_bindR F.K.zero _ (2 ^ t) (fun x => by rw [len_mpN, LibAccEwAvg.len_cube]) F.els j r hj hr]
  exact bitAt_mpN _ (cube t) r (by rw [LibAccEwAvg.len_cube]; exact hr)

end LibAccEncGBit

#print axioms LibAccEncGBit.bitAt_app_l
#print axioms LibAccEncGBit.bitAt_app_r
#print axioms LibAccEncGBit.getW_app_l
#print axioms LibAccEncGBit.getW_app_r
#print axioms LibAccEncGBit.getW_consL
#print axioms LibAccEncGBit.len_consL
#print axioms LibAccEncGBit.bitAt_mpN
#print axioms LibAccEncGBit.bitAt_bindR
#print axioms LibAccEncGBit.getW_cube_lo
#print axioms LibAccEncGBit.getW_cube_hi
#print axioms LibAccEncGBit.bit_encG
