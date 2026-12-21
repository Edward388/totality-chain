/-
  lib/acc/AccLBridge.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: bridge between window 5's L′
  (Pnp2180 np_search, encoding fixed 2026-12-19 23:22 PST) and the bit language bitLB. mapCP, allBitsP and anySP are
  copies of Found.Pnp8.mapC, Found.Pnp8.allBits and Found.Pnp2180.anyS; allBitsP_cube: allBitsP m = cube m;
  anySP_anyL: anySP = anyL. valM reads a word most significant bit first; for j < 2^m the j-th word of cube m has
  length m and value j (len_getW_cube, valM_cube). lprime_eq: the body of L′, anySP over allBitsP (2^m) of
  chkLBb (tables of F) ∧ bit valM jb, at jb = getW (cube m) j equals bitLB F t q G K A bs (2^m) j.
    mapCP, allBitsP, anySP, bv, valM, mapCP_consL, allBitsP_cube, anySP_anyL, len_getW_cube, valM_cube, lprime_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEasyTabS

namespace LibAccLBridge
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists
open LibAccAdvice LibAccLChk LibAccEncGBit LibAccLBit LibAccLBitAdv LibAccChkLBb LibAccFieldTable LibKumTower

def mapCP (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | p :: ps => (b :: p) :: mapCP b ps

def allBitsP : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => mapCP false (allBitsP n) ++ mapCP true (allBitsP n)

def anySP (c : List Bool → Bool) : List (List Bool) → Bool
  | [] => false
  | w :: ws => c w || anySP c ws

def bv (b : Bool) : Nat := match b with
  | true => 1
  | false => 0

/-- The value of a word read most significant bit first. -/
def valM : List Bool → Nat
  | [] => 0
  | b :: l => bv b * 2 ^ l.length + valM l

theorem mapCP_consL (b : Bool) : ∀ l : List (List Bool), mapCP b l = consL b l
  | [] => rfl
  | p :: ps => congrArg ((b :: p) :: ·) (mapCP_consL b ps)

theorem allBitsP_cube : ∀ m : Nat, allBitsP m = cube m
  | 0 => rfl
  | m + 1 => by
    show mapCP false (allBitsP m) ++ mapCP true (allBitsP m) = consL false (cube m) ++ consL true (cube m)
    rw [mapCP_consL, mapCP_consL, allBitsP_cube m]

theorem anySP_anyL (c : List Bool → Bool) : ∀ ws : List (List Bool), anySP c ws = anyL c ws
  | [] => rfl
  | w :: ws => by
    show (c w || anySP c ws) = (match c w with | true => true | false => anyL c ws)
    rw [anySP_anyL c ws]
    cases c w with
    | true => rfl
    | false => rfl

theorem small_r (m r : Nat) (h : 2 ^ m + r < 2 ^ (m + 1)) : r < 2 ^ m := by
  cases Nat.decLt r (2 ^ m) with
  | isTrue hr => exact hr
  | isFalse hr =>
    have h1 : 2 ^ m + 2 ^ m ≤ 2 ^ m + r := Nat.add_le_add_left (Nat.ge_of_not_lt hr) _
    have e : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
      show 2 ^ m * 2 = 2 ^ m + 2 ^ m
      generalize 2 ^ m = a; lib_nat
    rw [e] at h
    exact absurd (Nat.lt_of_le_of_lt h1 h) (Nat.lt_irrefl _)

theorem len_val_cube : ∀ (m j : Nat), j < 2 ^ m → (getW (cube m) j).length = m ∧ valM (getW (cube m) j) = j
  | 0, 0, _ => ⟨rfl, rfl⟩
  | 0, j + 1, h => absurd h (Nat.not_succ_le_zero _ ∘ Nat.le_of_succ_le_succ)
  | m + 1, j, h => by
    cases Nat.decLt j (2 ^ m) with
    | isTrue hj =>
      rw [getW_cube_lo m j hj]
      have ih := len_val_cube m j hj
      refine ⟨congrArg Nat.succ ih.1, ?_⟩
      show 0 * 2 ^ (getW (cube m) j).length + valM (getW (cube m) j) = j
      rw [Nat.zero_mul, Nat.zero_add]
      exact ih.2
    | isFalse hj =>
      match Nat.le.dest (Nat.ge_of_not_lt hj) with
      | ⟨r, hr⟩ =>
        rw [← hr] at h ⊢
        have hr' := small_r m r h
        rw [getW_cube_hi m r hr']
        have ih := len_val_cube m r hr'
        refine ⟨congrArg Nat.succ ih.1, ?_⟩
        show 1 * 2 ^ (getW (cube m) r).length + valM (getW (cube m) r) = 2 ^ m + r
        rw [ih.1, ih.2, Nat.one_mul]

theorem len_getW_cube (m j : Nat) (h : j < 2 ^ m) : (getW (cube m) j).length = m := (len_val_cube m j h).1

theorem valM_cube (m j : Nat) (h : j < 2 ^ m) : valM (getW (cube m) j) = j := (len_val_cube m j h).2

section
variable {R : Type} (F : FFData R)

/-- **The body of window 5's L′ is the bit language.** -/
theorem lprime_eq (t q m : Nat) (G : AF) (K : Nat) (A : List Nat) (bs : List Bool) (j : Nat) (hj : j < 2 ^ m) :
    anySP (fun z => chkLBb t F.els.length (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length) (enc F F.K.zero)
        (enc F F.K.one) q G K A bs z && bitAt z (valM (getW (cube m) j))) (allBitsP (2 ^ m)) =
      bitLB F t q G K A bs (2 ^ m) j := by
  rw [allBitsP_cube, anySP_anyL, valM_cube m j hj]
  exact anyL_congr _ _ (cube (2 ^ m)) (fun z => by rw [chkLBb_eq])

end

end LibAccLBridge

#print axioms LibAccLBridge.mapCP_consL
#print axioms LibAccLBridge.allBitsP_cube
#print axioms LibAccLBridge.anySP_anyL
#print axioms LibAccLBridge.small_r
#print axioms LibAccLBridge.len_val_cube
#print axioms LibAccLBridge.len_getW_cube
#print axioms LibAccLBridge.valM_cube
#print axioms LibAccLBridge.lprime_eq
