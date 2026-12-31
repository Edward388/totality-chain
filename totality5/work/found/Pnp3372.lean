/-
  T330 piece 3372. found/Pnp3372 -- H67 route (i), near-linear decider, step (c3): the decider's round is a table scan.
  The round step of the uniform decider chooses amin (ctrH ... ps) d over the points allBits k (loop_ctrH of Pnp3114).
  With ans_local (Pnp3370), ctrH ps y is the key keyP of the pair list pairsOf f ps ++ [(y, f y)] (ctrH_local). So with
  candP P y b = (keyP (P ++ [(y, b)]), y), a sentinel best (pow2 M pow2 c + 1, []) above every key (ctrH_le), and
  amin_all of Pnp3368, the round's choice is the point part of a left fold over the table bits map f (allBits k) whose
  state is the best (key, point) and the current point, and whose step reads only the pair list of the chosen points,
  the current point and its table bit (round_scan).
    * keyP, candP, ctrH_local, ctrH_le, aminA_key, round_scan.
  CIC dependence: none.
-/
import found.Pnp3368
import found.Pnp3370
import found.Pnp2685
import found.Pnp974
import found.Pnp992
namespace Found.Pnp3372
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp2646 (cntB)
open Found.Pnp2636 (aminA amin)
open Found.Pnp2673 (pairsOf)
open Found.Pnp8 (allBits)
open Found.Pnp2269 (nthL len_allB)
open Found.Pnp3368 (scanP pickA nxB amin_all)
open Found.Pnp3370 (ansP ans_local)

/-- the key of a pair list. -/
def keyP (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) : Nat :=
  pow2 (cntB (ansP n L l M hh g P) M) * pow2 c

/-- the candidate of the point y with table bit b after the chosen pairs P. -/
def candP (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (y : List Bool) (b : Bool) :
    Prod Nat (List Bool) := (keyP n L l M c hh g (P ++ [(y, b)]), y)

theorem ctrH_local (n L l M c hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool))
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length) (y : List Bool) :
    Found.Pnp2685.ctrH n L l M c hh f g ps y = keyP n L l M c hh g (pairsOf f ps ++ [(y, f y)]) := by
  show pow2 (cntB (Found.Pnp3114.ansH n L l M hh f g ps y) M) * pow2 c = _
  exact congrArg (fun t => pow2 t * pow2 c)
    (Found.Pnp2685.cntB_congr _ _ M (fun m hm => ans_local n L l M hh f g ps y m (hg m hm)))

theorem ctrH_le (n L l M c hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool))
    (y : List Bool) : Found.Pnp2685.ctrH n L l M c hh f g ps y <= pow2 M * pow2 c :=
  Nat.mul_le_mul_right (pow2 c) (Found.Pnp2646.pow2_le _ _ (Found.Pnp2646.cntB_le _ M))

theorem aminA_key {Y : Type} (A : Y -> Nat) : forall (ys : List Y) (b : Y),
    aminA (fun p : Prod Nat Y => p.1) (A b, b) (ys.map (fun y => (A y, y))) = (A (aminA A b ys), aminA A b ys)
  | [], _ => rfl
  | y :: ys, b => by
    show aminA (fun p : Prod Nat Y => p.1) (cond (Nat.ble (A b) (A y)) (A b, b) (A y, y)) (ys.map (fun y => (A y, y))) =
      (A (aminA A (cond (Nat.ble (A b) (A y)) b y) ys), aminA A (cond (Nat.ble (A b) (A y)) b y) ys)
    have e : cond (Nat.ble (A b) (A y)) (A b, b) (A y, y) =
        (A (cond (Nat.ble (A b) (A y)) b y), cond (Nat.ble (A b) (A y)) b y) := by
      cases Nat.ble (A b) (A y) with
      | true => rfl
      | false => rfl
    rw [e]
    exact aminA_key A ys _

/-- **the decider's round choice is a scan of the table with a small state.** -/
theorem round_scan (n L l M c hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool))
    (k : Nat) (d : List Bool)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length) :
    amin (Found.Pnp2685.ctrH n L l M c hh f g ps) d (allBits k) =
      (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candP n L l M c hh g (pairsOf f ps)) nxB
        ((pow2 M * pow2 c + 1, []), nthL (allBits k) 0) ((allBits k).map f)).1.2 := by
  rw [<- amin_all (fun p : Prod Nat (List Bool) => p.1) (candP n L l M c hh g (pairsOf f ps)) f k (pow2 M * pow2 c + 1, [])]
  rw [Found.Pnp974.map_congr' (fun y => candP n L l M c hh g (pairsOf f ps) y (f y))
    (fun y => (Found.Pnp2685.ctrH n L l M c hh f g ps y, y))
    (fun y => (congrArg (fun t => (t, y)) (ctrH_local n L l M c hh f g ps hg y)).symm)]
  have hl := len_allB k
  generalize allBits k = AB at hl
  cases AB with
  | nil =>
    have h1 := Found.Pnp2549.one_le_pow2 k
    rw [<- hl] at h1
    exact absurd h1 (Nat.not_succ_le_zero 0)
  | cons y0 ys =>
    show aminA (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 ys =
      (aminA (fun p : Prod Nat (List Bool) => p.1)
        (cond (Nat.ble (pow2 M * pow2 c + 1) (Found.Pnp2685.ctrH n L l M c hh f g ps y0))
          (pow2 M * pow2 c + 1, []) (Found.Pnp2685.ctrH n L l M c hh f g ps y0, y0))
        (ys.map (fun y => (Found.Pnp2685.ctrH n L l M c hh f g ps y, y)))).2
    rw [Found.Pnp992.ble_false _ _ (Nat.lt_succ_of_le (ctrH_le n L l M c hh f g ps y0))]
    show aminA (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 ys =
      (aminA (fun p : Prod Nat (List Bool) => p.1) (Found.Pnp2685.ctrH n L l M c hh f g ps y0, y0)
        (ys.map (fun y => (Found.Pnp2685.ctrH n L l M c hh f g ps y, y)))).2
    rw [aminA_key]

end Found.Pnp3372

#print axioms Found.Pnp3372.ctrH_local
#print axioms Found.Pnp3372.ctrH_le
#print axioms Found.Pnp3372.aminA_key
#print axioms Found.Pnp3372.round_scan
