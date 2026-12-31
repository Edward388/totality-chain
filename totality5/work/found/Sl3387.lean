/-
  T330 generated piece Sl3387 (gen_seedless.py from found/Pnp3387, seedless count of Pnp3613/Pnp3614). found/Sl3387 -- H67 route (i), near-linear decider, step (c4g-4): the round's choice by the count scan.
  nxR of Pnp3384 agrees with nxB on every point but the last, so the points of allBits k form a chain for nxR too
  (chain_allR), and the least candidate is the scan with nxR (amin_allR). The round's choice compares the keys
  2^count * 2^c, which order like the counts (ble_pow of Pnp3113). Starting the scan from the count M + 1, above every
  count, the chosen point of the round is the best point of the count scan with nxR (round_scanN), which is the scan that
  the loop of steps computes (fold_scan of Pnp3386).
    * chain_allR, amin_allR, cntF, round_scanN.
  CIC dependence: none.
-/
import found.Sl3386
import found.Pnp3372
import found.Pnp3113
import found.Pnp3614
namespace Found.Sl3387
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp2646 (cntB)
open Found.Pnp2636 (aminA amin)
open Found.Pnp2673 (pairsOf)
open Found.Pnp8 (allBits)
open Found.Pnp2269 (nthL len_allB len_nth val_nth)
open Found.Pnp2260 (valF)
open Found.Pnp3368 (scanP pickA nxB Chain chain_of_nth zipC_map amin_chain)
open Found.Pnp3384 (nxR nx_eq)
open Found.Sl3386 (candN)

/-- **the points form a chain for nxR.** -/
theorem chain_allR (n : Nat) : Chain nxR (allBits n) := by
  refine chain_of_nth nxR (allBits n) ?_
  intro k hk
  rw [len_allB] at hk
  have hk0 : k < 2 ^ n := Nat.lt_of_succ_lt hk
  rw [<- nx_eq n k hk]
  show nthL (allBits (nthL (allBits n) k).length) (valF (nthL (allBits n) k) + 1) = nthL (allBits n) (k + 1)
  rw [len_nth n k hk0, val_nth n k hk0]

theorem amin_allR {X : Type} (A : X -> Nat) (cand : List Bool -> Bool -> X) (f : List Bool -> Bool) (n : Nat) (a : X) :
    aminA A a ((allBits n).map (fun y => cand y (f y))) =
      (scanP (pickA A) cand nxR (a, nthL (allBits n) 0) ((allBits n).map f)).1 := by
  have hc := chain_allR n
  have hl := len_allB n
  revert hc hl
  cases allBits n with
  | nil =>
    intro _ hl
    have h1 := Found.Pnp2549.one_le_pow2 n
    rw [<- hl] at h1
    exact absurd h1 (Nat.not_succ_le_zero 0)
  | cons y ys =>
    intro hc _
    rw [<- zipC_map cand f (y :: ys)]
    exact amin_chain A cand nxR ((y :: ys).map f) a y ys hc (Found.Pnp3088.map_len f (y :: ys))

/-- the count of a point. -/
def cntF (n L l M hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool)) (y : List Bool) : Nat :=
  cntB (Found.Pnp3614.ansP n L l M hh g (pairsOf f ps ++ [(y, f y)])) M

/-- **the round's choice is the best point of the count scan with nxR.** -/
theorem round_scanN (n L l M c hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool))
    (k : Nat) (d : List Bool)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length) :
    amin (Found.Pnp3613.ctrHg n L l M c hh f g ps) d (allBits k) =
      (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g (pairsOf f ps)) nxR
        ((M + 1, []), nthL (allBits k) 0) ((allBits k).map f)).1.2 := by
  rw [Found.Pnp3112.amin_ble (Found.Pnp3613.ctrHg n L l M c hh f g ps) (cntF n L l M hh f g ps) (fun x y => by
    rw [Found.Pnp3614.ctrH_local n L l M c hh f g ps hg x, Found.Pnp3614.ctrH_local n L l M c hh f g ps hg y]
    exact Found.Pnp3113.ble_pow _ _ c) d (allBits k)]
  rw [<- amin_allR (fun p : Prod Nat (List Bool) => p.1) (candN n L l M hh g (pairsOf f ps)) f k (M + 1, [])]
  have hl := len_allB k
  generalize allBits k = AB at hl
  cases AB with
  | nil =>
    have h1 := Found.Pnp2549.one_le_pow2 k
    rw [<- hl] at h1
    exact absurd h1 (Nat.not_succ_le_zero 0)
  | cons y0 ys =>
    show aminA (cntF n L l M hh f g ps) y0 ys =
      (aminA (fun p : Prod Nat (List Bool) => p.1)
        (cond (Nat.ble (M + 1) (cntF n L l M hh f g ps y0)) (M + 1, []) (cntF n L l M hh f g ps y0, y0))
        (ys.map (fun y => (cntF n L l M hh f g ps y, y)))).2
    rw [Found.Pnp992.ble_false (M + 1) (cntF n L l M hh f g ps y0) (Nat.lt_succ_of_le (Found.Pnp2646.cntB_le _ M))]
    show aminA (cntF n L l M hh f g ps) y0 ys =
      (aminA (fun p : Prod Nat (List Bool) => p.1) (cntF n L l M hh f g ps y0, y0)
        (ys.map (fun y => (cntF n L l M hh f g ps y, y)))).2
    rw [Found.Pnp3372.aminA_key]

end Found.Sl3387

#print axioms Found.Sl3387.chain_allR
#print axioms Found.Sl3387.amin_allR
#print axioms Found.Sl3387.round_scanN
