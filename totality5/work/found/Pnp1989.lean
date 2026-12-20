/-
  T330 piece 1989. found/Pnp1989 -- the honest witness string of one goal block, packed (route (a)-2,
  concrete checker H10 step (iv), PNP_MAP note 91 progress 673): honS places, on string k of xs1, the
  y copy (string k of xsY) below Q0, the count field bitsW W n and the n cone items Fi from Q0, and the
  goal item itemF W j pcG recsG roG T at Q0 + 1 W + n itemL W T, cut at length N. For it, at once
  (hon_pack): it agrees with the y copy below Y <= Q0 (hA), the count field is n (hcount), the goal
  item node is j + 1 (hj) and the goal readouts are roG r e (hf0 with roG r 0 = bitsW W kk).

  honS, hon_pack.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1988
import lib.Semi

namespace Found.Pnp1989

set_option autoImplicit false

open Found.Pnp774 (binV strAt)
open Found.Pnp1865 (setS)
open Found.Pnp1898 (fnL)
open Found.Pnp1653 (AllW putFs)
open Found.Pnp1654 (putAll)
open Found.Pnp1430 (fN)
open Found.Pnp1385 (bitsW)
open Found.Pnp1849 (itemF)
open Found.Pnp1850 (catF)
open Found.Pnp1438 (itemL)
open Found.Pnp1362 (oC)
open Found.Pnp1437 (itemP)
open Found.Pnp1339 (fldA)
open Found.Pnp1880 (AgB)
open Found.Pnp1985 (yB)

/-- The honest witness list of one goal block. -/
def honS (xs1 xsY : List (List Bool)) (k N W Q0 n j pcG T : Nat) (Fi : Nat -> List (List Bool))
    (recsG : List (List Bool)) (roG : Nat -> Nat -> List Bool) : List (List Bool) :=
  setS xs1 k (fnL (putAll [] (putFs Q0 W (bitsW W n :: catF Fi n)
    (putFs (Q0 + 1 * W + n * itemL W T) W (itemF W j pcG recsG roG T) (yB xsY k)))) N)

theorem hon_pack (xs1 xsY : List (List Bool)) (k N W Q0 n j pcG T Y : Nat) (Fi : Nat -> List (List Bool))
    (recsG : List (List Bool)) (roG : Nat -> Nat -> List Bool)
    (hk : k < xs1.length) (hY : forall p, p < Y -> Exists fun b => strAt xsY k p = some b) (hYQ : Y <= Q0)
    (hFl : forall i, (Fi i).length = 2 + 8 * T + 2 * T) (hFw : forall i, AllW W (Fi i))
    (hwG : AllW W (itemF W j pcG recsG roG T)) (hr : recsG.length = 8 * T)
    (hN : Q0 + 1 * W + n * itemL W T + (2 + 8 * T + 2 * T) * W <= N)
    (hn : n < Found.Pnp1179.pw 2 W) (hj : j + 1 < Found.Pnp1179.pw 2 W) :
    AgB (honS xs1 xsY k N W Q0 n j pcG T Fi recsG roG) xsY k Y /\
    binV (fN (honS xs1 xsY k N W Q0 n j pcG T Fi recsG roG) k Q0 W 0) = n /\
    binV (fN (honS xs1 xsY k N W Q0 n j pcG T Fi recsG roG) k (Q0 + 1 * W + n * itemL W T) W 0) = j + 1 /\
    (forall r e, r < T -> e < 2 -> fldA (honS xs1 xsY k N W Q0 n j pcG T Fi recsG roG) k
      (oC (itemP (Q0 + 1 * W + n * itemL W T) W + 8 * W * T) W r) W e = roG r e) := by
  have hw : AllW W (bitsW W n :: catF Fi n) := ⟨Found.Pnp1385.len_bitsW W n, Found.Pnp1850.catF_allW W Fi hFw n⟩
  have hQ : Q0 + (bitsW W n :: catF Fi n).length * W <= Q0 + 1 * W + n * itemL W T :=
    Nat.le_of_eq (Found.Pnp1988.list_end Q0 W T n (bitsW W n) Fi hFl)
  have hQG : Q0 <= Q0 + 1 * W + n * itemL W T := Nat.le_trans (Nat.le_add_right Q0 _) (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
  have hGN : Q0 + 1 * W + n * itemL W T <= N := Nat.le_trans (Nat.le_add_right _ _) hN
  have hYN : Y <= N := Nat.le_trans hYQ (Nat.le_trans hQG hGN)
  have hW0 : Q0 + 0 * W + W <= N := by
    have e0 : Q0 + 0 * W + W = Q0 + 1 * W := by rw [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    rw [e0]
    exact Nat.le_trans (Nat.le_add_right _ _) hGN
  have hG0 : Q0 + 1 * W + n * itemL W T + 0 * W + W <= N := by
    rw [Nat.zero_mul, Nat.add_zero]
    have h1 : W <= (2 + 8 * T + 2 * T) * W := by
      have e1 : (2 + 8 * T + 2 * T) * W = W + (1 + 8 * T + 2 * T) * W := by lib_nat
      rw [e1]; exact Nat.le_add_right W _
    exact Nat.le_trans (Nat.add_le_add_left h1 _) hN
  refine ⟨?_, ?_, ?_, ?_⟩
  . exact Found.Pnp1985.hon_agb xs1 xsY k Y Q0 _ N W _ _ hk hY hYQ hQG hYN hw hwG
  . exact Found.Pnp1988.hon_count xs1 k N W Q0 n (catF Fi n) _ hk (Found.Pnp1850.catF_allW W Fi hFw n) hW0 hn
  . exact Found.Pnp1987.goal_node xs1 k N W Q0 _ j pcG T _ recsG roG (yB xsY k) hk hw hwG hQ hG0 hj
  . exact fun r e hrT he => Found.Pnp1987.goal_ro xs1 k N W Q0 _ j pcG T _ recsG roG (yB xsY k) hk hw hwG hr hQ hN r e hrT he

end Found.Pnp1989

#print axioms Found.Pnp1989.hon_pack
