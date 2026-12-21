/-
  T330 piece 2273. found/Pnp2273 -- tables followed by more bits, and sections of tables one after another.

  The proof bit string is the oracle table followed by the prover tables and padding, so tables are read
  with more bits after them. Reading a block of a concatenation of blocks does not see what comes after
  (blkB_flatR), so the oracle and list tables are read correctly with any suffix (rd_tab_app, rd_tabL_app).
  The prover tables for the prefix lengths j = 0, 1, ... are laid out one after another (secsF); skipping
  j sections by their lengths (skipF) reaches section j (skip_secs). A list table has length
  2^(nbits f n) times nbits f B (len_tabL), so the section lengths are known from the parameters alone.
    * blkB_flatR, rd_tab_app, rd_tabL_app, len_flatB, len_tabL, secsF, skipF, skip_secs, skip_at.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2272

namespace Found.Pnp2273

set_option autoImplicit false

open DetChain
open Found.Pnp8 (allBits)
open Found.Pnp2242 (tkL drL tk_app dr_app)
open Found.Pnp2252 (Complete)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (valF decP)
open Found.Pnp2269 (nthL len_allB val_lt nth_val len_enc)
open Found.Pnp2270 (flatB blkB drL_add AllLen nthL_map allLen_map len_map'' getD_nthL addr len_addr dec_addr tab rdT)
open Found.Pnp2272 (tabL rdL)
open Found.Owf140 (app_assoc')

theorem blkB_flatR (f : Nat) (rest : List Bool) : forall (L : List (List Bool)) (j : Nat), AllLen f L -> j < L.length ->
    blkB f j (flatB L ++ rest) = nthL L j
  | [], _, _, h => nomatch h
  | u :: L, 0, h, _ => by
    show tkL f (drL (0 * f) ((u ++ flatB L) ++ rest)) = u
    rw [Nat.zero_mul, app_assoc']
    show tkL f (u ++ (flatB L ++ rest)) = u
    rw [<- h.1]
    exact tk_app _ u
  | u :: L, j + 1, h, hj => by
    show tkL f (drL ((j + 1) * f) ((u ++ flatB L) ++ rest)) = nthL L j
    rw [Nat.succ_mul, drL_add, app_assoc']
    have e : drL f (u ++ (flatB L ++ rest)) = flatB L ++ rest := by rw [<- h.1]; exact dr_app _ u
    rw [e]
    exact blkB_flatR f rest L j h.2 (Nat.lt_of_succ_lt_succ hj)

theorem len_flatB (s : Nat) : forall L : List (List Bool), AllLen s L -> (flatB L).length = L.length * s
  | [], _ => (Nat.zero_mul s).symm
  | u :: L, h => by
    show (u ++ flatB L).length = (L.length + 1) * s
    rw [Found.Pnp2269.len_app', h.1, len_flatB s L h.2, Nat.succ_mul, Nat.add_comm]

variable {R : Type} (K : CRing R)

theorem rd_tab_app (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (n : Nat) (g : List R -> R) (x : List R) (hx : x.length = n)
    (rest : List Bool) : rdT K deq d els f (tab K deq d els f n g ++ rest) x = g x := by
  have hA := len_addr K deq hdeq d els hc f hl x
  rw [hx] at hA
  have hv : valF (addr K deq f els x) < (allBits (nbits f n)).length := by
    rw [len_allB, <- hA]
    exact val_lt _
  show decP d els (blkB f (valF (addr K deq f els x))
    (flatB ((allBits (nbits f n)).map (fun u => Found.Pnp2269.encE K deq f els (g (decV (decP d els) f n u)))) ++ rest)) = g x
  rw [blkB_flatR f rest _ _ (allLen_map f _ (fun u => len_enc K deq hdeq d els f hl _ (hc _)) _)
    (by rw [len_map'']; exact hv), nthL_map _ _ _ [] hv, getD_nthL _ _ hv]
  have e : nthL (allBits (nbits f n)) (valF (addr K deq f els x)) = addr K deq f els x := by
    have t := nth_val (addr K deq f els x)
    rw [hA] at t
    exact t
  rw [e]
  have e2 : decV (decP d els) f n (addr K deq f els x) = x := by
    have t := dec_addr K deq hdeq d els hc f hl x
    rw [hx] at t
    exact t
  rw [e2]
  exact Found.Pnp2269.dec_enc K deq hdeq d els f hl (g x) (hc _)

theorem rd_tabL_app (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (n B : Nat) (g : List R -> List R)
    (hg : forall y, (g y).length = B) (x : List R) (hx : x.length = n) (rest : List Bool) :
    rdL K deq d els f B (tabL K deq d els f n g ++ rest) x = g x := by
  have hA := len_addr K deq hdeq d els hc f hl x
  rw [hx] at hA
  have hv : valF (addr K deq f els x) < (allBits (nbits f n)).length := by
    rw [len_allB, <- hA]
    exact val_lt _
  have hlen : forall u, (addr K deq f els (g (decV (decP d els) f n u))).length = nbits f B := fun u => by
    rw [len_addr K deq hdeq d els hc f hl, hg]
  show decV (decP d els) f B (blkB (nbits f B) (valF (addr K deq f els x))
    (flatB ((allBits (nbits f n)).map (fun u => addr K deq f els (g (decV (decP d els) f n u)))) ++ rest)) = g x
  rw [blkB_flatR (nbits f B) rest _ _ (allLen_map (nbits f B) _ hlen _) (by rw [len_map'']; exact hv),
    nthL_map _ _ _ [] hv, getD_nthL _ _ hv]
  have e : nthL (allBits (nbits f n)) (valF (addr K deq f els x)) = addr K deq f els x := by
    have t := nth_val (addr K deq f els x)
    rw [hA] at t
    exact t
  rw [e]
  have e2 : decV (decP d els) f n (addr K deq f els x) = x := by
    have t := dec_addr K deq hdeq d els hc f hl x
    rw [hx] at t
    exact t
  rw [e2]
  have t := dec_addr K deq hdeq d els hc f hl (g x)
  rw [hg] at t
  exact t

theorem len_tabL (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (n B : Nat) (g : List R -> List R)
    (hg : forall y, (g y).length = B) : (tabL K deq d els f n g).length = 2 ^ nbits f n * nbits f B := by
  have hlen : forall u, (addr K deq f els (g (decV (decP d els) f n u))).length = nbits f B := fun u => by
    rw [len_addr K deq hdeq d els hc f hl, hg]
  show (flatB ((allBits (nbits f n)).map (fun u => addr K deq f els (g (decV (decP d els) f n u))))).length = _
  rw [len_flatB (nbits f B) _ (allLen_map (nbits f B) _ hlen _), len_map'', len_allB]

/-- Sections T s, T (s + 1), ..., k of them, one after another. -/
def secsF (T : Nat -> List Bool) : Nat -> Nat -> List Bool
  | 0, _ => []
  | k + 1, s => T s ++ secsF T k (s + 1)

/-- Skip j sections of lengths L s, L (s + 1), ... -/
def skipF (L : Nat -> Nat) : Nat -> Nat -> List Bool -> List Bool
  | 0, _, pi => pi
  | j + 1, s, pi => skipF L j (s + 1) (drL (L s) pi)

theorem skip_secs (T : Nat -> List Bool) (L : Nat -> Nat) (hL : forall i, (T i).length = L i) (k : Nat) (R0 : List Bool) :
    forall (j s : Nat), skipF L j s (secsF T (j + k) s ++ R0) = secsF T k (s + j) ++ R0
  | 0, s => by rw [Nat.zero_add]; rfl
  | j + 1, s => by
    have e1 : j + 1 + k = (j + k) + 1 := Nat.add_right_comm j 1 k
    rw [e1]
    show skipF L j (s + 1) (drL (L s) ((T s ++ secsF T (j + k) (s + 1)) ++ R0)) = secsF T k (s + (j + 1)) ++ R0
    rw [app_assoc', <- hL s, dr_app, skip_secs T L hL k R0 j (s + 1), Nat.add_right_comm s 1 j]
    rfl

/-- Section j of the sections from 0, followed by the rest. -/
theorem skip_at (T : Nat -> List Bool) (L : Nat -> Nat) (hL : forall i, (T i).length = L i) (j k : Nat) (R0 : List Bool) :
    skipF L j 0 (secsF T (j + (k + 1)) 0 ++ R0) = T j ++ (secsF T k (j + 1) ++ R0) := by
  rw [skip_secs T L hL (k + 1) R0 j 0, Nat.zero_add]
  show (T j ++ secsF T k (j + 1)) ++ R0 = _
  exact app_assoc' _ _ _

end Found.Pnp2273

#print axioms Found.Pnp2273.blkB_flatR
#print axioms Found.Pnp2273.len_flatB
#print axioms Found.Pnp2273.rd_tab_app
#print axioms Found.Pnp2273.rd_tabL_app
#print axioms Found.Pnp2273.len_tabL
#print axioms Found.Pnp2273.secsF
#print axioms Found.Pnp2273.skipF
#print axioms Found.Pnp2273.skip_secs
#print axioms Found.Pnp2273.skip_at
