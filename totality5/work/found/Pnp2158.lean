/-
  T330 piece 2158. found/Pnp2158 -- the cone branch with the front registers (route (a)-2, concrete
  checker H10 step (v), part (E6) F6b). cone_plug runs the cone branch (cone_br_run, Pnp2148) with
  G = 10, D = 8, Cc = 25, Z = 26, Jr = 27, X0 = 28, H = 29 (block 30 .. 33), t0 = 34, position register 15
  and supplies Sw = 1, S = 2, C = 4, Nc = 5, Pt = 6, Nj = 7 from a branch entry state (HS, Pnp2156) whose
  position register points at the rest z of the test name: it ends at tB of the cone value of chkT on the
  name 1 1 z, and on Acc in an Out0 state. rng gives the inequalities between a register block and a
  register outside it.

  lt', rng, cone_val, cone_plug.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2157

namespace Found.Pnp2158

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns)
open Found.Pnp779 (onesL)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp2108 (ZT chkT)
open Found.Pnp2114 (DecBAt Pos)
open Found.Pnp2118 (dZ3)
open Found.Pnp2123 (tB LtCpAt)
open Found.Pnp2132 (ScanAt)
open Found.Pnp2144 (OBAt)
open Found.Pnp2146 (IncAt)
open Found.Pnp2148 (cone_br_run)
open Found.Pnp2149 (in4)
open Found.Pnp2156 (HS Out0 outB hs_out)

theorem lt' (a b : Nat) (h : Nat.ble (a + 1) b = true) : a < b := Nat.le_of_ble_eq_true h

theorem rng (a R : Nat) (h : a + 4 < R \/ R < a + 1) : forall j, 1 <= j -> j <= 4 -> Nat.beq (a + j) R = false := by
  intro j lj uj
  cases h with
  | inl h => exact nb_lt _ _ (Nat.lt_of_le_of_lt (Nat.add_le_add_left uj a) h)
  | inr h => exact nb_gt _ _ (Nat.lt_of_lt_of_le h (Nat.add_le_add_left lj a))

theorem cone_val (xs : List (List Bool)) (k : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) (s W K N nJ : Nat)
    (z : List Bool) : chkT xs k psK Ps Wps ps pj s W K N nJ (dZ3 (N + 3) (true :: true :: z)) =
      (!(Found.Pnp2098.ltB (Found.Pnp2115.vR (Found.Pnp2109.decB z).1) (N + 1) &&
        Nat.beq (Found.Pnp2115.decNs2 (N + 3) (Found.Pnp2109.decB z).2).1.length (N + 3)) ||
      !(Found.Pnp2107.coneB (Found.Pnp1287.prP K (Found.Pnp1471.Cof xs k W W Wps))
        (Found.Pnp1777.jOff (Found.Pnp1466.jAny xs k (binV pj) W nJ)) (Found.Pnp2115.vR (Found.Pnp2109.decB z).1)
        (Found.Pnp2115.decNs2 (N + 3) (Found.Pnp2109.decB z).2).1)) := rfl

theorem cone_plug (xs : List (List Bool)) (q : List IIns) (o0 o1 o k k2 K oB oC Acc Rej : Nat) (a : Nat -> Nat -> Nat)
    (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool)
    (hd : DecBAt q o0 k2 15 27 12 o1) (hl : LtCpAt q o1 27 5 11 14 12 o Acc) (hs : ScanAt q o k2 4 15 28 34 oB oC Rej)
    (iS b1 b2 bB bC bE bO c1 c2 d1 d2 : Nat) (hob : OBAt q oB k k2 1 2 10 8 25 26 6 7 18 23 27 28 15 4 29 K iS Acc a Wps)
    (hin : IncAt q iS k2 15 4 29 28 10 oC Acc b1 b2 bB bC bE bO c1 c2 d1 d2)
    (s W N nJ B L : Nat) (hL : forall r e, (Wps (2 * r + e)).length <= L) (z l : List Bool) (y : Nat -> List Bool)
    (hy : HS W s N nJ pj y) (hpos : y 15 = l) (hP0 : Pos xs k2 (binV l) z) (hB : l.length + z.length <= B) :
    Exists fun Nn => Exists fun y' => IRuns xs q Nn o0 y (tB (chkT xs k psK Ps Wps ps pj s W K N nJ (dZ3 (N + 3) (true :: true :: z))) Acc Rej) y' /\
      (chkT xs k psK Ps Wps ps pj s W K N nJ (dZ3 (N + 3) (true :: true :: z)) = true -> Out0 y') := by
  rw [cone_val]
  have z0 : forall R, Nat.beq R 1 = false -> Nat.beq R 2 = false -> Nat.beq R 3 = false -> Nat.beq R 4 = false ->
      Nat.beq R 5 = false -> Nat.beq R 6 = false -> Nat.beq R 7 = false -> Nat.beq R 15 = false -> y R = [] := hy.2.2.2.2.2.2.2
  have gH : forall a', 1 <= a' -> a' <= 4 -> forall j, 1 <= j -> j <= 4 -> Nat.beq (10 + a') (29 + j) = false :=
    fun a' _ ua j lj _ => nb_lt _ _ (Nat.lt_of_le_of_lt (Nat.add_le_add_left ua 10) (Nat.lt_of_lt_of_le (lt' 14 30 rfl) (Nat.add_le_add_left lj 29)))
  obtain ⟨Nn, y', R, f, _⟩ := cone_br_run xs q o0 o1 5 o k k2 1 2 10 8 25 26 6 7 18 23 27 28 15 4 29 K 34 oB oC Rej Acc a Wps
    hd hl hs iS b1 b2 bB bC bE bO c1 c2 d1 d2 hob hin rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    ⟨⟨(in4 10 8 rfl rfl rfl rfl), (in4 10 28 rfl rfl rfl rfl), (in4 10 25 rfl rfl rfl rfl), (in4 10 1 rfl rfl rfl rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩, (in4 10 26 rfl rfl rfl rfl), (in4 10 6 rfl rfl rfl rfl), (in4 10 7 rfl rfl rfl rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨⟨(in4 10 8 rfl rfl rfl rfl), (in4 10 32 rfl rfl rfl rfl), (in4 10 25 rfl rfl rfl rfl), (in4 10 1 rfl rfl rfl rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩, (in4 10 26 rfl rfl rfl rfl), (in4 10 6 rfl rfl rfl rfl), (in4 10 7 rfl rfl rfl rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨(in4 10 2 rfl rfl rfl rfl), (in4 10 32 rfl rfl rfl rfl), (in4 10 28 rfl rfl rfl rfl), (in4 10 8 rfl rfl rfl rfl), (in4 10 18 rfl rfl rfl rfl), (in4 10 23 rfl rfl rfl rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨(in4 29 26 rfl rfl rfl rfl), (in4 29 8 rfl rfl rfl rfl), (in4 29 25 rfl rfl rfl rfl), (in4 29 18 rfl rfl rfl rfl), (in4 29 23 rfl rfl rfl rfl), (in4 29 1 rfl rfl rfl rfl), (in4 29 2 rfl rfl rfl rfl), (in4 29 7 rfl rfl rfl rfl), (in4 29 6 rfl rfl rfl rfl), (in4 29 28 rfl rfl rfl rfl), gH⟩
    (in4 10 26 rfl rfl rfl rfl) rfl (in4 10 27 rfl rfl rfl rfl) rfl (in4 29 15 rfl rfl rfl rfl) (in4 29 4 rfl rfl rfl rfl)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
    (fun j lj uj => ⟨rng 10 15 (Or.inl (lt' _ _ rfl)) j lj uj, rng 10 4 (Or.inr (lt' _ _ rfl)) j lj uj,
      rng 10 28 (Or.inl (lt' _ _ rfl)) j lj uj, rng 10 34 (Or.inl (lt' _ _ rfl)) j lj uj⟩)
    (fun j lj uj => ⟨rng 29 15 (Or.inr (lt' _ _ rfl)) j lj uj, rng 29 4 (Or.inr (lt' _ _ rfl)) j lj uj,
      rng 29 28 (Or.inr (lt' _ _ rfl)) j lj uj, rng 29 34 (Or.inl (lt' _ _ rfl)) j lj uj⟩)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (fun j lj uj => ⟨rng 29 12 (Or.inr (lt' _ _ rfl)) j lj uj, rng 29 27 (Or.inr (lt' _ _ rfl)) j lj uj⟩)
    rfl rfl rfl (in4 10 5 rfl rfl rfl rfl)
    (binV pj) W nJ ((y 6).length + nJ * W) B L N hL z l y
    (z0 26 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 8 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 25 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 18 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 23 rfl rfl rfl rfl rfl rfl rfl rfl)
    (z0 11 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 12 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 13 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 14 rfl rfl rfl rfl rfl rfl rfl rfl)
    (z0 30 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 31 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 32 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 33 rfl rfl rfl rfl rfl rfl rfl rfl)
    hy.1 hy.2.1 hy.2.2.2.2.2.2.1 hy.2.2.2.2.2.1 (Nat.le_refl _) (z0 27 rfl rfl rfl rfl rfl rfl rfl rfl) hy.2.2.2.2.1 hpos hP0 hB hy.2.2.2.1
    (z0 28 rfl rfl rfl rfl rfl rfl rfl rfl) (z0 34 rfl rfl rfl rfl rfl rfl rfl rfl)
  refine ⟨Nn, y', R, fun _ i hi => ?_⟩
  rw [f i ⟨outB i 15 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl), outB i 4 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl),
    outB i 28 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl), outB i 34 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)⟩
    ⟨outB i 12 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl), outB i 27 hi (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)⟩]
  exact hs_out W s N nJ pj y hy i hi

end Found.Pnp2158

#print axioms Found.Pnp2158.lt'
#print axioms Found.Pnp2158.rng
#print axioms Found.Pnp2158.cone_val
#print axioms Found.Pnp2158.cone_plug
