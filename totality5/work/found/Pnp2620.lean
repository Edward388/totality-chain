/-
  T330 piece 2620. found/Pnp2620 -- W53s attack (b), step b3: an odd summed coefficient is substituted away.
  Let every bottom gate have period 2 and let A = aS gs have an odd coefficient A_j (j < m+1). The input map
  X z = upd (upd z m z_j) j (phi z) copies z_j to coordinate m and sets coordinate j to the value phi z that puts X z
  on the hyperplane od (lsum A x (m+1)) = od (lsum A 1 (m+1)) (on_H). There the count c + cnt is even (even_X), so
  the MOD_6^{0} top is the mod-3 test (Pnp2617.top_mod3), andB (X z) (m+1) = andB z m (and_X), and every gate on X z is
  a period-2 gate on z with coefficients a + a_j A + a bump at j (gate_X, odX, od_bv). Pnp2589.w53g_and on m
  variables then gives 2^m <= 1 + K + K^2 with the same number of gates (w53b_odd).
    * beq_self, phi, X, eA, odX, bv, od_bv, on_H, phi_one, and_X, per2_eq, ev_of_od, trG, gate_X, cnt_tr, len_map,
      per_map, even_X, w53b_odd.
  CIC dependence: none.
-/
import found.Pnp2619
namespace Found.Pnp2620
set_option autoImplicit false
open LibMod (md)
open LibAccDagAnd (andB)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2589 (cnt w53g_and)
open Found.Pnp2595 (ev)
open Found.Pnp2614 (aS)
open Found.Pnp2619 (od od_add od_cond od_mul upd upd_ge od_upd od_lin dlt lsum_delta_ge od_delta le_ne_lt lsum_congr
  beq_lt beq_symm and_all all_and)

theorem beq_self : forall m : Nat, Nat.beq m m = true
  | 0 => rfl
  | m + 1 => beq_self m

def eA (A : Nat -> Nat) (m : Nat) : Bool := od (lsum A (fun _ => true) (m + 1))
def phi (A : Nat -> Nat) (m j : Nat) (z : Nat -> Bool) : Bool :=
  xor (xor (eA A m) (od (lsum A z m))) (xor (od (A m) && z j) (z j))
def X (A : Nat -> Nat) (m j : Nat) (z : Nat -> Bool) : Nat -> Bool := upd (upd z m (z j)) j (phi A m j z)

theorem odX (A a : Nat -> Nat) (m j : Nat) (hj : j < m + 1) (z : Nat -> Bool) :
    od (lsum a (X A m j z) (m + 1)) =
      xor (xor (od (lsum a z m)) (z j && od (a m))) (od (a j) && xor (xor (eA A m) (od (lsum A z m))) (od (A m) && z j)) := by
  have wj : upd z m (z j) j = z j := by show cond (Nat.beq j m) (z j) (z j) = z j; cases Nat.beq j m <;> rfl
  have um : upd z m (z j) m = z j := by show cond (Nat.beq m m) (z j) (z m) = z j; rw [beq_self]; rfl
  have lw : od (lsum a (upd z m (z j)) (m + 1)) = xor (od (lsum a z m)) (z j && od (a m)) := by
    show od (lsum a (upd z m (z j)) m + cond (upd z m (z j) m) (a m) 0) = _
    rw [upd_ge a z m (z j) m (Nat.le_refl m), um, od_add, od_cond]
  unfold X
  rw [od_upd a _ j _ (m + 1) hj, lw, wj]
  unfold phi
  cases z j <;> cases eA A m <;> cases od (lsum A z m) <;> cases od (A m) <;> cases od (a j) <;> rfl

def bv (A : Nat -> Nat) (m j : Nat) (a : Nat -> Nat) (i : Nat) : Nat :=
  (a i + a j * A i) + dlt j (a m + a j * A m) i

theorem od_bv (A a : Nat -> Nat) (m j : Nat) (hj : j < m + 1) (hA : od (A j) = true) (z : Nat -> Bool) :
    od (lsum a (X A m j z) (m + 1)) = xor (od (lsum (bv A m j a) z m)) (od (a j) && eA A m) := by
  have eL : lsum (bv A m j a) z m = lsum (fun i => a i + a j * A i) z m + lsum (dlt j (a m + a j * A m)) z m :=
    Found.Pnp2604.lsum_add _ _ z m
  rw [odX A a m j hj z, eL, od_add, od_lin]
  cases e : Nat.beq j m with
  | false =>
    have hjm : j < m := le_ne_lt j m (Nat.le_of_lt_succ hj) (beq_symm j m e)
    rw [od_delta j _ z m hjm, od_add, od_mul]
    cases z j <;> cases eA A m <;> cases od (lsum A z m) <;> cases od (A m) <;> cases od (a j) <;> cases od (a m) <;>
      cases od (lsum a z m) <;> rfl
  | true =>
    have ej : j = m := Nat.eq_of_beq_eq_true e
    rw [lsum_delta_ge j _ z m (Nat.le_of_eq ej.symm)]
    rw [ej] at hA
    rw [ej, hA]
    show xor (xor (od (lsum a z m)) (z m && od (a m))) (od (a m) && xor (xor (eA A m) (od (lsum A z m))) (true && z m)) =
      xor (xor (xor (od (lsum a z m)) (od (a m) && od (lsum A z m))) false) (od (a m) && eA A m)
    cases z m <;> cases eA A m <;> cases od (lsum A z m) <;> cases od (a m) <;> cases od (lsum a z m) <;> rfl

/-- **X z lies on the hyperplane of the all-ones input.** -/
theorem on_H (A : Nat -> Nat) (m j : Nat) (hj : j < m + 1) (hA : od (A j) = true) (z : Nat -> Bool) :
    od (lsum A (X A m j z) (m + 1)) = eA A m := by
  rw [odX A A m j hj z, hA]
  cases z j <;> cases eA A m <;> cases od (lsum A z m) <;> cases od (A m) <;> rfl

theorem phi_one (A : Nat -> Nat) (m j : Nat) (hj : j < m + 1) (hA : od (A j) = true) (z : Nat -> Bool)
    (hall : forall i, i < m -> z i = true) : phi A m j z = true := by
  have eLA : lsum A z m = lsum A (fun _ => true) m := lsum_congr A z _ m hall
  have ee : eA A m = xor (od (lsum A (fun _ => true) m)) (od (A m)) := by
    show od (lsum A (fun _ => true) m + cond true (A m) 0) = _
    rw [od_add]; rfl
  unfold phi
  rw [ee, eLA]
  cases e : Nat.beq j m with
  | true =>
    have ej : j = m := Nat.eq_of_beq_eq_true e
    rw [ej] at hA
    rw [hA]
    cases z j <;> cases od (lsum A (fun _ => true) m) <;> rfl
  | false =>
    rw [hall j (le_ne_lt j m (Nat.le_of_lt_succ hj) (beq_symm j m e))]
    cases od (lsum A (fun _ => true) m) <;> cases od (A m) <;> rfl

/-- **The substituted AND on m+1 inputs is AND on the first m.** -/
theorem and_X (A : Nat -> Nat) (m j : Nat) (hj : j < m + 1) (hA : od (A j) = true) (z : Nat -> Bool) :
    andB (X A m j z) (m + 1) = andB z m := by
  cases hz : andB z m with
  | true =>
    have hall := and_all z m hz
    apply all_and
    intro i hi
    show cond (Nat.beq i j) (phi A m j z) (upd z m (z j) i) = true
    cases eij : Nat.beq i j with
    | true => exact phi_one A m j hj hA z hall
    | false =>
      show cond (Nat.beq i m) (z j) (z i) = true
      cases eim : Nat.beq i m with
      | true =>
        have eim' : i = m := Nat.eq_of_beq_eq_true eim
        rw [eim'] at eij
        exact hall j (le_ne_lt j m (Nat.le_of_lt_succ hj) eij)
      | false => exact hall i (le_ne_lt i m (Nat.le_of_lt_succ hi) (beq_symm i m eim))
  | false =>
    cases hx : andB (X A m j z) (m + 1) with
    | false => rfl
    | true =>
      have hallx := and_all _ _ hx
      have h1 : andB z m = true := all_and z m (fun i hi => by
        cases eij : Nat.beq i j with
        | true =>
          have ei : i = j := Nat.eq_of_beq_eq_true eij
          rw [ei] at hi
          have q := hallx m (Nat.lt_succ_self m)
          have e2 : X A m j z m = z j := by
            show cond (Nat.beq m j) (phi A m j z) (upd z m (z j) m) = z j
            rw [beq_symm j m (beq_lt j m hi)]
            show cond (Nat.beq m m) (z j) (z m) = z j
            rw [beq_self]; rfl
          rw [ei, <- e2]; exact q
        | false =>
          have q := hallx i (Nat.lt_succ_of_lt hi)
          have e2 : X A m j z i = z i := by
            show cond (Nat.beq i j) (phi A m j z) (upd z m (z j) i) = z i
            rw [eij]
            show cond (Nat.beq i m) (z j) (z i) = z i
            rw [beq_lt i m hi]; rfl
          rw [<- e2]; exact q)
      rw [hz] at h1; cases h1

theorem per2_eq (f : Nat -> Bool) (h : forall v, f (v + 2) = f v) (u w : Nat) (e : ev u = ev w) : f u = f w := by
  rw [Found.Pnp2614.per2_val f h u, Found.Pnp2614.per2_val f h w, e]

theorem ev_of_od (u w : Nat) (e : od u = od w) : ev u = ev w := by
  have e' : (!(ev u)) = !(ev w) := e
  cases h1 : ev u <;> cases h2 : ev w <;> rw [h1, h2] at e' <;> first | rfl | cases e'

def trG (A : Nat -> Nat) (m j : Nat) (g : Gate) : Gate :=
  (bv A m j g.1, fun v => g.2 (v + cond (od (g.1 j) && eA A m) 1 0))

theorem gate_X (A : Nat -> Nat) (m j : Nat) (hj : j < m + 1) (hA : od (A j) = true) (z : Nat -> Bool) (g : Gate)
    (hg : forall v, g.2 (v + 2) = g.2 v) : gval (m + 1) g (X A m j z) = gval m (trG A m j g) z := by
  show g.2 (lsum g.1 (X A m j z) (m + 1)) = g.2 (lsum (bv A m j g.1) z m + cond (od (g.1 j) && eA A m) 1 0)
  apply per2_eq g.2 hg
  apply ev_of_od
  rw [od_bv A g.1 m j hj hA z, od_add, od_cond]
  cases od (g.1 j) && eA A m <;> cases od (lsum (bv A m j g.1) z m) <;> rfl

theorem cnt_tr (A : Nat -> Nat) (m j : Nat) (hj : j < m + 1) (hA : od (A j) = true) (z : Nat -> Bool) :
    forall gs : List Gate, (forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v) ->
    cnt (m + 1) (X A m j z) gs = cnt m z (gs.map (trG A m j))
  | [], _ => rfl
  | g :: gs, h => by
    show cond (gval (m + 1) g (X A m j z)) 1 0 + cnt (m + 1) (X A m j z) gs =
      cond (gval m (trG A m j g) z) 1 0 + cnt m z (gs.map (trG A m j))
    rw [gate_X A m j hj hA z g (h g (List.Mem.head _)), cnt_tr A m j hj hA z gs (fun g' h' => h g' (List.Mem.tail _ h'))]

theorem len_map {a b : Type} (f : a -> b) : forall l : List a, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => by show (l.map f).length + 1 = l.length + 1; rw [len_map f l]

theorem per_map (A : Nat -> Nat) (m j : Nat) : forall gs : List Gate, (forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v) ->
    forall g, List.Mem g (gs.map (trG A m j)) -> forall v, g.2 (v + 2) = g.2 v
  | [], _, _, hg => by cases hg
  | g0 :: gs, h, g, hg => by
    cases hg with
    | head =>
      intro u
      show g0.2 (u + 2 + cond (od (g0.1 j) && eA A m) 1 0) = g0.2 (u + cond (od (g0.1 j) && eA A m) 1 0)
      rw [Nat.add_right_comm u 2]
      exact h g0 (List.Mem.head _) _
    | tail _ h2 => exact per_map A m j gs (fun g' h' => h g' (List.Mem.tail _ h')) g h2

theorem even_X (m c : Nat) (gs : List Gate) (hp2 : forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v)
    (j : Nat) (hj : j < m + 1) (hA : od (aS gs j) = true)
    (hC : forall x, Nat.beq (md 6 (c + cnt (m + 1) x gs)) 0 = andB x (m + 1)) (z : Nat -> Bool) :
    md 2 (c + cnt (m + 1) (X (aS gs) m j z) gs) = 0 := by
  have one := hC (fun _ => true)
  rw [Found.Pnp2617.andB_true] at one
  have e1 : ev (c + cnt (m + 1) (fun _ => true) gs) = true := by
    rw [<- Found.Pnp2617.md2_ev, Found.Pnp2582.m6_2 _ (Nat.eq_of_beq_eq_true one)]; rfl
  have eq : ev (lsum (aS gs) (X (aS gs) m j z) (m + 1)) = ev (lsum (aS gs) (fun _ => true) (m + 1)) :=
    ev_of_od _ _ (on_H (aS gs) m j hj hA z)
  have e2 : ev (c + cnt (m + 1) (X (aS gs) m j z) gs) = true := by
    rw [Found.Pnp2614.ev_add, Found.Pnp2614.ev_cnt2 _ _ gs hp2, eq, <- Found.Pnp2614.ev_cnt2 _ _ gs hp2,
      <- Found.Pnp2614.ev_add]
    exact e1
  rw [<- Found.Pnp2617.md2_ev] at e2
  exact Nat.eq_of_beq_eq_true e2

/-- **MOD_2 bottom gates with an odd summed coefficient: 2^m <= 1 + K + K^2 on m = n - 1 inputs.** -/
theorem w53b_odd (m c : Nat) (gs : List Gate) (hp2 : forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v)
    (j : Nat) (hj : j < m + 1) (hA : od (aS gs j) = true)
    (hC : forall x, Nat.beq (md 6 (c + cnt (m + 1) x gs)) 0 = andB x (m + 1)) :
    2 ^ m ≤ 1 + ((1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) +
      (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) * (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m)))))) := by
  have h := w53g_and m c (fun v => Nat.beq (md 3 v) 0) Found.Pnp2617.md3_per (gs.map (trG (aS gs) m j))
    (fun g hg v => by
      have hg2 := per_map (aS gs) m j gs hp2 g hg
      have e : v + 6 = ((v + 2) + 2) + 2 := rfl
      rw [e, hg2, hg2, hg2])
    (fun z => by
      show Nat.beq (md 3 (c + cnt m z (gs.map (trG (aS gs) m j)))) 0 = andB z m
      rw [<- cnt_tr (aS gs) m j hj hA z gs hp2,
        <- Found.Pnp2617.top_mod3 _ (even_X m c gs hp2 j hj hA hC z), hC, and_X (aS gs) m j hj hA z])
  rw [len_map] at h
  exact h

end Found.Pnp2620

#print axioms Found.Pnp2620.beq_self
#print axioms Found.Pnp2620.odX
#print axioms Found.Pnp2620.od_bv
#print axioms Found.Pnp2620.on_H
#print axioms Found.Pnp2620.phi_one
#print axioms Found.Pnp2620.and_X
#print axioms Found.Pnp2620.per2_eq
#print axioms Found.Pnp2620.ev_of_od
#print axioms Found.Pnp2620.gate_X
#print axioms Found.Pnp2620.cnt_tr
#print axioms Found.Pnp2620.len_map
#print axioms Found.Pnp2620.per_map
#print axioms Found.Pnp2620.even_X
#print axioms Found.Pnp2620.w53b_odd
