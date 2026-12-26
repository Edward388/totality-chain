/-
  T330 piece 2715. found/Pnp2715 -- W53s: symmetric gates never separate AND.
  A gate is symmetric on n inputs when all its coefficients g.1 i, i < n, are equal. For a period-6 list of symmetric
  gates and n >= 6, the input z6 with zeros exactly at 0..5 has every linear sum shifted by 6 c from the all-ones
  input (lsum_z6), so every gate has the same value there (gval_sym), the on-counts agree (cnt_sym), and the
  witness of Pnp2701.W53cnt exists for any number of gates (sym_witness). So a lower bound for W53s must use gates
  with different coefficients, as the IKK construction (Pnp2608) does.
    * z6, lsum_z0, lsum_one, lsum_z6, per_mul, gval_sym, cnt_sym, sym_witness.
  CIC dependence: none.
-/
import found.Pnp2701
namespace Found.Pnp2715
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per)

/-- Zeros exactly at 0 .. 5. -/
def z6 (i : Nat) : Bool := Nat.ble 6 i

theorem z6_lt (i : Nat) (h : i < 6) : z6 i = false := by
  cases e : Nat.ble 6 i with
  | false => exact e
  | true => exact absurd (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true e)) (Nat.lt_irrefl i)

theorem lsum_z0 (a : Nat -> Nat) : forall m, m ≤ 6 -> lsum a z6 m = 0
  | 0, _ => rfl
  | m + 1, h => by
    show lsum a z6 m + cond (z6 m) (a m) 0 = 0
    rw [lsum_z0 a m (Nat.le_of_succ_le h), z6_lt m h]
    rfl

theorem lsum_one (a : Nat -> Nat) (c : Nat) : forall m, (forall i, i < m -> a i = c) -> lsum a (fun _ => true) m = m * c
  | 0, _ => (Nat.zero_mul c).symm
  | m + 1, h => by
    show lsum a (fun _ => true) m + a m = (m + 1) * c
    rw [lsum_one a c m (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]
    lib_nat

theorem lsum_z6 (a : Nat -> Nat) (c : Nat) : forall d, (forall i, i < 6 + d -> a i = c) ->
    lsum a z6 (6 + d) + 6 * c = lsum a (fun _ => true) (6 + d)
  | 0, h => by
    rw [lsum_z0 a 6 (Nat.le_refl 6), lsum_one a c 6 h, Nat.zero_add]
  | d + 1, h => by
    show lsum a z6 (6 + d) + cond (z6 (6 + d)) (a (6 + d)) 0 + 6 * c =
      lsum a (fun _ => true) (6 + d) + a (6 + d)
    have hz : z6 (6 + d) = true := Nat.ble_eq_true_of_le (Nat.le_add_right 6 d)
    rw [hz, <- lsum_z6 a c d (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    show lsum a z6 (6 + d) + a (6 + d) + 6 * c = lsum a z6 (6 + d) + 6 * c + a (6 + d)
    generalize lsum a z6 (6 + d) = A
    generalize a (6 + d) = B
    lib_nat

theorem per_mul (h : Nat -> Bool) (hp : forall v, h (v + 6) = h v) : forall c v, h (v + 6 * c) = h v
  | 0, v => rfl
  | c + 1, v => by
    have e : v + 6 * (c + 1) = (v + 6 * c) + 6 := by lib_nat
    rw [e, hp, per_mul h hp c v]

theorem gval_sym (d : Nat) (g : Gate) (hp : forall v, g.2 (v + 6) = g.2 v) (hs : forall i, i < 6 + d -> g.1 i = g.1 0) :
    gval (6 + d) g z6 = gval (6 + d) g (fun _ => true) := by
  show g.2 (lsum g.1 z6 (6 + d)) = g.2 (lsum g.1 (fun _ => true) (6 + d))
  rw [<- lsum_z6 g.1 (g.1 0) d hs, per_mul g.2 hp]

theorem cnt_sym (d : Nat) : forall gs : List Gate, Per gs -> (forall g, List.Mem g gs -> forall i, i < 6 + d -> g.1 i = g.1 0) ->
    cnt (6 + d) z6 gs = cnt (6 + d) (fun _ => true) gs
  | [], _, _ => rfl
  | g :: gs, hp, hs => by
    show cond (gval (6 + d) g z6) 1 0 + cnt (6 + d) z6 gs = cond (gval (6 + d) g (fun _ => true)) 1 0 + cnt (6 + d) (fun _ => true) gs
    rw [gval_sym d g (hp g (.head _)) (hs g (.head _)),
      cnt_sym d gs (fun g' hg' => hp g' (.tail _ hg')) (fun g' hg' => hs g' (.tail _ hg'))]

/-- **Symmetric gates give the W53cnt witness, for any number of gates.** -/
theorem sym_witness (n : Nat) (hn : 6 ≤ n) (gs : List Gate) (hp : Per gs)
    (hs : forall g, List.Mem g gs -> forall i, i < n -> g.1 i = g.1 0) :
    Exists fun x : Nat -> Bool => Exists fun i => i < n /\ x i = false /\
      md 2 (cnt n x gs) = md 2 (cnt n (fun _ => true) gs) /\ md 3 (cnt n x gs) = md 3 (cnt n (fun _ => true) gs) := by
  obtain ⟨d, hd⟩ := Nat.le.dest hn
  subst hd
  have e := cnt_sym d gs hp hs
  exact ⟨z6, 0, Nat.lt_of_lt_of_le (Nat.succ_pos 5) hn, rfl, by rw [e], by rw [e]⟩

end Found.Pnp2715

#print axioms Found.Pnp2715.z6_lt
#print axioms Found.Pnp2715.lsum_z0
#print axioms Found.Pnp2715.lsum_one
#print axioms Found.Pnp2715.lsum_z6
#print axioms Found.Pnp2715.per_mul
#print axioms Found.Pnp2715.gval_sym
#print axioms Found.Pnp2715.cnt_sym
#print axioms Found.Pnp2715.sym_witness
