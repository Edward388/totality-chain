/-
  T330 piece 2657. found/Pnp2657 -- W53s attack (r), step r1: with period-2 gates the parity of the count is affine.
  For a gate F of period 2, [F v] = [F 0] + [F 0 xor F 1] v mod 2 (gate_par). Summing over the gates, the count of true
  gates of a circuit whose gates all have period 2 is, mod 2, an affine form of the input: e0s gs + sum_j bco gs j x_j
  (cnt_par). So a top MOD_6 with accepting set {0} splits into one F_2-affine condition and one condition mod 3; the
  affine one is made constant by identifying pairs of variables (next step), leaving a MOD_3 top (Pnp2589).
    * per2, gate_par, e0s, bco, lsum_add, lsum_mul, cnt_par.
  CIC dependence: none.
-/
import found.Pnp2656
namespace Found.Pnp2657
set_option autoImplicit false
open LibMod (md dv)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)

theorem per_mul (F : Nat -> Bool) (hp : forall v, F (v + 2) = F v) (r : Nat) : forall q, F (r + 2 * q) = F r
  | 0 => rfl
  | q + 1 => by
    have e : r + 2 * (q + 1) = r + 2 * q + 2 := by lib_nat
    rw [e, hp, per_mul F hp r q]

theorem per2 (F : Nat -> Bool) (hp : forall v, F (v + 2) = F v) (v : Nat) : F v = F (md 2 v) := by
  have hs := LibMod.spec 2 v
  have e : v = md 2 v + 2 * dv 2 v := by rw [Nat.add_comm]; exact hs
  rw [e, per_mul F hp]
  rw [<- e]

/-- **One gate of period 2, mod 2.** -/
theorem gate_par (F : Nat -> Bool) (hp : forall v, F (v + 2) = F v) (v : Nat) :
    md 2 (cond (F v) 1 0) = md 2 (cond (F 0) 1 0 + cond (xor (F 0) (F 1)) 1 0 * v) := by
  have p2 : 0 < 2 := Nat.succ_pos 1
  rw [per2 F hp v, <- LibMod.md_add_r p2, <- LibMod.md_mul_r p2]
  cases Found.Pnp2656.lt2 _ (LibMod.md_lt p2 v) with
  | inl h => rw [h]; cases F 0 <;> cases F 1 <;> rfl
  | inr h => rw [h]; cases F 0 <;> cases F 1 <;> rfl

def e0s : List Gate -> Nat
  | [] => 0
  | g :: gs => cond (g.2 0) 1 0 + e0s gs

def bco : List Gate -> Nat -> Nat
  | [], _ => 0
  | g :: gs, j => cond (xor (g.2 0) (g.2 1)) 1 0 * g.1 j + bco gs j

theorem lsum_add (a b : Nat -> Nat) (x : Nat -> Bool) : forall n, lsum (fun j => a j + b j) x n = lsum a x n + lsum b x n
  | 0 => rfl
  | n + 1 => by
    show lsum (fun j => a j + b j) x n + cond (x n) (a n + b n) 0 = lsum a x n + cond (x n) (a n) 0 + (lsum b x n + cond (x n) (b n) 0)
    rw [lsum_add a b x n]
    cases x n
    · show lsum a x n + lsum b x n + 0 = lsum a x n + 0 + (lsum b x n + 0)
      rfl
    · show lsum a x n + lsum b x n + (a n + b n) = lsum a x n + a n + (lsum b x n + b n)
      lib_nat

theorem lsum_mul (k : Nat) (a : Nat -> Nat) (x : Nat -> Bool) : forall n, lsum (fun j => k * a j) x n = k * lsum a x n
  | 0 => (Nat.mul_zero k).symm
  | n + 1 => by
    show lsum (fun j => k * a j) x n + cond (x n) (k * a n) 0 = k * (lsum a x n + cond (x n) (a n) 0)
    rw [lsum_mul k a x n]
    cases x n
    · show k * lsum a x n + 0 = k * (lsum a x n + 0)
      rfl
    · show k * lsum a x n + k * a n = k * (lsum a x n + a n)
      rw [Nat.mul_add]

/-- **The parity of the count is affine in x.** -/
theorem cnt_par (n : Nat) (x : Nat -> Bool) : forall gs : List Gate, (forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v) ->
    md 2 (Found.Pnp2589.cnt n x gs) = md 2 (e0s gs + lsum (bco gs) x n)
  | [], _ => by
    show md 2 0 = md 2 (0 + lsum (fun _ => 0) x n)
    have z : forall m, lsum (fun _ => 0) x m = 0 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => show lsum _ x m + cond (x m) 0 0 = 0; rw [ih]; cases x m <;> rfl
    rw [z]
  | g :: gs, hp => by
    have p2 : 0 < 2 := Nat.succ_pos 1
    show md 2 (cond (g.2 (lsum g.1 x n)) 1 0 + Found.Pnp2589.cnt n x gs) =
      md 2 (cond (g.2 0) 1 0 + e0s gs + lsum (fun j => cond (xor (g.2 0) (g.2 1)) 1 0 * g.1 j + bco gs j) x n)
    rw [LibMod.md_add p2, gate_par g.2 (hp g (.head _)), cnt_par n x gs (fun h hh => hp h (.tail _ hh)),
      <- LibMod.md_add p2, lsum_add, lsum_mul]
    have e : cond (g.2 0) 1 0 + cond (xor (g.2 0) (g.2 1)) 1 0 * lsum g.1 x n + (e0s gs + lsum (bco gs) x n) =
        cond (g.2 0) 1 0 + e0s gs + (cond (xor (g.2 0) (g.2 1)) 1 0 * lsum g.1 x n + lsum (bco gs) x n) := by lib_nat
    rw [e]

end Found.Pnp2657

#print axioms Found.Pnp2657.per_mul
#print axioms Found.Pnp2657.per2
#print axioms Found.Pnp2657.gate_par
#print axioms Found.Pnp2657.lsum_add
#print axioms Found.Pnp2657.lsum_mul
#print axioms Found.Pnp2657.cnt_par
