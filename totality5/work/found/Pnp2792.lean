/-
  T330 piece 2792. found/Pnp2792 -- W53s attack (b5), step b5-4: coefficients can be taken mod 6.
  A period-6 gate only sees its linear form mod 6, and the linear form with every coefficient reduced mod 6 agrees
  with the original mod 6 (lsum_norm). So the normalized gate nrm g has the same value at every input (gval_norm),
  the counts agree (cnt_norm), and separation, periodicity and the count-preserving witnesses carry over both ways
  (sep_norm, per_norm). After normalizing, a gate whose coefficients on a block are all 0 mod 6 is dead there in the
  exact sense of deadB (Pnp2772), so the block lemmas cntW_block / cntW_fan apply to "touches the block mod 6".
    * nrm, lsum_norm, gval_norm, cnt_norm, sep_norm, per_norm, dead_norm.
  CIC dependence: none.
-/
import found.Pnp2790
namespace Found.Pnp2792
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per Sep)

def nrm (g : Gate) : Gate := (fun i => md 6 (g.1 i), g.2)

theorem lsum_norm (a : Nat -> Nat) (x : Nat -> Bool) : forall n, md 6 (lsum (fun i => md 6 (a i)) x n) = md 6 (lsum a x n)
  | 0 => rfl
  | n + 1 => by
    show md 6 (lsum (fun i => md 6 (a i)) x n + cond (x n) (md 6 (a n)) 0) = md 6 (lsum a x n + cond (x n) (a n) 0)
    rw [LibMod.md_add (hn := Found.Pnp2678.six_pos), lsum_norm a x n,
      LibMod.md_add (hn := Found.Pnp2678.six_pos) (lsum a x n)]
    cases x n with
    | false => rfl
    | true =>
      show md 6 (md 6 (lsum a x n) + md 6 (md 6 (a n))) = md 6 (md 6 (lsum a x n) + md 6 (a n))
      rw [LibMod.md_md (hn := Found.Pnp2678.six_pos)]

theorem gval_norm (n : Nat) (g : Gate) (hp : forall v, g.2 (v + 6) = g.2 v) (x : Nat -> Bool) :
    (nrm g).2 (lsum (nrm g).1 x n) = g.2 (lsum g.1 x n) := by
  show g.2 (lsum (fun i => md 6 (g.1 i)) x n) = g.2 (lsum g.1 x n)
  rw [Found.Pnp2661.per_md 6 g.2 hp (lsum (fun i => md 6 (g.1 i)) x n), lsum_norm, <- Found.Pnp2661.per_md 6 g.2 hp]

theorem cnt_norm (n : Nat) (x : Nat -> Bool) : forall gs : List Gate, Per gs -> cnt n x (gs.map nrm) = cnt n x gs
  | [], _ => rfl
  | g :: gs, hp => by
    show cond ((nrm g).2 (lsum (nrm g).1 x n)) 1 0 + cnt n x (gs.map nrm) = cond (g.2 (lsum g.1 x n)) 1 0 + cnt n x gs
    rw [gval_norm n g (hp g (.head _)) x, cnt_norm n x gs (fun g' h => hp g' (.tail _ h))]

theorem per_norm : forall gs : List Gate, Per gs -> Per (gs.map nrm)
  | [], _ => fun _ h => nomatch h
  | g :: gs, hp => fun g' hg' => by
    cases hg' with
    | head => exact hp g (.head _)
    | tail _ h => exact per_norm gs (fun g'' h'' => hp g'' (.tail _ h'')) g' h

/-- **Separation does not see the coefficients beyond mod 6.** -/
theorem sep_norm (n : Nat) (gs : List Gate) (hp : Per gs) : Sep n (gs.map nrm) <-> Sep n gs :=
  ⟨fun h x y hx hy he => h x y hx hy (by rw [cnt_norm n x gs hp, cnt_norm n y gs hp]; exact he),
   fun h x y hx hy he => h x y hx hy (by rw [<- cnt_norm n x gs hp, <- cnt_norm n y gs hp]; exact he)⟩

/-- **Normalized gates are dead where all coefficients vanish mod 6.** -/
theorem dead_norm (a : Nat -> Nat) : forall n, (forall i, i < n -> md 6 (a i) = 0) -> Found.Pnp2772.deadB (fun i => md 6 (a i)) n = true
  | 0, _ => rfl
  | n + 1, h => by
    show (Found.Pnp2772.deadB (fun i => md 6 (a i)) n && Nat.beq (md 6 (a n)) 0) = true
    rw [dead_norm a n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    rfl

end Found.Pnp2792

#print axioms Found.Pnp2792.lsum_norm
#print axioms Found.Pnp2792.gval_norm
#print axioms Found.Pnp2792.cnt_norm
#print axioms Found.Pnp2792.per_norm
#print axioms Found.Pnp2792.sep_norm
#print axioms Found.Pnp2792.dead_norm
