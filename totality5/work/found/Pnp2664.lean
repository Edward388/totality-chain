/-
  T330 piece 2664. found/Pnp2664 -- W53s attack (s2), step s2a: with every gate's form fixed mod 3, the parity of the
  count is affine.
  A period-6 gate F evaluated at v with v = b mod 3 only sees v mod 2: F v is F (ev b) or F (od b), the even and odd
  residues mod 6 that are b mod 3, so [F v] = [F (ev b)] + [F (ev b) xor F (od b)] v mod 2 (gate_par3). On a set of
  inputs where every gate's linear form has a fixed residue rb g mod 3 (a mod-3 cell), the count of true gates is, mod 2,
  the affine form e0r + sum_j bcor_j x_j (cnt_par3). This extends Pnp2657 (period-2 gates) to all period-6 gates inside
  one cell; the cells are the next step (their number and the AND restricted to a cell).
    * md_of6, gate_par3, cnt_par3.
  CIC dependence: none.
-/
import found.Pnp2663
namespace Found.Pnp2664
set_option autoImplicit false
open LibMod (md dv)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2657 (lsum_add lsum_mul)

/-- The even residue mod 6 that is b mod 3. -/
def ev (b : Nat) : Nat := cond (Nat.beq b 0) 0 (cond (Nat.beq b 1) 4 2)
/-- The odd residue mod 6 that is b mod 3. -/
def od (b : Nat) : Nat := cond (Nat.beq b 0) 3 (cond (Nat.beq b 1) 1 5)

theorem md_of6 (k : Nat) (hk : 0 < k) (q : Nat) (hq : 6 = k * q) (v : Nat) : md k v = md k (md 6 v) := by
  have hs : v = md 6 v + 6 * dv 6 v := by rw [Nat.add_comm]; exact LibMod.spec 6 v
  have h2 : v = md 6 v + k * (q * dv 6 v) := by rw [<- Found.Owf10.mul_assoc', <- hq]; exact hs
  calc md k v = md k (md 6 v + k * (q * dv 6 v)) := congrArg (md k) h2
    _ = md k (md 6 v) := LibMod.md_add_mul hk _ _

/-- **One period-6 gate, inside a residue class mod 3, mod 2.** -/
theorem gate_par3 (F : Nat -> Bool) (hp : forall v, F (v + 6) = F v) (v : Nat) :
    md 2 (cond (F v) 1 0) =
      md 2 (cond (F (ev (md 3 v))) 1 0 + cond (xor (F (ev (md 3 v))) (F (od (md 3 v)))) 1 0 * v) := by
  have p2 : 0 < 2 := Nat.succ_pos 1
  rw [Found.Pnp2661.per_md 6 F hp v, <- LibMod.md_add_r p2, <- LibMod.md_mul_r p2,
    md_of6 2 p2 3 rfl v, md_of6 3 (Nat.succ_pos 2) 2 rfl v]
  rcases Found.Pnp2659.lt6 _ (LibMod.md_lt (Nat.succ_pos 5) v) with r | r | r | r | r | r
  · rw [r, show ev (md 3 0) = 0 from rfl, show od (md 3 0) = 3 from rfl]
    cases F 0 <;> cases F 3 <;> rfl
  · rw [r, show ev (md 3 1) = 4 from rfl, show od (md 3 1) = 1 from rfl]
    cases F 4 <;> cases F 1 <;> rfl
  · rw [r, show ev (md 3 2) = 2 from rfl, show od (md 3 2) = 5 from rfl]
    cases F 2 <;> cases F 5 <;> rfl
  · rw [r, show ev (md 3 3) = 0 from rfl, show od (md 3 3) = 3 from rfl]
    cases F 0 <;> cases F 3 <;> rfl
  · rw [r, show ev (md 3 4) = 4 from rfl, show od (md 3 4) = 1 from rfl]
    cases F 4 <;> cases F 1 <;> rfl
  · rw [r, show ev (md 3 5) = 2 from rfl, show od (md 3 5) = 5 from rfl]
    cases F 2 <;> cases F 5 <;> rfl

def e0r (rb : Gate -> Nat) : List Gate -> Nat
  | [] => 0
  | g :: gs => cond (g.2 (ev (rb g))) 1 0 + e0r rb gs

def bcor (rb : Gate -> Nat) : List Gate -> Nat -> Nat
  | [], _ => 0
  | g :: gs, j => cond (xor (g.2 (ev (rb g))) (g.2 (od (rb g)))) 1 0 * g.1 j + bcor rb gs j

/-- **Inside a mod-3 cell the parity of the count is affine.** -/
theorem cnt_par3 (n : Nat) (x : Nat -> Bool) (rb : Gate -> Nat) : forall gs : List Gate,
    (forall g, List.Mem g gs -> (forall v, g.2 (v + 6) = g.2 v) /\ md 3 (lsum g.1 x n) = rb g) ->
    md 2 (Found.Pnp2589.cnt n x gs) = md 2 (e0r rb gs + lsum (bcor rb gs) x n)
  | [], _ => by
    show md 2 0 = md 2 (0 + lsum (fun _ => 0) x n)
    have z : forall m, lsum (fun _ => 0) x m = 0 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => show lsum _ x m + cond (x m) 0 0 = 0; rw [ih]; cases x m <;> rfl
    rw [z]
  | g :: gs, hp => by
    have p2 : 0 < 2 := Nat.succ_pos 1
    have hg := hp g (.head _)
    show md 2 (cond (g.2 (lsum g.1 x n)) 1 0 + Found.Pnp2589.cnt n x gs) =
      md 2 (cond (g.2 (ev (rb g))) 1 0 + e0r rb gs +
        lsum (fun j => cond (xor (g.2 (ev (rb g))) (g.2 (od (rb g)))) 1 0 * g.1 j + bcor rb gs j) x n)
    rw [LibMod.md_add p2, gate_par3 g.2 hg.1, hg.2, cnt_par3 n x rb gs (fun h hh => hp h (.tail _ hh)),
      <- LibMod.md_add p2, lsum_add, lsum_mul]
    have e : cond (g.2 (ev (rb g))) 1 0 + cond (xor (g.2 (ev (rb g))) (g.2 (od (rb g)))) 1 0 * lsum g.1 x n +
        (e0r rb gs + lsum (bcor rb gs) x n) =
        cond (g.2 (ev (rb g))) 1 0 + e0r rb gs +
          (cond (xor (g.2 (ev (rb g))) (g.2 (od (rb g)))) 1 0 * lsum g.1 x n + lsum (bcor rb gs) x n) := by lib_nat
    rw [e]

end Found.Pnp2664

#print axioms Found.Pnp2664.md_of6
#print axioms Found.Pnp2664.gate_par3
#print axioms Found.Pnp2664.cnt_par3
