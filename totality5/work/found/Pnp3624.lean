/-
  T330 piece 3624. found/Pnp3624 -- H67 route (i), step 8f-8d (path P6, wrapping): the step bound as a power of the
  table log.
  The seedless decider runs within T aD Y + bD Y steps on a table of length T (Sn3576.decB_lin), where aD and bD
  (Pnp3574) are polynomials in the size bound Y; aDE and bDE are the same polynomials as expressions (pe_aDE, pe_bDE).
  Every polynomial expression is at most a power of n + 2 (pe_pow, from Owf17.poly_bound), and T a + b <= T X when
  a + b <= X and T >= 1 (lin_tot). So once Y is a polynomial in lg T, the decider is near-linear.
    * aDE, bDE, pe_aDE, pe_bDE, pe_pow, lin_tot.
  CIC dependence: none.
-/
import found.Pnp3574
import found.Pnp3513
import found.Owf17
import found.Pnp2549
import found.Pnp2670
import found.Owf12
namespace Found.Pnp3624
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp3513 (t3E cXE cAXE bXE)

def aDE : PE :=
  .add (.add (.add (.c 10) (.mul (.add .x (.c 1)) (.c 5))) (.mul .x (.add (.c 10) (.add bXE (.c 2))))) (.add (.c 10) (.add bXE (.c 2)))

def bDE : PE :=
  .add (.add (.add (.add (.add (.add (.add (.c 3) (.mul (.add .x (.c 1)) (.c 12)))
    (.add (.add (.mul (.c 10) .x) (.c 3)) (.add (.mul (.c 3) .x) (.c 1)))) cAXE) cAXE)
    (.add (.mul .x (.add (.add (.add (.c 3) (.c 1)) cAXE) (.c 2))) (.c 1))) cAXE)
    (.add (.add (.add (.c 1) (.c 1)) (.add (.mul (.c 1) (.add (.add (.add (.c 3) (.c 1)) cAXE) (.c 2))) (.c 1)))
      (.add (.mul (.c 3) (.c 1)) (.c 1)))

theorem pe_aDE (Y : Nat) : pe aDE Y = Found.Pnp3574.aD Y := rfl
theorem pe_bDE (Y : Nat) : pe bDE Y = Found.Pnp3574.bD Y := rfl

/-- **every polynomial expression is at most a power of n + 2.** -/
theorem pe_pow (e : PE) : Exists fun c => forall n, pe e n <= (n + 2) ^ c :=
  match Found.Owf17.poly_bound e with
  | ⟨c0, d, h⟩ => ⟨c0 + d, fun n => by
    have h1 : c0 <= (n + 2) ^ c0 :=
      Nat.le_trans (Nat.le_of_lt (Found.Pnp2549.lt_pow2 c0)) (Found.Pnp2670.pow_mono 2 (n + 2) (Nat.le_add_left 2 n) c0)
    have h2 : (n + 1) ^ d <= (n + 2) ^ d := Found.Pnp2670.pow_mono (n + 1) (n + 2) (Nat.le_succ _) d
    rw [Found.Owf12.pow_add' (n + 2) c0 d]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (h n) (Nat.mul_le_mul h1 h2))⟩

/-- **a table-linear bound.** -/
theorem lin_tot (T a b X : Nat) (hT : 1 <= T) (h : a + b <= X) : T * a + b <= T * X := by
  have e : T * (a + b) = T * a + T * b := Nat.left_distrib T a b
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left T h)
  rw [e]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left b hT) _

end Found.Pnp3624

#print axioms Found.Pnp3624.pe_aDE
#print axioms Found.Pnp3624.pe_bDE
#print axioms Found.Pnp3624.pe_pow
#print axioms Found.Pnp3624.lin_tot
