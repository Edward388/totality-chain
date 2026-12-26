/-
  T330 piece 2839. found/Pnp2839 -- W53s attack (b1b), step b1b-3a: one colour on a restriction gives an exponential
  bound in the free inputs.
  Fix the inputs m, ..., m + d - 1 to 1 (Pnp2704.ext). If the mod 3 colour cut3 (Pnp2832) holds at every extended input
  with a zero among the first m, then the restricted gate list (Pnp2704.rg, same number of gates, still period 6) has
  the mod 3 colour at every input with a zero on m inputs, so mono3_exp (Pnp2835) gives 2^m <= 1 + K + K^2 with
  K = 1 + 4t(1 + 2m + 4m^2) (mono3_restr); the same for mod 2 with m = 2^(a+1) (mono2_restr). With the swap
  invariance (Pnp2827) the m free inputs can be any m inputs. This is the reduction of attack (b1b) path (3): W53colR,
  one colour on a large 1-fixed restriction, forces exponentially many gates.
    * ext_one, cnt_ext_one, cut3_rg, cut2_rg, mono3_restr, mono2_restr.
  CIC dependence: none.
-/
import found.Pnp2838
import found.Pnp2704
namespace Found.Pnp2839
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per)

theorem ext_one (m i : Nat) : Found.Pnp2704.ext m (fun _ => true) i = true := by
  unfold Found.Pnp2704.ext
  cases Nat.blt i m <;> rfl

theorem cnt_ext_one (m d : Nat) (gs : List Gate) :
    cnt m (fun _ => true) (gs.map (Found.Pnp2704.rg m d)) = cnt (m + d) (fun _ => true) gs := by
  rw [← Found.Pnp2704.cnt_rg]
  exact Found.Pnp2678.cnt_congr (m + d) _ _ (fun k _ => ext_one m k) gs

theorem cut3_rg (m d : Nat) (gs : List Gate) (y : Nat -> Bool) :
    Found.Pnp2832.cut3 m (gs.map (Found.Pnp2704.rg m d)) y = Found.Pnp2832.cut3 (m + d) gs (Found.Pnp2704.ext m y) := by
  unfold Found.Pnp2832.cut3
  rw [cnt_ext_one, ← Found.Pnp2704.cnt_rg]

theorem cut2_rg (m d : Nat) (gs : List Gate) (y : Nat -> Bool) :
    Found.Pnp2832.cut2 m (gs.map (Found.Pnp2704.rg m d)) y = Found.Pnp2832.cut2 (m + d) gs (Found.Pnp2704.ext m y) := by
  unfold Found.Pnp2832.cut2
  rw [cnt_ext_one, ← Found.Pnp2704.cnt_rg]

/-- **Mod 3 colour on a restriction with m free inputs: exponential in m.** -/
theorem mono3_restr (m d : Nat) (gs : List Gate) (hp : Per gs)
    (h3 : forall y, LibAccDagAnd.andB y m = false -> Found.Pnp2832.cut3 (m + d) gs (Found.Pnp2704.ext m y) = true) :
    2 ^ m ≤ 1 + ((1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) +
      (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) * (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m)))))) := by
  have h := Found.Pnp2835.mono3_exp m (gs.map (Found.Pnp2704.rg m d)) (Found.Pnp2704.per_rg m d gs hp)
    (fun y hy => by rw [cut3_rg]; exact h3 y hy)
  rw [Found.Pnp2694.len_map'] at h
  exact h

/-- **Mod 2 colour on a restriction with m = 2^(a+1) free inputs: exponential in m.** -/
theorem mono2_restr (a r d : Nat) (hr : 2 ^ a = r + 2) (gs : List Gate) (hp : Per gs)
    (h2 : forall y, LibAccDagAnd.andB y (2 ^ (a + 1)) = false ->
      Found.Pnp2832.cut2 (2 ^ (a + 1) + d) gs (Found.Pnp2704.ext (2 ^ (a + 1)) y) = true) :
    4 ^ r ≤ 3 ^ r * (gs.length * (3 + 6 * 2 ^ (a + 1)) + 1) := by
  have h := Found.Pnp2837.mono2_exp a r hr (gs.map (Found.Pnp2704.rg (2 ^ (a + 1)) d)) (Found.Pnp2704.per_rg _ d gs hp)
    (fun y hy => by rw [cut2_rg]; exact h2 y hy)
  rw [Found.Pnp2694.len_map'] at h
  exact h

end Found.Pnp2839

#print axioms Found.Pnp2839.ext_one
#print axioms Found.Pnp2839.cnt_ext_one
#print axioms Found.Pnp2839.cut3_rg
#print axioms Found.Pnp2839.cut2_rg
#print axioms Found.Pnp2839.mono3_restr
#print axioms Found.Pnp2839.mono2_restr
