/-
  T330 piece 536. found/Pnp536 -- concrete parameters satisfy the conditions along the calls
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; each level keeps
  floor(n / c) stars and fixes the rest).

  With L n = dv c n (Pnp535) and D n = n - L n, L n + D n = n (ld_sum). If
  32 (Mb + 1) k + 1 <= c and c <= n, the conditions of Pnp533.Cnd hold at n for every leaf bound
  M <= Mb (cnd_of). Bnd t n M Mb states that the leaf bounds along the calls stay below Mb; with it,
  c^(t+1) <= n gives the conditions at all calls (gd_of).
    * Dc, add_sub_le, dv_le_n, ld_sum, a7, fac2, cnd_of, Bnd, pow_step, one_le_pow', c_le_pow, gd_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp535
import lib.Semi

namespace Found.Pnp536

open Found.Pnp501 (nb)
open Found.Pnp533 (Cnd Gd)
open Found.Pnp535 (dv dv_le dv_ge)

/-- The fixed variables of a level. -/
def Dc (c n : Nat) : Nat := n - dv c n

theorem add_sub_le : forall (a n : Nat), a <= n -> a + (n - a) = n
  | 0, n, _ => Nat.zero_add n
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, m + 1, h => by
    rw [Found.Pnp520.succ_sub' m a, Nat.add_right_comm, add_sub_le a m (Nat.le_of_succ_le_succ h)]

theorem dv_le_n (c : Nat) (hc : 1 <= c) (n : Nat) : dv c n <= n :=
  Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hc)) (dv_le c hc n)

theorem ld_sum (c : Nat) (hc : 1 <= c) (n : Nat) : dv c n + Dc c n = n :=
  add_sub_le (dv c n) n (dv_le_n c hc n)

theorem a7 (M k l : Nat) : (32 * (M + 1) * k + 1) * l = l + 2 * (16 * (M + 1) * k * l) := by lib_nat

theorem fac2 (M Mb k : Nat) (h : M <= Mb) : 32 * (M + 1) * k + 1 <= 32 * (Mb + 1) * k + 1 :=
  Nat.succ_le_succ (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 32 (Nat.succ_le_succ h)))

theorem cnd_of (c k M Mb n : Nat) (hk : 1 <= k) (hc : 32 * (Mb + 1) * k + 1 <= c) (hM : M <= Mb)
    (hn : c <= n) : Cnd k (dv c) (Dc c) n M := by
  have hc1 : 1 <= c := Nat.le_trans (Nat.le_add_left 1 _) hc
  have hs := ld_sum c hc1 n
  have h1 : 1 <= dv c n := dv_ge c hc1 n 1 (by rw [Nat.mul_one]; exact hn)
  refine ⟨hs, ?_, ?_⟩
  · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_left 1 15) hk) h1
  · have hcl : (32 * (M + 1) * k + 1) * dv c n <= n :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (fac2 M Mb k hM) hc)) (dv_le c hc1 n)
    rw [a7] at hcl
    have h3 : dv c n + 2 * (16 * (M + 1) * k * dv c n) <= dv c n + Dc c n := by
      rw [hs]; exact hcl
    exact Found.Owf3.add_cancel_le _ _ _ h3

/-- The leaf bounds along the calls stay below Mb. -/
def Bnd (c k Mb : Nat) : Nat -> Nat -> Nat -> Prop
  | 0, _, M => M <= Mb
  | t + 1, n, M => M <= Mb /\ Bnd c k Mb t (dv c n) (nb M (dv c n) k)

theorem pow_step (c t n : Nat) (hc : 1 <= c) (h : c ^ (t + 1) <= n) : c ^ t <= dv c n :=
  dv_ge c hc n (c ^ t) (by rw [Nat.mul_comm]; exact h)

theorem one_le_pow' (c : Nat) (hc : 1 <= c) : forall t : Nat, 1 <= c ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => Nat.le_trans (one_le_pow' c hc t) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left _ hc))

theorem c_le_pow (c : Nat) (hc : 1 <= c) (t : Nat) : c <= c ^ (t + 1) :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul c).symm) (Nat.mul_le_mul_right c (one_le_pow' c hc t))

/-- The conditions hold at all calls. -/
theorem gd_of (c k Mb : Nat) (hk : 1 <= k) (hc : 32 * (Mb + 1) * k + 1 <= c) :
    forall (t n M : Nat), c ^ (t + 1) <= n -> Bnd c k Mb t n M -> Gd k (dv c) (Dc c) t n M
  | 0, n, M, hn, hb => cnd_of c k M Mb n hk hc hb (Nat.le_trans (c_le_pow c (Nat.le_trans (Nat.le_add_left 1 _) hc) 0) hn)
  | t + 1, n, M, hn, hb => by
    have hc1 : 1 <= c := Nat.le_trans (Nat.le_add_left 1 _) hc
    exact ⟨cnd_of c k M Mb n hk hc hb.1 (Nat.le_trans (c_le_pow c hc1 (t + 1)) hn),
      gd_of c k Mb hk hc t (dv c n) (nb M (dv c n) k) (pow_step c (t + 1) n hc1 hn) hb.2⟩

end Found.Pnp536

#print axioms Found.Pnp536.add_sub_le
#print axioms Found.Pnp536.dv_le_n
#print axioms Found.Pnp536.ld_sum
#print axioms Found.Pnp536.a7
#print axioms Found.Pnp536.fac2
#print axioms Found.Pnp536.cnd_of
#print axioms Found.Pnp536.pow_step
#print axioms Found.Pnp536.one_le_pow'
#print axioms Found.Pnp536.c_le_pow
#print axioms Found.Pnp536.gd_of
