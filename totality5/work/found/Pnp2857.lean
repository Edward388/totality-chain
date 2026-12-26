/-
  T330 piece 2857. found/Pnp2857 -- H67 path (i), piece K6f-24e-1: polynomial envelopes.
  Every polynomial expression is bounded by a power of n + 2: for each PE e there is c with pe e n <= (n+2)^c for
  all n (pe_poly). Together with composition (Pnp3.pe_comp) this bounds every size term of the decider that does
  not involve the table length. Also the product rule for powers (pw_add2) and the facts 1 <= (n+2)^a, k <= (n+2)^k.
    * pw_add2, one_le_pw, k_le_pw, pe_poly, poly_comp.
  CIC dependence: none.
-/
import found.Pnp3
import found.Owf10
namespace Found.Pnp2857
set_option autoImplicit false
open Found.Pnp3 (PE pe comp pe_comp)

theorem pw_add2 (x a : Nat) : forall b, x ^ (a + b) = x ^ a * x ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show x ^ (a + b) * x = x ^ a * (x ^ b * x)
    rw [pw_add2 x a b, Found.Owf10.mul_assoc']

theorem one_le_pw (n : Nat) : forall a, 1 ≤ (n + 2) ^ a
  | 0 => Nat.le_refl 1
  | a + 1 => by
    show 1 ≤ (n + 2) ^ a * (n + 2)
    exact Nat.mul_le_mul (one_le_pw n a) (Nat.le_add_left 1 (n + 1))

theorem k_le_pw (n : Nat) : forall k, k ≤ (n + 2) ^ k
  | 0 => Nat.zero_le _
  | k + 1 => by
    show k + 1 ≤ (n + 2) ^ k * (n + 2)
    have h1 : k + 1 ≤ (n + 2) ^ k + (n + 2) ^ k := Nat.add_le_add (k_le_pw n k) (one_le_pw n k)
    have h2 : (n + 2) ^ k + (n + 2) ^ k ≤ (n + 2) ^ k * (n + 2) := by
      rw [<- Nat.mul_two]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left 2 n)
    exact Nat.le_trans h1 h2

/-- **Polynomial envelopes: pe e n <= (n+2)^c.** -/
theorem pe_poly : forall e : PE, Exists fun c : Nat => forall n, pe e n ≤ (n + 2) ^ c
  | .x => ⟨1, fun n => by
      show n ≤ (n + 2) ^ 0 * (n + 2)
      rw [Nat.pow_zero, Nat.one_mul]
      exact Nat.le_add_right n 2⟩
  | .c k => ⟨k, fun n => k_le_pw n k⟩
  | .add a b => by
    obtain ⟨ca, ha⟩ := pe_poly a
    obtain ⟨cb, hb⟩ := pe_poly b
    refine ⟨ca + cb + 1, fun n => ?_⟩
    show pe a n + pe b n ≤ (n + 2) ^ (ca + cb) * (n + 2)
    have h1 : pe a n ≤ (n + 2) ^ (ca + cb) :=
      Nat.le_trans (ha n) (Nat.pow_le_pow_right (Nat.succ_pos (n + 1)) (Nat.le_add_right ca cb))
    have h2 : pe b n ≤ (n + 2) ^ (ca + cb) :=
      Nat.le_trans (hb n) (Nat.pow_le_pow_right (Nat.succ_pos (n + 1)) (Nat.le_add_left cb ca))
    have h3 : (n + 2) ^ (ca + cb) + (n + 2) ^ (ca + cb) ≤ (n + 2) ^ (ca + cb) * (n + 2) := by
      rw [<- Nat.mul_two]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left 2 n)
    exact Nat.le_trans (Nat.add_le_add h1 h2) h3
  | .mul a b => by
    obtain ⟨ca, ha⟩ := pe_poly a
    obtain ⟨cb, hb⟩ := pe_poly b
    refine ⟨ca + cb, fun n => ?_⟩
    show pe a n * pe b n ≤ (n + 2) ^ (ca + cb)
    rw [pw_add2]
    exact Nat.mul_le_mul (ha n) (hb n)

/-- **Composition keeps polynomial envelopes.** -/
theorem poly_comp (e f : PE) : Exists fun c : Nat => forall n, pe e (pe f n) ≤ (n + 2) ^ c := by
  obtain ⟨c, h⟩ := pe_poly (comp e f)
  exact ⟨c, fun n => by rw [<- pe_comp]; exact h n⟩

end Found.Pnp2857

#print axioms Found.Pnp2857.pw_add2
#print axioms Found.Pnp2857.one_le_pw
#print axioms Found.Pnp2857.k_le_pw
#print axioms Found.Pnp2857.pe_poly
#print axioms Found.Pnp2857.poly_comp
