/-
  hodge/FamMod.lean — T41 cycle 1147 (goal G749b, step 1): the Chinese-remainder split of a residue mod 14p.
    mod_split   r < 14, 0 < p  ⇒  (r + 14·X) % (14·p) = r + 14·(X % p)
    coset_sum   for a unit-type multiplier: Σ_{k<p} (r + 14·((a + t·k) % p)) = p·r + 14·Σ_{i<p} i   (gcd t p = 1)
    mod_pmul    (p·Z) % (14·p) = p·(Z % 14)
    fcond_table the finite condition r + ((r s + 6r) mod 14) = 7 + (r s mod 14) for all units r mod 14 holds iff s ∈ {1,3,5}
  The unit-t sum of the coset {1 + 14k : k < p} ⊂ Z/14p is therefore p·r + 14·p(p−1)/2 with r = t mod 14
  (PermSum.perm_sum), the first half of the balancedness of the family F_p (G749b).

  Lean 4 core plus hodge/PermSum (perm_sum, sumF), hodge/GcdHand (div_mod), hodge/ModHand.
-/
import hodge.PermSum

namespace FamMod
open GcdHand ModHand OrbitSum APPairGen PermSum

theorem mod_split (r X p : Nat) (hp : 0 < p) (hr : r < 14) : (r + 14 * X) % (14 * p) = r + 14 * (X % p) := by
  have hs : X % p < p := Nat.mod_lt _ hp
  have ⟨q, hq⟩ := div_mod p hp (X + 1) X (Nat.lt_succ_self X)
  generalize X % p = s at hs hq ⊢
  subst hq
  have e : r + 14 * (s + p * q) = (r + 14 * s) + q * (14 * p) := by lib_nat
  rw [e, add_mul_mod' _ _ (Nat.mul_pos (Nat.succ_pos 13) hp)]
  apply mod_lt'
  have h1 : r + 14 * s < 14 + 14 * s := Nat.add_lt_add_right hr _
  have h2 : 14 + 14 * s ≤ 14 * p := by
    have : 14 * (s + 1) ≤ 14 * p := Nat.mul_le_mul_left 14 hs
    have e2 : 14 * (s + 1) = 14 + 14 * s := by lib_nat
    rw [e2] at this; exact this
  exact Nat.lt_of_lt_of_le h1 h2

theorem sumF_congr (f g : Nat → Nat) (h : ∀ i, f i = g i) : ∀ n, sumF f n = sumF g n
  | 0 => rfl
  | n + 1 => by show sumF f n + f n = sumF g n + g n; rw [sumF_congr f g h n, h n]

theorem sumF_lin (r : Nat) (f : Nat → Nat) : ∀ n, sumF (fun i => r + 14 * f i) n = n * r + 14 * sumF f n
  | 0 => by show 0 = 0 * r + 14 * 0; lib_nat
  | n + 1 => by
    show sumF (fun i => r + 14 * f i) n + (r + 14 * f n) = (n + 1) * r + 14 * (sumF f n + f n)
    rw [sumF_lin r f n]; lib_nat

/-- the unit-t sum of the coset {1 + 14k : k < p} in Z/14p -/
theorem coset_sum (t p : Nat) (hp : 0 < p) (hg : Nat.gcd t p = 1) :
    sumF (fun k => (t * (1 + 14 * k)) % (14 * p)) p = p * (t % 14) + 14 * sumF (fun i => i) p := by
  have hr : t % 14 < 14 := Nat.mod_lt _ (Nat.succ_pos 13)
  have ⟨q, hq⟩ := div_mod 14 (Nat.succ_pos 13) (t + 1) t (Nat.lt_succ_self t)
  have e : ∀ k, (t * (1 + 14 * k)) % (14 * p) = t % 14 + 14 * ((q + t * k) % p) := by
    intro k
    have e1 : t * (1 + 14 * k) = t % 14 + 14 * (q + t * k) := by
      calc t * (1 + 14 * k) = t + 14 * (t * k) := by lib_nat
        _ = (t % 14 + 14 * q) + 14 * (t * k) := by rw [← hq]
        _ = _ := by lib_nat
    rw [e1, mod_split _ _ _ hp hr]
  rw [sumF_congr _ _ e p, sumF_lin, perm_sum p t q hp hg]

theorem mod_pmul (p Z : Nat) (hp : 0 < p) : (p * Z) % (14 * p) = p * (Z % 14) := by
  have hs : Z % 14 < 14 := Nat.mod_lt _ (Nat.succ_pos 13)
  have ⟨q, hq⟩ := div_mod 14 (Nat.succ_pos 13) (Z + 1) Z (Nat.lt_succ_self Z)
  generalize Z % 14 = s at hs hq ⊢
  subst hq
  have e : p * (s + 14 * q) = p * s + q * (14 * p) := by lib_nat
  rw [e, add_mul_mod' _ _ (Nat.mul_pos (Nat.succ_pos 13) hp)]
  apply mod_lt'
  have : p * s < p * 14 := Nat.mul_lt_mul_of_le_of_lt (Nat.le_refl p) hs hp
  have e2 : p * 14 = 14 * p := by lib_nat
  rw [e2] at this; exact this

/-- the finite condition: for the units r mod 14 and the inverse class s = x₀ mod 14,
  r − (r·s mod 14) + ((r·s + 6r) mod 14) = 7 -/
def fcond (s : Nat) : Bool :=
  [1, 3, 5, 9, 11, 13].all (fun r => Nat.beq (r + (r * s + 6 * r) % 14) (7 + (r * s) % 14))

/-- it holds exactly for s ∈ {1, 3, 5} (s = p⁻¹ mod 14, i.e. p mod 14 ∈ {1, 5, 3}) -/
theorem fcond_table : (fcond 1, fcond 3, fcond 5, fcond 9, fcond 11, fcond 13) = (true, true, true, false, false, false) := rfl

end FamMod

#print axioms FamMod.mod_split
#print axioms FamMod.sumF_congr
#print axioms FamMod.sumF_lin
#print axioms FamMod.coset_sum
#print axioms FamMod.mod_pmul
#print axioms FamMod.fcond_table
