/-
  hodge/OrbitSum.lean — T41 cycle 757 (goal G470): the μ_q-orbit sum, an exact identity with no units:
    Σ_{i<q} ⟨y + i·k⟩_{qk} = q·⟨y⟩_k + k·Σ_{i<q} i        (k, q > 0).
  First step toward the general family [a, a+k, …, a+(q−1)k, qk − qa] (balanced for every q ≤ 7, k < 15 by
  computation; q = 2 Triple, q = 3 ThirdFam).

  Lean 4 core plus hodge/ThirdFam (div_mod, mod_lt', add_mul_mod', add_mod'), lib/Semi (lib_nat).
    sumF          Σ_{i<n} f i
    tele          Σ_{i<n} f (i+1) + f 0 = Σ_{i<n} f i + f n
    shift_inv     Σ_{i<q} (j+1+i) mod q = Σ_{i<q} (j+i) mod q
    cyc           Σ_{i<q} (j+i) mod q = Σ_{i<q} i
    redq          ⟨u + k·i⟩_{qk} = u + k·(i mod q)   (u < k)
    orbit_sum     the identity
-/
import hodge.ThirdFam

namespace OrbitSum
open GcdHand ModHand

def sumF (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumF f n + f n

theorem tele (f : Nat → Nat) : ∀ n, sumF (fun i => f (i + 1)) n + f 0 = sumF f n + f n
  | 0 => by show 0 + f 0 = 0 + f 0; rfl
  | n + 1 => by
    show sumF (fun i => f (i + 1)) n + f (n + 1) + f 0 = sumF f n + f n + f (n + 1)
    have ih := tele f n
    have e : sumF (fun i => f (i + 1)) n + f (n + 1) + f 0 = (sumF (fun i => f (i + 1)) n + f 0) + f (n + 1) := by
      lib_nat
    rw [e, ih]

theorem sumF_ext (f g : Nat → Nat) : ∀ n, (∀ i, i < n → f i = g i) → sumF f n = sumF g n
  | 0, _ => rfl
  | n + 1, h => by
    show sumF f n + f n = sumF g n + g n
    rw [sumF_ext f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem shift_inv (q j : Nat) (hq : 0 < q) :
    sumF (fun i => (j + 1 + i) % q) q = sumF (fun i => (j + i) % q) q := by
  have t := tele (fun i => (j + i) % q) q
  have e1 : sumF (fun i => (j + (i + 1)) % q) q = sumF (fun i => (j + 1 + i) % q) q :=
    sumF_ext _ _ q (fun i _ => by rw [show j + (i + 1) = j + 1 + i by lib_nat])
  have e2 : (j + q) % q = (j + 0) % q := by rw [Nat.add_zero, add_mod' _ _ hq]
  rw [e1, e2] at t
  exact BalAppend.add_cancel _ _ _ (by rw [Nat.add_comm _ ((j + 0) % q), Nat.add_comm _ ((j + 0) % q)] at t; exact t)

theorem cyc (q : Nat) (hq : 0 < q) : ∀ j, sumF (fun i => (j + i) % q) q = sumF (fun i => i) q
  | 0 => sumF_ext _ _ q (fun i hi => by rw [Nat.zero_add]; exact mod_lt' _ _ hi)
  | j + 1 => by rw [shift_inv q j hq]; exact cyc q hq j

theorem redq (q k u : Nat) (hq : 0 < q) (hu : u < k) (i : Nat) : (u + k * i) % (q * k) = u + k * (i % q) := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le u) hu
  have hqk : 0 < q * k := Nat.mul_pos hq hk
  have ⟨p, hp⟩ := div_mod q hq (i + 1) i (Nat.lt_succ_self i)
  have hl : i % q < q := Nat.mod_lt _ hq
  generalize i % q = j at hp hl ⊢
  have e : u + k * i = (u + k * j) + p * (q * k) := by rw [hp]; lib_nat
  rw [e, add_mul_mod' _ _ hqk]
  apply mod_lt'
  have ⟨d, hd⟩ := Triple.le_dest hl
  have : u + k * j < k + k * j := Nat.add_lt_add_right hu _
  apply Nat.lt_of_lt_of_le this
  rw [← hd]
  have e2 : (j + 1 + d) * k = k + k * j + d * k := by lib_nat
  rw [e2]; exact Nat.le_add_right _ _

theorem sum_lin (u k : Nat) (g : Nat → Nat) : ∀ n, sumF (fun i => u + k * g i) n = n * u + k * sumF g n
  | 0 => by show 0 = 0 * u + k * 0; rw [Nat.zero_mul, Nat.mul_zero]
  | n + 1 => by
    show sumF (fun i => u + k * g i) n + (u + k * g n) = (n + 1) * u + k * (sumF g n + g n)
    rw [sum_lin u k g n]; lib_nat

theorem orbit_sum (q k y : Nat) (hq : 0 < q) (hk : 0 < k) :
    sumF (fun i => (y + i * k) % (q * k)) q = q * (y % k) + k * sumF (fun i => i) q := by
  have ⟨j, hj⟩ := div_mod k hk (y + 1) y (Nat.lt_succ_self y)
  have hu : y % k < k := Nat.mod_lt _ hk
  generalize y % k = u at hj hu ⊢
  have e : sumF (fun i => (y + i * k) % (q * k)) q = sumF (fun i => u + k * ((j + i) % q)) q :=
    sumF_ext _ _ q (fun i _ => by
      rw [show y + i * k = u + k * (j + i) by rw [hj]; lib_nat, redq q k u hq hu])
  rw [e, sum_lin, cyc q hq j]

end OrbitSum

#print axioms OrbitSum.tele
#print axioms OrbitSum.sumF_ext
#print axioms OrbitSum.shift_inv
#print axioms OrbitSum.cyc
#print axioms OrbitSum.redq
#print axioms OrbitSum.sum_lin
#print axioms OrbitSum.orbit_sum
