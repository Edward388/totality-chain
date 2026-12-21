/-
  lib/acc/AccLucasA.lean — T46 shared library, ACC0 groundwork (P vs NP step 3, MOD p^e gates): the Lucas step
  for binomial coefficients modulo a prime p, from Vandermonde's convolution (lib/Vandermonde) and p ∣ C(p, j).
    shiftBy q g      g moved right by q (shiftBy q g i = g (i − q) for i ≥ q, 0 below)
    d0               the sequence 1, 0, 0, …
    conv_d0          conv d0 g = g
    conv_shiftBy     conv (shiftBy q f) g = shiftBy q (conv f g)
    conv_md          sequences equal modulo n give convolutions equal modulo n
    C_prime_md       C(p, i) ≡ d0 i + shiftBy p d0 i (mod p)    ((1 + x)^p ≡ 1 + x^p)
    lucas_step       C(p + n, i) ≡ C(n, i) + C(n, i − p) (mod p)   (the second term only for i ≥ p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Vandermonde
import lib.Fermat

namespace LibAccLucasA
open LibMod LibBinom LibVandermonde LibZp

def shiftBy : Nat → (Nat → Nat) → Nat → Nat
  | 0, g => g
  | q + 1, g => shift (shiftBy q g)

def d0 : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

theorem shiftBy_ext (f f' : Nat → Nat) (h : ∀ i, f i = f' i) : ∀ q i, shiftBy q f i = shiftBy q f' i
  | 0, i => h i
  | _ + 1, 0 => rfl
  | q + 1, i + 1 => shiftBy_ext f f' h q i

theorem shiftBy_lt (f : Nat → Nat) : ∀ q i, i < q → shiftBy q f i = 0
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, 0, _ => rfl
  | q + 1, i + 1, h => shiftBy_lt f q i (Nat.lt_of_succ_lt_succ h)

theorem shiftBy_add (f : Nat → Nat) : ∀ q i, shiftBy q f (q + i) = f i
  | 0, i => by rw [Nat.zero_add]; rfl
  | q + 1, i => by rw [show q + 1 + i = (q + i) + 1 by lib_nat]; exact shiftBy_add f q i

theorem conv_d0 (g : Nat → Nat) : ∀ k, conv d0 g k = g k
  | 0 => by show 1 * g 0 = g 0; lib_nat
  | k + 1 => by
    show 1 * g (k + 1) + conv (fun i => d0 (i + 1)) g k = g (k + 1)
    rw [conv_zero_left g k (fun i => d0 (i + 1)) (fun _ => rfl)]; lib_nat

theorem conv_shiftBy (f g : Nat → Nat) : ∀ q k, conv (shiftBy q f) g k = shiftBy q (conv f g) k
  | 0, _ => rfl
  | _ + 1, 0 => by show 0 * g 0 = 0; lib_nat
  | q + 1, k + 1 => (conv_shift (shiftBy q f) g k).trans (conv_shiftBy f g q k)

/-- **Sequences equal modulo n give convolutions equal modulo n.** -/
theorem conv_md {n : Nat} (hn : 0 < n) (g : Nat → Nat) : ∀ k (f f' : Nat → Nat), (∀ i, md n (f i) = md n (f' i)) →
    md n (conv f g k) = md n (conv f' g k)
  | 0, f, f', h => by
    show md n (f 0 * g 0) = md n (f' 0 * g 0)
    rw [← md_mul_l hn, h 0, md_mul_l hn]
  | k + 1, f, f', h => by
    show md n (f 0 * g (k + 1) + conv (fun i => f (i + 1)) g k) = md n (f' 0 * g (k + 1) + conv (fun i => f' (i + 1)) g k)
    have e1 : md n (f 0 * g (k + 1)) = md n (f' 0 * g (k + 1)) := by rw [← md_mul_l hn, h 0, md_mul_l hn]
    have e2 := conv_md hn g k (fun i => f (i + 1)) (fun i => f' (i + 1)) (fun i => h (i + 1))
    rw [md_add hn, e1, e2, ← md_add hn]

variable {k : Nat} (hp : Prime1 k)

include hp in
/-- **(1 + x)^p ≡ 1 + x^p.** -/
theorem C_prime_md (i : Nat) : md (k + 1) (C (k + 1) i) = md (k + 1) (d0 i + shiftBy (k + 1) d0 i) := by
  have hn : 0 < k + 1 := Nat.succ_pos k
  match Nat.lt_or_ge i (k + 1) with
  | Or.inl hl =>
    rw [shiftBy_lt d0 (k + 1) i hl]
    match i, hl with
    | 0, _ => rw [C_zero_right]; rfl
    | j + 1, hl =>
      show md (k + 1) (C (k + 1) (j + 1)) = md (k + 1) (0 + 0)
      rw [md_zero_of_dvd hn (LibFermat.prime_dvd_C k hp j (Nat.lt_of_succ_lt_succ hl))]
      exact (md_of_lt hn hn).symm
  | Or.inr hg =>
    match Nat.le.dest hg with
    | ⟨0, e⟩ =>
      rw [← e, Nat.add_zero, LibFermat.C_self, show k + 1 = k + 1 + 0 from rfl, shiftBy_add]; rfl
    | ⟨t + 1, e⟩ =>
      rw [← e, shiftBy_add, show k + 1 + (t + 1) = (k + 1 + t) + 1 by lib_nat]
      have hc : C (k + 1) ((k + 1 + t) + 1) = 0 := by
        rw [show (k + 1 + t) + 1 = k + 1 + 1 + t by lib_nat]; exact C_gt (k + 1) t
      rw [hc]; rfl

include hp in
/-- **Lucas step.** C(p + n, i) ≡ C(n, i) + C(n, i − p) (mod p). -/
theorem lucas_step (n i : Nat) :
    md (k + 1) (C (k + 1 + n) i) = md (k + 1) (C n i + shiftBy (k + 1) (C n) i) := by
  have hn : 0 < k + 1 := Nat.succ_pos k
  rw [← vandermonde n (k + 1) i, conv_md hn (C n) i _ _ (C_prime_md hp), conv_add, conv_d0, conv_shiftBy,
    shiftBy_ext (conv d0 (C n)) (C n) (conv_d0 (C n))]

end LibAccLucasA

#print axioms LibAccLucasA.shiftBy
#print axioms LibAccLucasA.d0
#print axioms LibAccLucasA.shiftBy_ext
#print axioms LibAccLucasA.shiftBy_lt
#print axioms LibAccLucasA.shiftBy_add
#print axioms LibAccLucasA.conv_d0
#print axioms LibAccLucasA.conv_shiftBy
#print axioms LibAccLucasA.conv_md
#print axioms LibAccLucasA.C_prime_md
#print axioms LibAccLucasA.lucas_step
