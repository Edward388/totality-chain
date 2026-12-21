/-
  lib/acc/AccMWSize.lean — T46 shared library, P vs NP cell 4 (A3-EW): the size chain of the Murray–Williams easy
  witness lemma (STOC 2018, Lemma 4.1). With s(n) ≤ n^k increasing and s₂(n) := s(e·n)^e, the witness circuit size
  w(n) = s₂(s₂(s₂(n)))^(2g) is at most n^(A·A·A·2g) with A = 2·k·e once n ≥ e: the n^(O(k^3)) of Lemma 1.2.
    pow_le_left, le_pow_self   (a ≤ b ⇒ a^i ≤ b^i), (1 ≤ m, 1 ≤ b ⇒ m ≤ m^b)
    s2_mono, s2_le             s₂ is monotone, s₂(n) ≤ n^(2ke) for n ≥ e
    comp_le                    monotone f with f m ≤ m^a and g m ≤ m^b (m ≥ e) ⇒ f (g m) ≤ m^(b·a)
    mw_size                    s₂(s₂(s₂ n))^(2g) ≤ n^(A·A·A·(2g))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwFpWall

namespace LibAccMWSize
open LibAccEwParam

def Mono (f : Nat → Nat) : Prop := ∀ x y, x ≤ y → f x ≤ f y
def PolyB (f : Nat → Nat) (e a : Nat) : Prop := ∀ m, e ≤ m → f m ≤ m ^ a

theorem pow_le_left {a b : Nat} (h : a ≤ b) : ∀ i : Nat, a ^ i ≤ b ^ i
  | 0 => Nat.le_refl 1
  | i + 1 => Nat.mul_le_mul (pow_le_left h i) h

theorem le_pow_self {m : Nat} (hm : 1 ≤ m) : ∀ b : Nat, 1 ≤ b → m ≤ m ^ b
  | 0, h => absurd h (by decide)
  | b + 1, _ => by
    show m ≤ m ^ b * m
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul m).symm) (Nat.mul_le_mul_right m (one_le_pow m hm b))

def s2 (s : Nat → Nat) (e n : Nat) : Nat := s (e * n) ^ e

theorem s2_mono (s : Nat → Nat) (e : Nat) (hs : Mono s) : Mono (s2 s e) := fun _ _ h =>
  pow_le_left (hs _ _ (Nat.mul_le_mul_left e h)) e

theorem s2_le (s : Nat → Nat) (k e : Nat) (hs : ∀ m, s m ≤ m ^ k) : PolyB (s2 s e) e (2 * k * e) := fun n he => by
  show s (e * n) ^ e ≤ n ^ (2 * k * e)
  have h1 : s (e * n) ≤ (n * n) ^ k := Nat.le_trans (hs _) (pow_le_left (Nat.mul_le_mul_right n he) k)
  have h2 : (n * n) ^ k = n ^ (2 * k) := by
    rw [← pow_mul']; exact congrArg (· ^ k) (show n * n = n ^ 2 by show n * n = 1 * n * n; rw [Nat.one_mul])
  rw [h2] at h1
  exact Nat.le_trans (pow_le_left h1 e) (Nat.le_of_eq (pow_mul' n (2 * k) e))

theorem comp_le (f g : Nat → Nat) (e a b : Nat) (hf : Mono f) (hfa : PolyB f e a) (hgb : PolyB g e b)
    (hb : 1 ≤ b) (he : 1 ≤ e) : PolyB (fun m => f (g m)) e (b * a) := by
  intro m hm
  show f (g m) ≤ m ^ (b * a)
  have hm1 : 1 ≤ m := Nat.le_trans he hm
  have h1 : f (g m) ≤ f (m ^ b) := hf _ _ (hgb m hm)
  have h2 : f (m ^ b) ≤ (m ^ b) ^ a := hfa _ (Nat.le_trans hm (le_pow_self hm1 b hb))
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_eq (pow_mul' m b a)))

/-- **The Murray–Williams witness size chain.** -/
theorem mw_size (s : Nat → Nat) (k e g n : Nat) (hs : ∀ m, s m ≤ m ^ k) (hmono : Mono s) (hk : 1 ≤ k) (he : 1 ≤ e)
    (hn : e ≤ n) :
    s2 s e (s2 s e (s2 s e n)) ^ (2 * g) ≤ n ^ (2 * k * e * (2 * k * e) * (2 * k * e) * (2 * g)) := by
  have hA : 1 ≤ 2 * k * e := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 2) hk) he
  have P1 := s2_le s k e hs
  have M := s2_mono s e hmono
  have P2 := comp_le (s2 s e) (s2 s e) e _ _ M P1 P1 hA he
  have hAA : 1 ≤ 2 * k * e * (2 * k * e) := Nat.mul_le_mul hA hA
  have P3 := comp_le (s2 s e) (fun m => s2 s e (s2 s e m)) e _ _ M P1 P2 hAA he
  exact Nat.le_trans (pow_le_left (P3 n hn) (2 * g)) (Nat.le_of_eq (pow_mul' n _ (2 * g)))

end LibAccMWSize

#print axioms LibAccMWSize.pow_le_left
#print axioms LibAccMWSize.le_pow_self
#print axioms LibAccMWSize.s2_mono
#print axioms LibAccMWSize.s2_le
#print axioms LibAccMWSize.comp_le
#print axioms LibAccMWSize.mw_size
