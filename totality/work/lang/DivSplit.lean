/-
  lang/DivSplit — T51 / G4 (b1) at all n, glue for σ = R * C from prime powers to all n: **splitting a factorisation
  of m n along coprime m, n**:
    exists  d e = m n (m, n > 0)  ⇒  d = d₁ d₂, e = e₁ e₂ with d₁ e₁ = m, d₂ e₂ = n   (d₁ = gcd(d, m) via LibGcd.bezout),
    unique  for coprime m, n the quadruple (d₁, e₁, d₂, e₂) is determined by (d, e)   (Gauss's lemma).
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lib.Gcd

namespace DivSplit

open FTAChain LibGcd LibInt

def Cop (m n : Nat) : Prop := ∀ d, d ∣ m → d ∣ n → d = 1

theorem pos_of_mul {a b n : Nat} (hn : 0 < n) (h : n = a * b) : 0 < a := by
  cases a with
  | zero => rw [nzero_mul] at h; rw [h] at hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ a => exact Nat.zero_lt_succ a

theorem cancel {a b c : Nat} (ha : 0 < a) (h : a * b = a * c) : b = c := Nat.eq_of_mul_eq_mul_left ha h

theorem int_cancel (g x : Int) (hg : g ≠ 0) (h : g * x = g * 1) : x = 1 := by
  have e : intR.mul g (x - 1) = intR.zero := by
    show g * (x - 1) = 0
    calc g * (x - 1) = g * x - g * 1 := by lib_int
      _ = 0 := by rw [h]; lib_int
  cases int_noZD _ _ e with
  | inl h1 => exact absurd h1 hg
  | inr h1 =>
    have h1' : x - 1 = 0 := h1
    calc x = (x - 1) + 1 := by lib_int
      _ = 1 := by rw [h1']; rfl

theorem nat_ne (g : Nat) (hg : 0 < g) : Int.ofNat g ≠ 0 := fun h => by
  have := Int.ofNat.inj h
  rw [this] at hg; exact Nat.lt_irrefl 0 hg

/-- **Existence of the split.** -/
theorem exists_ (m n d e : Nat) (hm : 0 < m) (hn : 0 < n) (h : d * e = m * n) :
    ∃ d₁ e₁ d₂ e₂, d₁ * e₁ = m ∧ d₂ * e₂ = n ∧ d = d₁ * d₂ ∧ e = e₁ * e₂ := by
  obtain ⟨g, ⟨d₂, hd₂⟩, ⟨e₁, he₁⟩, _, a, b, hab⟩ := bezout d m
  have hg : 0 < g := pos_of_mul hm he₁
  -- a d₂ + b e₁ = 1
  have hab' : a * Int.ofNat d₂ + b * Int.ofNat e₁ = 1 := by
    apply int_cancel (Int.ofNat g) _ (nat_ne g hg)
    have hd : Int.ofNat d = Int.ofNat g * Int.ofNat d₂ := by rw [hd₂]; rfl
    have hm' : Int.ofNat m = Int.ofNat g * Int.ofNat e₁ := by rw [he₁]; rfl
    calc Int.ofNat g * (a * Int.ofNat d₂ + b * Int.ofNat e₁)
        = a * (Int.ofNat g * Int.ofNat d₂) + b * (Int.ofNat g * Int.ofNat e₁) := by lib_int
      _ = a * Int.ofNat d + b * Int.ofNat m := by rw [hd, hm']
      _ = Int.ofNat g := hab
      _ = Int.ofNat g * 1 := by lib_int
  have hcop : Cop d₂ e₁ := fun k k1 k2 => by
    apply dvd_one'
    apply idv_nat
    have := idv_lin (idv_of_nat k1) (idv_of_nat k2) a b
    rw [hab'] at this
    exact this
  -- d₂ e = e₁ n
  have h2 : d₂ * e = e₁ * n := by
    apply cancel hg
    calc g * (d₂ * e) = (g * d₂) * e := by lib_nat
      _ = m * n := by rw [← hd₂, h]
      _ = g * (e₁ * n) := by rw [he₁]; lib_nat
  have hdn : d₂ ∣ n := gauss hcop ⟨e, by rw [show n * e₁ = e₁ * n by lib_nat, ← h2]⟩
  obtain ⟨e₂, he₂⟩ := hdn
  have hd2 : 0 < d₂ := pos_of_mul hn he₂
  refine ⟨g, e₁, d₂, e₂, he₁.symm, he₂.symm, hd₂, ?_⟩
  apply cancel hd2
  rw [h2, he₂]; lib_nat

theorem antisymm {a b : Nat} (ha : 0 < a) (h1 : a ∣ b) (h2 : b ∣ a) : a = b := by
  obtain ⟨c, hc⟩ := h1
  obtain ⟨c', hc'⟩ := h2
  have e : a * (c * c') = a * 1 := by
    calc a * (c * c') = (a * c) * c' := by lib_nat
      _ = a := by rw [← hc, ← hc']
      _ = a * 1 := by lib_nat
  have e1 : c * c' = 1 := cancel ha e
  have c1 : c = 1 := dvd_one' ⟨c', e1.symm⟩
  rw [hc, c1]; lib_nat

theorem dvd_of_eq {a b x : Nat} (h : a * b = x) : a ∣ x := ⟨b, h.symm⟩

theorem dvd_mul_left_of {a b c : Nat} (h : a = b * c) : b ∣ a := ⟨c, h⟩

/-- **Uniqueness of the split** for coprime m, n. -/
theorem unique (m n : Nat) (hm : 0 < m) (hn : 0 < n) (hc : Cop m n) (d₁ e₁ d₂ e₂ d₁' e₁' d₂' e₂' : Nat)
    (h1 : d₁ * e₁ = m) (h2 : d₂ * e₂ = n) (h1' : d₁' * e₁' = m) (h2' : d₂' * e₂' = n)
    (hd : d₁ * d₂ = d₁' * d₂') (_he : e₁ * e₂ = e₁' * e₂') :
    d₁ = d₁' ∧ e₁ = e₁' ∧ d₂ = d₂' ∧ e₂ = e₂' := by
  have cop_of : ∀ x y, x ∣ m → y ∣ n → Cop x y := fun x y hx hy k k1 k2 =>
    hc k (dvd_trans' k1 hx) (dvd_trans' k2 hy)
  have p1 : 0 < d₁ := pos_of_mul hm h1.symm
  have p2 : 0 < d₂ := pos_of_mul hn h2.symm
  have a1 : d₁ ∣ d₁' := gauss (cop_of d₁ d₂' (dvd_of_eq h1) (dvd_of_eq h2')) ⟨d₂, hd.symm⟩
  have a2 : d₁' ∣ d₁ := gauss (cop_of d₁' d₂ (dvd_of_eq h1') (dvd_of_eq h2)) ⟨d₂', hd⟩
  have e1 : d₁ = d₁' := antisymm p1 a1 a2
  have e2 : d₂ = d₂' := by
    apply cancel p1
    rw [hd, e1]
  have f1 : e₁ = e₁' := by
    apply cancel p1
    rw [h1, e1, h1']
  have f2 : e₂ = e₂' := by
    apply cancel p2
    rw [h2, e2, h2']
  exact ⟨e1, f1, e2, f2⟩

end DivSplit

#print axioms DivSplit.Cop
#print axioms DivSplit.pos_of_mul
#print axioms DivSplit.cancel
#print axioms DivSplit.int_cancel
#print axioms DivSplit.nat_ne
#print axioms DivSplit.exists_
#print axioms DivSplit.antisymm
#print axioms DivSplit.dvd_of_eq
#print axioms DivSplit.dvd_mul_left_of
#print axioms DivSplit.unique
