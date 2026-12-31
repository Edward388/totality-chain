/-
  lib/acc/AccSig3Mod3B.lean — T46 shared library, P vs NP cell 5' (round 705). **sig3_mod3 counted by the number of
  large gates.** Every list of large gates generates itself (Q i = the i-th gate's positions, coefficients the
  indicator of i: gen_self), so with B = |Cb| large gates of any fan-in, an XOR of MOD_3 gates deciding Sig3Lang at
  the b2-template length has n^2 <= 4 M s^2 r + 2 M n with M = 28 (B + 2) (sig3_mod3B).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3Mod3
namespace LibAccSig3Mod3B
set_option autoImplicit false
open LibAccSig3Bin (Sig3Lang)
open LibAccTop6C (fm)
open LibAccTop6W (nd)
open LibAccTop6LinR (csum)
open LibAccMod3Lin (G3 pw4 xor3 Gen3)
open LibAccSig3Mod3 (tB sig3_mod3)
open LibMod (md)

def nth : List G3 → Nat → List Nat
  | [], _ => []
  | g :: _, 0 => g.1
  | _ :: C, i + 1 => nth C i

def ind (i : Nat) (j : Nat) : Nat := cond (Nat.beq j i) 1 0

theorem csum_ind (v : Nat → Nat) (i : Nat) : ∀ k, i < k → csum (ind i) v k = v i
  | 0, h => absurd h (Nat.not_lt_zero i)
  | k + 1, h => by
    show csum (ind i) v k + cond (Nat.beq k i) 1 0 * v k = v i
    cases Nat.lt_or_ge i k with
    | inl hl =>
      have hb : Nat.beq k i = false := by
        cases hb : Nat.beq k i with
        | false => rfl
        | true => exact absurd (LibMod.beq_true hb).symm (Nat.ne_of_lt hl)
      rw [csum_ind v i k hl, hb]
      show v i + 0 * v k = v i; rw [Nat.zero_mul]; rfl
    | inr hg =>
      have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e, LibMod.beq_self, csum_zero v k]
      show 0 + 1 * v k = v k; rw [Nat.one_mul, Nat.zero_add]
where
  csum_zero (v : Nat → Nat) : ∀ m, csum (ind m) v m = 0 := fun m => csum_lt v m m (Nat.le_refl m)
  csum_lt (v : Nat → Nat) (m : Nat) : ∀ j, j ≤ m → csum (ind m) v j = 0
    | 0, _ => rfl
    | j + 1, hj => by
      show csum (ind m) v j + cond (Nat.beq j m) 1 0 * v j = 0
      have hjm : j < m := hj
      rw [csum_lt v m j (Nat.le_of_lt hjm), LibAccTop6Lin.beq_ne j m hjm]
      show 0 + 0 * v j = 0; rw [Nat.zero_mul]

theorem gen_self (N : Nat) (C : List G3) : Gen3 N C.length (nth C) C := by
  intro g hg
  have : ∃ i, i < C.length ∧ nth C i = g.1 := idx C g hg
  obtain ⟨i, hi, e⟩ := this
  exact ⟨ind i, fun x _ => by rw [csum_ind (fun j => fm x (pw4 1 (nth C j))) i C.length hi, e]⟩
where
  idx : ∀ (C : List G3) (g : G3), g ∈ C → ∃ i, i < C.length ∧ nth C i = g.1
    | [], _, h => nomatch h
    | g1 :: C, g, h => by
      cases h with
      | head => exact ⟨0, Nat.succ_pos _, rfl⟩
      | tail _ h2 =>
        obtain ⟨i, hi, e⟩ := idx C g h2
        exact ⟨i + 1, Nat.succ_lt_succ hi, e⟩

/-- **B large gates of any fan-in: n^2 <= 4 M s^2 r + 2 M n with M = 28 (B + 2).** -/
theorem sig3_mod3B (n W s : Nat) (hW : n + 4 ≤ 2 ^ W) (Cs Cb : List G3)
    (hD : ∀ y : List Bool, y.length = (tB W n).length → (xor3 y (Cs ++ Cb) = true ↔ Sig3Lang y))
    (hS : ∀ g, g ∈ Cs → nd g.1) (hs : ∀ g, g ∈ Cs → g.1.length ≤ s) :
    n * n ≤ 4 * (28 * (Cb.length + 1 + 1)) * (s * s * Cs.length) + 2 * (28 * (Cb.length + 1 + 1)) * n :=
  sig3_mod3 n W s Cb.length hW (nth Cb) Cs Cb hD hS hs (gen_self _ Cb)

end LibAccSig3Mod3B

#print axioms LibAccSig3Mod3B.nth
#print axioms LibAccSig3Mod3B.ind
#print axioms LibAccSig3Mod3B.csum_ind
#print axioms LibAccSig3Mod3B.gen_self
#print axioms LibAccSig3Mod3B.sig3_mod3B
