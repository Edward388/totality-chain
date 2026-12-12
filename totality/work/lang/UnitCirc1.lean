/-
  lang/UnitCirc1 — T49 (O3') (iii), step 1: **the centred square sum of a unit of absolute value one**.
  For integers a_0, …, a_(ℓ−1) (the coefficients of u ∈ ℤ[C_ℓ]) with Σ a_i² = 1 + t and (Σ a_i)² = 1 + ℓt
  (the identity and augmentation coefficients of u·ū = 1 + t·N), the centred values b_i = ℓ a_i − Σ a satisfy
    sb_eq     Σ (L a_i − s)² = L² Σ a_i² − 2Ls Σ a_i + n s²         (n = number of terms)
    centred   Σ b_i² = ℓ² − ℓ
  Next (UnitCirc2): b_i ≡ −s, s² ≡ 1 (mod ℓ) ⇒ one b_i = ±(ℓ − 1), the others ∓1 ⇒ u ≡ ±σ^k (mod N).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace UnitCirc1

def sq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sq xs

def sm : List Int → Int
  | [] => 0
  | x :: xs => x + sm xs

def ln : List Int → Int
  | [] => 0
  | _ :: xs => 1 + ln xs

def sb (L s : Int) : List Int → Int
  | [] => 0
  | x :: xs => (L * x - s) * (L * x - s) + sb L s xs

theorem sb_eq (L s : Int) : ∀ l, sb L s l = L * L * sq l - 2 * L * s * sm l + ln l * s * s
  | [] => by show (0 : Int) = L * L * 0 - 2 * L * s * 0 + 0 * s * s; lib_int
  | x :: xs => by
    show (L * x - s) * (L * x - s) + sb L s xs
      = L * L * (x * x + sq xs) - 2 * L * s * (x + sm xs) + (1 + ln xs) * s * s
    rw [sb_eq L s xs]
    lib_int

/-- **Σ (ℓ a_i − Σ a)² = ℓ² − ℓ** when Σ a_i² = 1 + t and (Σ a_i)² = 1 + ℓt. -/
theorem centred (L t : Int) (l : List Int) (hn : ln l = L) (hq : sq l = 1 + t) (hs : sm l * sm l = 1 + L * t) :
    sb L (sm l) l = L * L - L := by
  rw [sb_eq, hn]
  calc L * L * sq l - 2 * L * sm l * sm l + L * sm l * sm l
      = L * L * sq l - L * (sm l * sm l) := by lib_int
    _ = L * L * (1 + t) - L * (1 + L * t) := by rw [hq, hs]
    _ = L * L - L := by lib_int

end UnitCirc1

#print axioms UnitCirc1.sb_eq
#print axioms UnitCirc1.centred
