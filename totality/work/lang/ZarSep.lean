/-
  lang/ZarSep — LGL Shimura step, piece E2 (separatedness for a Zariski cover by two basic opens). If a f + b g = 1
  in a commutative ring R, then D(f) ∪ D(g) = Spec R, and a section x vanishing on both pieces (f^n x = 0 and
  g^m x = 0, i.e. x ↦ 0 in R_f and R_g) is zero:
      f^n x = 0 and g^m x = 0  ⇒  x = 0                       (zar_sep)
  by induction on n and m: x = a (f x) + b (g x), and f x, g x satisfy the hypothesis with smaller exponents. The
  same holds for the difference of two sections, so restriction to the cover is injective (zar_unique).
    pow_succ_mul, zar_sep, zar_unique
  Lean 4 core plus lang/FrobTrace2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace ZarSep

open DetChain LibRing FrobTrace2

section
variable {R : Type} (K : CRing R)

theorem pow_succ_mul (f y x : R) (n : Nat) : K.mul (powR K f n) (K.mul y x) = K.mul y (K.mul (powR K f n) x) := by
  lib_ring

/-- **f^n x = 0 and g^m x = 0 with a f + b g = 1 force x = 0.** -/
theorem zar_sep (f g a b : R) (h1 : K.add (K.mul a f) (K.mul b g) = K.one) :
    ∀ n m (x : R), K.mul (powR K f n) x = K.zero → K.mul (powR K g m) x = K.zero → x = K.zero
  | 0, _, x, hf, _ => by
    have e : x = K.mul K.one x := by lib_ring
    rw [e]
    exact hf
  | n + 1, m, x, hf, hg => by
    induction m generalizing x with
    | zero =>
      have e : x = K.mul K.one x := by lib_ring
      rw [e]
      exact hg
    | succ m ih =>
      have hy : K.mul f x = K.zero := by
        apply zar_sep f g a b h1 n (m + 1) (K.mul f x)
        · have e : K.mul (powR K f n) (K.mul f x) = K.mul (K.mul f (powR K f n)) x := by lib_ring
          rw [e]
          exact hf
        · rw [pow_succ_mul K g f x (m + 1), hg]
          lib_ring
      have hz : K.mul g x = K.zero := by
        apply ih (K.mul g x)
        · rw [pow_succ_mul K f g x (n + 1), hf]
          lib_ring
        · have e : K.mul (powR K g m) (K.mul g x) = K.mul (K.mul g (powR K g m)) x := by lib_ring
          rw [e]
          exact hg
      have e : x = K.add (K.mul a (K.mul f x)) (K.mul b (K.mul g x)) := by
        have e0 : x = K.mul (K.add (K.mul a f) (K.mul b g)) x := by rw [h1]; lib_ring
        exact e0.trans (by lib_ring)
      rw [e, hy, hz]
      lib_ring

/-- **sections agreeing on D(f) and D(g) are equal.** -/
theorem zar_unique (f g a b : R) (h1 : K.add (K.mul a f) (K.mul b g) = K.one) (n m : Nat) (x y : R)
    (hf : K.mul (powR K f n) (K.add x (K.neg y)) = K.zero) (hg : K.mul (powR K g m) (K.add x (K.neg y)) = K.zero) :
    x = y := by
  have h := zar_sep K f g a b h1 n m (K.add x (K.neg y)) hf hg
  have e : x = K.add (K.add x (K.neg y)) y := by lib_ring
  rw [e, h]
  lib_ring

end

end ZarSep

#print axioms ZarSep.pow_succ_mul
#print axioms ZarSep.zar_sep
#print axioms ZarSep.zar_unique
