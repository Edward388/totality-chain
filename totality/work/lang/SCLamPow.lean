/-
  lang/SCLamPow — SC_MAP step S11-B4c-3 (towards B from an sl2-triple): on one Lefschetz string (lang/SCLam, string
  e_0, …, e_m with L e_k = e_(k+1), Λ e_k = k(m − k + 1) e_(k−1)) the composite Λ^s L^s is diagonal,
      (Λ^s L^s v)_j = c(m, j, s) v_j,   c(m, j, s) = Π_(t < s) (j + t + 1)(m − j − t)               (lam_lop)
  and c(m, j, s) is a positive integer whenever j + s ≤ m (cf_pos). So on the classes of degree j of the string,
  L^s is inverted by c^(−1) Λ^s: the inverse of the Lefschetz operator is a polynomial in Λ with nonzero rational
  coefficients, algebraic as soon as Λ is (the step from b_prod to LefB).
    lpow, lampow, lam_ext, lampow_ext, shift_mul, cf, lam_lop, cf_pos
  Lean 4 core plus lang/SCLam, lib/IntRing (lib_int), lib/Semi (lib_nat); proofs by hand, no axioms.
-/
import lang.SCLam
import lib.IntRing
import lib.Semi

namespace SCLamPow

open SCLam

/-- L^s. -/
def lpow : Nat → (Nat → Int) → Nat → Int
  | 0, v => v
  | s + 1, v => Lop (lpow s v)

/-- Λ^s. -/
def lampow (m : Int) : Nat → (Nat → Int) → Nat → Int
  | 0, v => v
  | s + 1, v => lampow m s (Lam m v)

theorem lam_ext (m : Int) (u w : Nat → Int) (h : ∀ j, u j = w j) (j : Nat) : Lam m u j = Lam m w j := by
  show cc m (Int.ofNat (j + 1)) * u (j + 1) = cc m (Int.ofNat (j + 1)) * w (j + 1)
  rw [h (j + 1)]

theorem lampow_ext (m : Int) : ∀ (s : Nat) (u w : Nat → Int), (∀ j, u j = w j) → ∀ j, lampow m s u j = lampow m s w j
  | 0, _, _, h => h
  | s + 1, u, w, h => lampow_ext m s (Lam m u) (Lam m w) (lam_ext m u w h)

/-- a weight commutes past L^s with a shift. -/
theorem shift_mul : ∀ (s : Nat) (c v : Nat → Int) (j : Nat), c j * lpow s v j = lpow s (fun i => c (i + s) * v i) j
  | 0, _, _, _ => rfl
  | _ + 1, c, _, 0 => by
    show c 0 * 0 = 0
    lib_int
  | s + 1, c, v, j + 1 => shift_mul s (fun i => c (i + 1)) v j

/-- c(m, j, s) = Π_(t < s) cc(m, j + t + 1). -/
def cf (m : Int) (j : Nat) : Nat → Int
  | 0 => 1
  | s + 1 => cf m j s * cc m (Int.ofNat (j + s + 1))

/-- **Λ^s L^s is diagonal on the string.** -/
theorem lam_lop (m : Int) : ∀ (s : Nat) (v : Nat → Int) (j : Nat), lampow m s (lpow s v) j = cf m j s * v j
  | 0, v, j => by
    show v j = 1 * v j
    lib_int
  | s + 1, v, j => by
    show lampow m s (Lam m (Lop (lpow s v))) j = cf m j s * cc m (Int.ofNat (j + s + 1)) * v j
    have e1 : ∀ i, Lam m (Lop (lpow s v)) i = lpow s (fun i => cc m (Int.ofNat (i + s + 1)) * v i) i := fun i =>
      shift_mul s (fun k => cc m (Int.ofNat (k + 1))) v i
    rw [lampow_ext m s _ _ e1 j, lam_lop m s _ j]
    show cf m j s * (cc m (Int.ofNat (j + s + 1)) * v j) = cf m j s * cc m (Int.ofNat (j + s + 1)) * v j
    lib_int

theorem ofNat_add' (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

/-- **the diagonal coefficient is a positive integer** when j + s ≤ m. -/
theorem cf_pos (j : Nat) : ∀ s r : Nat, Exists fun n : Nat => cf (Int.ofNat (j + s + r)) j s = Int.ofNat (n + 1)
  | 0, _ => ⟨0, rfl⟩
  | s + 1, r => by
    have eM : j + (s + 1) + r = j + s + (r + 1) := by lib_nat
    obtain ⟨n, hn⟩ := cf_pos j s (r + 1)
    refine ⟨n * ((j + s + 1) * (r + 1)) + (j + s) * (r + 1) + r, ?_⟩
    show cf (Int.ofNat (j + (s + 1) + r)) j s * cc (Int.ofNat (j + (s + 1) + r)) (Int.ofNat (j + s + 1)) = _
    rw [eM, hn]
    have e2 : Int.ofNat (j + s + (r + 1)) = Int.ofNat (j + s + 1) + Int.ofNat r := by
      have e3 : j + s + (r + 1) = (j + s + 1) + r := by lib_nat
      rw [e3]
      exact ofNat_add' (j + s + 1) r
    have ecc : cc (Int.ofNat (j + s + (r + 1))) (Int.ofNat (j + s + 1))
        = Int.ofNat (j + s + 1) * (Int.ofNat r + 1) := by
      rw [e2]
      show Int.ofNat (j + s + 1) * (Int.ofNat (j + s + 1) + Int.ofNat r - Int.ofNat (j + s + 1) + 1)
        = Int.ofNat (j + s + 1) * (Int.ofNat r + 1)
      lib_int
    rw [ecc]
    show Int.ofNat ((n + 1) * ((j + s + 1) * (r + 1))) = _
    have e4 : (n + 1) * ((j + s + 1) * (r + 1)) = n * ((j + s + 1) * (r + 1)) + (j + s) * (r + 1) + r + 1 := by
      lib_nat
    rw [e4]

end SCLamPow

#print axioms SCLamPow.lpow
#print axioms SCLamPow.lampow
#print axioms SCLamPow.lam_ext
#print axioms SCLamPow.lampow_ext
#print axioms SCLamPow.shift_mul
#print axioms SCLamPow.cf
#print axioms SCLamPow.lam_lop
#print axioms SCLamPow.ofNat_add'
#print axioms SCLamPow.cf_pos
