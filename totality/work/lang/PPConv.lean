/-
  lang/PPConv — T51 / G4 (b1) at all n, (sw1b (iv)) the prime-power case of σ = R * C: for any p, x ∈ ℤ,
  **Σ_{i + j = e} R(i) C(j) = σ(e)**, where R(i) = Σ_{j ≤ i} x^j (R(i + 1) = 1 + x R(i)), C(0) = 1, C(k + 1) = p^k (p − x),
  σ(e) = Σ_{j ≤ e} p^j. (With x = χ(p): R(i) = #{g : N g = p^i} up to ±, C(p^k) the conic count, σ(p^e) the divisor sum.)
  The antidiagonal is HeckePrime.Wl; induction on e with the companion D(e) = Σ_{j ≤ e} C(j) = σ(e) − x σ(e − 1).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.HeckePrime
import lang.CMInert

namespace PPConv

open YMChain HeckePrime

def pw (p : Int) : Nat → Int
  | 0 => 1
  | k + 1 => p * pw p k

def Rr (x : Int) : Nat → Int
  | 0 => 1
  | i + 1 => 1 + x * Rr x i

def Cc (p x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => pw p k * (p - x)

def sg (p : Int) : Nat → Int
  | 0 => 1
  | e + 1 => sg p e + p * pw p e

def sp (p : Int) : Nat → Int
  | 0 => 0
  | e + 1 => sg p e

def S (p x : Int) (e : Nat) : Int := sumK LibInt.intR (fun y => Rr x y.1 * Cc p x y.2) (Wl e)
def D (p x : Int) (e : Nat) : Int := sumK LibInt.intR (fun y => Cc p x y.2) (Wl e)

theorem sum_map (f : Nat × Nat → Int) (φ : Nat × Nat → Nat × Nat) :
    ∀ l : List (Nat × Nat), sumK LibInt.intR f (l.map φ) = sumK LibInt.intR (fun y => f (φ y)) l
  | [] => rfl
  | a :: l => by
    show LibInt.intR.add (f (φ a)) (sumK LibInt.intR f (l.map φ)) = LibInt.intR.add (f (φ a)) (sumK LibInt.intR (fun y => f (φ y)) l)
    rw [sum_map f φ l]

theorem split (F : Nat × Nat → Int) (e : Nat) :
    sumK LibInt.intR F (Wl (e + 1)) = sumK LibInt.intR (fun y => F (y.1 + 1, y.2)) (Wl e) + F (0, e + 1) := by
  show sumK LibInt.intR F ((Wl e).map (fun x => (x.1 + 1, x.2)) ++ [(0, e + 1)]) = _
  rw [CMInert.sumK_app', sum_map]
  show sumK LibInt.intR (fun y => F (y.1 + 1, y.2)) (Wl e) + (F (0, e + 1) + 0) = _
  lib_int

theorem sg_eq (p : Int) : ∀ e : Nat, sg p e = sp p e + pw p e
  | 0 => rfl
  | e + 1 => by
    show sg p e + p * pw p e = sg p e + p * pw p e
    rfl

theorem S_succ (p x : Int) (e : Nat) : S p x (e + 1) = D p x e + x * S p x e + pw p e * (p - x) := by
  have pt : ∀ y : Nat × Nat, Rr x (y.1 + 1) * Cc p x y.2 = LibInt.intR.add (Cc p x y.2) (LibInt.intR.mul x (Rr x y.1 * Cc p x y.2)) :=
    fun y => by
      show (1 + x * Rr x y.1) * Cc p x y.2 = Cc p x y.2 + x * (Rr x y.1 * Cc p x y.2)
      lib_int
  have h1 : sumK LibInt.intR (fun y => Rr x (y.1 + 1) * Cc p x y.2) (Wl e) = D p x e + x * S p x e := by
    rw [sumK_ext LibInt.intR _ _ pt, sumK_add, ← mul_sumK]
    all_goals rfl
  have h2 : S p x (e + 1) = sumK LibInt.intR (fun y => Rr x (y.1 + 1) * Cc p x y.2) (Wl e) + Rr x 0 * Cc p x (e + 1) :=
    split (fun y => Rr x y.1 * Cc p x y.2) e
  rw [h2, h1]
  show D p x e + x * S p x e + 1 * (pw p e * (p - x)) = D p x e + x * S p x e + pw p e * (p - x)
  lib_int

theorem D_succ (p x : Int) (e : Nat) : D p x (e + 1) = D p x e + pw p e * (p - x) :=
  split (fun y => Cc p x y.2) e

/-- **Σ_{i + j = e} R(i) C(j) = σ(e)**, together with D(e) + x σ(e − 1) = σ(e). -/
theorem conv (p x : Int) : ∀ e : Nat, S p x e = sg p e ∧ D p x e + x * sp p e = sg p e
  | 0 => by
    refine ⟨?_, ?_⟩
    · show (1 : Int) * 1 + 0 = 1
      rfl
    · show ((1 : Int) + 0) + x * 0 = 1
      lib_int
  | e + 1 => by
    have ih := conv p x e
    have hd : D p x e = sg p e - x * sp p e := by
      calc D p x e = (D p x e + x * sp p e) - x * sp p e := by lib_int
        _ = sg p e - x * sp p e := by rw [ih.2]
    have hg := sg_eq p e
    refine ⟨?_, ?_⟩
    · rw [S_succ, ih.1, hd]
      show sg p e - x * sp p e + x * sg p e + pw p e * (p - x) = sg p e + p * pw p e
      rw [hg]
      lib_int
    · rw [D_succ, hd]
      show sg p e - x * sp p e + pw p e * (p - x) + x * sg p e = sg p e + p * pw p e
      rw [hg]
      lib_int

end PPConv

#print axioms PPConv.pw
#print axioms PPConv.Rr
#print axioms PPConv.Cc
#print axioms PPConv.sg
#print axioms PPConv.sp
#print axioms PPConv.S
#print axioms PPConv.D
#print axioms PPConv.sum_map
#print axioms PPConv.split
#print axioms PPConv.sg_eq
#print axioms PPConv.S_succ
#print axioms PPConv.D_succ
#print axioms PPConv.conv
