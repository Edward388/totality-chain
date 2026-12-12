/-
  lang/SCLam — SC_MAP step S2 (rest): the operator Λ on one Lefschetz string, built from the primitive
  decomposition (lang/SCPrim). For a primitive class p of degree d − m (so L^(m+1) p = 0) the string
  e_k = L^k p carries
      L e_k = e_(k+1),   Λ e_k = k (m − k + 1) e_(k−1),   h e_k = (2k − m) e_k,
  and [L, Λ] = h on the whole string. In coordinates v : ℕ → ℤ (v j = coefficient of e_j):
    Lop, Lam m, hop m      the three operators
    lam_coef               k(m − k + 1) − (k + 1)(m − k) = 2k − m
    comm                   (L Λ v) j − (Λ L v) j = (h v) j for every v, j        (existence of Λ, S2)
    lam_prim               Λ kills the primitive vector: (Λ e_0) = 0
  Lean 4 core plus lib/IntRing (lib_int); proofs by hand, no axioms.
-/
import lib.IntRing

namespace SCLam

/-- the coefficient k (m − k + 1). -/
def cc (m k : Int) : Int := k * (m - k + 1)

/-- L: shift up. -/
def Lop (v : Nat → Int) : Nat → Int
  | 0 => 0
  | j + 1 => v j

/-- Λ: (Λ v) j = c(j + 1) v (j + 1). -/
def Lam (m : Int) (v : Nat → Int) (j : Nat) : Int := cc m (Int.ofNat (j + 1)) * v (j + 1)

/-- h: (h v) j = (2j − m) v j. -/
def hop (m : Int) (v : Nat → Int) (j : Nat) : Int := (2 * Int.ofNat j - m) * v j

theorem ofNat_succ (j : Nat) : Int.ofNat (j + 1) = Int.ofNat j + 1 := rfl
theorem ofNat_zero' : Int.ofNat 0 = 0 := rfl

/-- k(m − k + 1) − (k + 1)(m − k) = 2k − m. -/
theorem lam_coef (m k : Int) : cc m k - cc m (k + 1) = 2 * k - m := by
  show k * (m - k + 1) - (k + 1) * (m - (k + 1) + 1) = 2 * k - m
  lib_int

/-- **[L, Λ] = h** on the string. -/
theorem comm (m : Int) (v : Nat → Int) : ∀ j, Lop (Lam m v) j - Lam m (Lop v) j = hop m v j
  | 0 => by
    show 0 - cc m (Int.ofNat (0 + 1)) * v 0 = (2 * Int.ofNat 0 - m) * v 0
    rw [ofNat_succ, ofNat_zero']
    show 0 - (0 + 1) * (m - (0 + 1) + 1) * v 0 = (2 * 0 - m) * v 0
    lib_int
  | j + 1 => by
    show cc m (Int.ofNat (j + 1)) * v (j + 1) - cc m (Int.ofNat (j + 1 + 1)) * v (j + 1)
      = (2 * Int.ofNat (j + 1) - m) * v (j + 1)
    rw [ofNat_succ (j + 1), ofNat_succ j]
    have h := lam_coef m (Int.ofNat j + 1)
    calc cc m (Int.ofNat j + 1) * v (j + 1) - cc m (Int.ofNat j + 1 + 1) * v (j + 1)
        = (cc m (Int.ofNat j + 1) - cc m (Int.ofNat j + 1 + 1)) * v (j + 1) := by lib_int
      _ = (2 * (Int.ofNat j + 1) - m) * v (j + 1) := by rw [h]

/-- **Λ kills the primitive vector** e_0 (v = δ_0): (Λ e_0) j = 0 for all j. -/
theorem lam_prim (m : Int) (j : Nat) : Lam m (fun i => match i with | 0 => 1 | _ + 1 => 0) j = 0 := by
  show cc m (Int.ofNat (j + 1)) * 0 = 0
  lib_int

end SCLam

#print axioms SCLam.cc
#print axioms SCLam.Lop
#print axioms SCLam.Lam
#print axioms SCLam.hop
#print axioms SCLam.ofNat_succ
#print axioms SCLam.ofNat_zero'
#print axioms SCLam.lam_coef
#print axioms SCLam.comm
#print axioms SCLam.lam_prim
