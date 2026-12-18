/-
  lang/SCBTwo — SC_MAP step S11-B4c-2c-4: the sl2 triple on the product of two Lefschetz strings (the relation
  [L_(X×Y), Λ_X ⊗ 1 + 1 ⊗ Λ_Y] = h_(X×Y) that the uniqueness lang/SCLamSum needs on X × Y). In the coordinates of
  lang/SCLam (strings with top positions m, m′; L shifts up, (Λ v)_j = (j+1)(m − j) v_(j+1), h has weight 2j − m), a
  vector on the product is v j j′ and
      L₂ = L ⊗ 1 + 1 ⊗ L,    Λ₂ = Λ_m ⊗ 1 + 1 ⊗ Λ_m′,    (h₂ v) j j′ = (2j − m + 2j′ − m′) v j j′.
  Then L₂ Λ₂ v − Λ₂ L₂ v = h₂ v at every position (comm2): the mixed terms (L ⊗ 1)(1 ⊗ Λ) and (1 ⊗ Λ)(L ⊗ 1)
  cancel and each factor contributes its own commutator (lang/SCLam.lam_coef). Λ₂ kills the primitive vector
  e_0 ⊗ e_0 (prim2) and has weight −2 for h₂ (wt2).
    L2, Λ2, h2, e00, comm2, prim2, wt2
  Lean 4 core plus lang/SCLam (lib_int); proofs by hand, no axioms.
-/
import lang.SCLam

namespace SCBTwo

open SCLam

/-- L ⊗ 1 + 1 ⊗ L on the product of two strings. -/
def L2 (v : Nat → Nat → Int) (j j' : Nat) : Int := Lop (fun a => v a j') j + Lop (v j) j'

/-- Λ_m ⊗ 1 + 1 ⊗ Λ_m′. -/
def Λ2 (m m' : Int) (v : Nat → Nat → Int) (j j' : Nat) : Int := Lam m (fun a => v a j') j + Lam m' (v j) j'

/-- h ⊗ 1 + 1 ⊗ h. -/
def h2 (m m' : Int) (v : Nat → Nat → Int) (j j' : Nat) : Int :=
  (2 * Int.ofNat j - m + (2 * Int.ofNat j' - m')) * v j j'

/-- **[L ⊗ 1 + 1 ⊗ L, Λ ⊗ 1 + 1 ⊗ Λ] = h ⊗ 1 + 1 ⊗ h.** -/
theorem comm2 (m m' : Int) (v : Nat → Nat → Int) :
    ∀ j j' : Nat, L2 (Λ2 m m' v) j j' - Λ2 m m' (L2 v) j j' = h2 m m' v j j'
  | 0, 0 => by
    show (0 + 0) - (cc m (Int.ofNat 0 + 1) * (v 0 0 + 0) + cc m' (Int.ofNat 0 + 1) * (0 + v 0 0))
      = (2 * Int.ofNat 0 - m + (2 * Int.ofNat 0 - m')) * v 0 0
    unfold cc
    rw [ofNat_zero']
    lib_int
  | k + 1, 0 => by
    show (cc m (Int.ofNat k + 1) * v (k + 1) 0 + cc m' (Int.ofNat 0 + 1) * v k 1 + 0)
        - (cc m (Int.ofNat k + 1 + 1) * (v (k + 1) 0 + 0) + cc m' (Int.ofNat 0 + 1) * (v k 1 + v (k + 1) 0))
      = (2 * (Int.ofNat k + 1) - m + (2 * Int.ofNat 0 - m')) * v (k + 1) 0
    unfold cc
    rw [ofNat_zero']
    lib_int
  | 0, k' + 1 => by
    show (0 + (cc m (Int.ofNat 0 + 1) * v 1 k' + cc m' (Int.ofNat k' + 1) * v 0 (k' + 1)))
        - (cc m (Int.ofNat 0 + 1) * (v 0 (k' + 1) + v 1 k') + cc m' (Int.ofNat k' + 1 + 1) * (0 + v 0 (k' + 1)))
      = (2 * Int.ofNat 0 - m + (2 * (Int.ofNat k' + 1) - m')) * v 0 (k' + 1)
    unfold cc
    rw [ofNat_zero']
    lib_int
  | k + 1, k' + 1 => by
    show ((cc m (Int.ofNat k + 1) * v (k + 1) (k' + 1) + cc m' (Int.ofNat k' + 1 + 1) * v k (k' + 1 + 1))
          + (cc m (Int.ofNat k + 1 + 1) * v (k + 1 + 1) k' + cc m' (Int.ofNat k' + 1) * v (k + 1) (k' + 1)))
        - (cc m (Int.ofNat k + 1 + 1) * (v (k + 1) (k' + 1) + v (k + 1 + 1) k')
          + cc m' (Int.ofNat k' + 1 + 1) * (v k (k' + 1 + 1) + v (k + 1) (k' + 1)))
      = (2 * (Int.ofNat k + 1) - m + (2 * (Int.ofNat k' + 1) - m')) * v (k + 1) (k' + 1)
    unfold cc
    lib_int

/-- the primitive vector e_0 ⊗ e_0. -/
def e00 (j j' : Nat) : Int :=
  match j, j' with
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, _ => 0

/-- **Λ₂ kills e_0 ⊗ e_0.** -/
theorem prim2 (m m' : Int) (j j' : Nat) : Λ2 m m' e00 j j' = 0 := by
  show cc m (Int.ofNat (j + 1)) * e00 (j + 1) j' + cc m' (Int.ofNat (j' + 1)) * e00 j (j' + 1) = 0
  have h1 : e00 (j + 1) j' = 0 := rfl
  have h2 : e00 j (j' + 1) = 0 := by
    cases j with
    | zero => rfl
    | succ _ => rfl
  rw [h1, h2]
  lib_int

/-- **Λ₂ has weight −2**: if v is an eigenvector of h₂ with weight w then so is Λ₂ v with weight w − 2. -/
theorem wt2 (m m' w : Int) (v : Nat → Nat → Int) (hv : ∀ j j', h2 m m' v j j' = w * v j j') (j j' : Nat) :
    h2 m m' (Λ2 m m' v) j j' = (w - 2) * Λ2 m m' v j j' := by
  have a1 := hv (j + 1) j'
  have a2 := hv j (j' + 1)
  show (2 * Int.ofNat j - m + (2 * Int.ofNat j' - m')) * (cc m (Int.ofNat (j + 1)) * v (j + 1) j' + cc m' (Int.ofNat (j' + 1)) * v j (j' + 1))
    = (w - 2) * (cc m (Int.ofNat (j + 1)) * v (j + 1) j' + cc m' (Int.ofNat (j' + 1)) * v j (j' + 1))
  have b1 : (2 * (Int.ofNat j + 1) - m + (2 * Int.ofNat j' - m')) * v (j + 1) j' = w * v (j + 1) j' := a1
  have b2 : (2 * Int.ofNat j - m + (2 * (Int.ofNat j' + 1) - m')) * v j (j' + 1) = w * v j (j' + 1) := a2
  have c1 : (2 * Int.ofNat j - m + (2 * Int.ofNat j' - m')) * v (j + 1) j' = (w - 2) * v (j + 1) j' := by
    have e : (2 * Int.ofNat j - m + (2 * Int.ofNat j' - m')) * v (j + 1) j'
        = (2 * (Int.ofNat j + 1) - m + (2 * Int.ofNat j' - m')) * v (j + 1) j' - 2 * v (j + 1) j' := by lib_int
    rw [e, b1]
    lib_int
  have c2 : (2 * Int.ofNat j - m + (2 * Int.ofNat j' - m')) * v j (j' + 1) = (w - 2) * v j (j' + 1) := by
    have e : (2 * Int.ofNat j - m + (2 * Int.ofNat j' - m')) * v j (j' + 1)
        = (2 * Int.ofNat j - m + (2 * (Int.ofNat j' + 1) - m')) * v j (j' + 1) - 2 * v j (j' + 1) := by lib_int
    rw [e, b2]
    lib_int
  have d : (2 * Int.ofNat j - m + (2 * Int.ofNat j' - m')) * (cc m (Int.ofNat (j + 1)) * v (j + 1) j' + cc m' (Int.ofNat (j' + 1)) * v j (j' + 1))
      = cc m (Int.ofNat (j + 1)) * ((2 * Int.ofNat j - m + (2 * Int.ofNat j' - m')) * v (j + 1) j')
        + cc m' (Int.ofNat (j' + 1)) * ((2 * Int.ofNat j - m + (2 * Int.ofNat j' - m')) * v j (j' + 1)) := by lib_int
  rw [d, c1, c2]
  lib_int

end SCBTwo

#print axioms SCBTwo.L2
#print axioms SCBTwo.Λ2
#print axioms SCBTwo.h2
#print axioms SCBTwo.comm2
#print axioms SCBTwo.e00
#print axioms SCBTwo.prim2
#print axioms SCBTwo.wt2
