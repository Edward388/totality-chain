/-
  lang/SCLamUniq — SC_MAP step S11-B4b-1: on a Lefschetz string, Λ is determined by L and h (the step identifying
  Λ_(X×Y) with Λ_X ⊗ 1 + 1 ⊗ Λ_Y in B4, after lang/SCBProd). In the coordinates of lang/SCLam
  (L shifts up, h has weight 2j − m), let Λ′ be any operator of weight −2,
      (Λ′ v) j = c(j + 1) · v(j + 1),
  with [L, Λ′] = h on every v. Then c(k) = k (m − k + 1) for every k ≥ 1, that is Λ′ = Λ (lam_unique):
  testing [L, Λ′] = h on the constant vector gives c(1) = m and c(k+2) = c(k+1) − (2(k+1) − m).
    coef_unique, lam_unique
  Lean 4 core plus lang/SCLam (lib_int); proofs by hand, no axioms.
-/
import lang.SCLam

namespace SCLamUniq

open SCLam

/-- the coefficients of a weight −2 operator with [L, Λ′] = h are those of Λ. -/
theorem coef_unique (m : Int) (c : Nat → Int) (Λ' : (Nat → Int) → Nat → Int)
    (hform : ∀ v j, Λ' v j = c (j + 1) * v (j + 1))
    (hcomm : ∀ v j, Lop (Λ' v) j - Λ' (Lop v) j = hop m v j) : ∀ k, c (k + 1) = cc m (Int.ofNat (k + 1))
  | 0 => by
    have e0 := hcomm (fun _ => 1) 0
    rw [hform (Lop (fun _ => 1)) 0] at e0
    have e : 0 - c (0 + 1) * 1 = (2 * Int.ofNat 0 - m) * 1 := e0
    rw [ofNat_zero'] at e
    show c (0 + 1) = (Int.ofNat 0 + 1) * (m - (Int.ofNat 0 + 1) + 1)
    rw [ofNat_zero']
    calc c (0 + 1) = 0 - (0 - c (0 + 1) * 1) := by lib_int
      _ = 0 - (2 * 0 - m) * 1 := by rw [e]
      _ = (0 + 1) * (m - (0 + 1) + 1) := by lib_int
  | k + 1 => by
    have e0 := hcomm (fun _ => 1) (k + 1)
    rw [hform (Lop (fun _ => 1)) (k + 1),
      show Lop (Λ' (fun _ => 1)) (k + 1) = Λ' (fun _ => 1) k from rfl, hform (fun _ => 1) k] at e0
    have e : c (k + 1) * 1 - c (k + 1 + 1) * 1 = (2 * Int.ofNat (k + 1) - m) * 1 := e0
    have ih := coef_unique m c Λ' hform hcomm k
    have lc := lam_coef m (Int.ofNat (k + 1))
    show c (k + 1 + 1) = cc m (Int.ofNat (k + 1) + 1)
    calc c (k + 1 + 1) = c (k + 1) * 1 - (c (k + 1) * 1 - c (k + 1 + 1) * 1) := by lib_int
      _ = c (k + 1) * 1 - (2 * Int.ofNat (k + 1) - m) * 1 := by rw [e]
      _ = cc m (Int.ofNat (k + 1)) * 1 - (cc m (Int.ofNat (k + 1)) - cc m (Int.ofNat (k + 1) + 1)) * 1 := by
        rw [ih, lc]
      _ = cc m (Int.ofNat (k + 1) + 1) := by lib_int

/-- **Λ is unique on a Lefschetz string.** -/
theorem lam_unique (m : Int) (c : Nat → Int) (Λ' : (Nat → Int) → Nat → Int)
    (hform : ∀ v j, Λ' v j = c (j + 1) * v (j + 1))
    (hcomm : ∀ v j, Lop (Λ' v) j - Λ' (Lop v) j = hop m v j) : ∀ v j, Λ' v j = Lam m v j := fun v j => by
  rw [hform v j, coef_unique m c Λ' hform hcomm j]
  rfl

end SCLamUniq

#print axioms SCLamUniq.coef_unique
#print axioms SCLamUniq.lam_unique
