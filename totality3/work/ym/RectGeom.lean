/-
  ym/RectGeom — T45, cycle 72 (Lad3 step 13, any group): geometry of an R × T rectangle in 2D.

  Links: horizontal H r k (height r, column k), vertical V r k (from height r to r+1 at column k).
    pl r k       = H r k · V r (k+1) · H (r+1) k⁻¹ · V r k⁻¹             (plaquette, counterclockwise)
    hp r k n     = H r k ⋯ H r (k+n−1)                                  (row product)
    rgt r0 T     = V r0 R ⋯ V (r0+T−1) R                                 (right side, upwards)
    hinv r n     = H r (n−1)⁻¹ ⋯ H r 0⁻¹                                 (top side, leftwards)
    linv r0 T    = V (r0+T−1) 0⁻¹ ⋯ V r0 0⁻¹                             (left side, downwards)
    Wl r0 T      = hp r0 0 R · (rgt r0 T · (hinv (r0+T) R · linv r0 T))  (the Wilson loop from corner (0, r0))
    Xb r0 k      = V r0 k · H (r0+1) k · V r0 (k+1)⁻¹,   pl r0 k = H r0 k · (Xb r0 k)⁻¹
    peel_id      (Xb r0 0 ⋯ Xb r0 (R−1)) · (rgt r0 (T+1) · (hinv (r0+T+1) R · linv r0 (T+1)))
                   = V r0 0 · Wl (r0+1) T · V r0 0⁻¹
    Wl_zero      Wl r0 0 = 1
  Peeling the bottom row (Peel.peel) therefore turns the loop of the R × (T+1) rectangle into a conjugate of the loop
  of the R × T rectangle above it.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Sites

namespace RectGeom

open YMChain AxialAlg StripAxial

variable {G : Type} (Gp : Grp G) (R : Nat) (H V : Nat → Nat → G)

def pl (r k : Nat) : G := Gp.mul (Gp.mul (Gp.mul (H r k) (V r (k + 1))) (Gp.inv (H (r + 1) k))) (Gp.inv (V r k))

def hp (r : Nat) : Nat → Nat → G
  | _, 0 => Gp.one
  | k, n + 1 => Gp.mul (H r k) (hp r (k + 1) n)

def rgt (r0 : Nat) : Nat → G
  | 0 => Gp.one
  | T + 1 => Gp.mul (V r0 R) (rgt (r0 + 1) T)

def hinv (r : Nat) : Nat → G
  | 0 => Gp.one
  | n + 1 => Gp.mul (Gp.inv (H r n)) (hinv r n)

def linv (r0 : Nat) : Nat → G
  | 0 => Gp.one
  | T + 1 => Gp.mul (linv (r0 + 1) T) (Gp.inv (V r0 0))

def Wl (r0 T : Nat) : G :=
  Gp.mul (hp Gp H r0 0 R) (Gp.mul (rgt Gp R V r0 T) (Gp.mul (hinv Gp H (r0 + T) R) (linv Gp V r0 T)))

def Xb (r0 k : Nat) : G := Gp.mul (Gp.mul (V r0 k) (H (r0 + 1) k)) (Gp.inv (V r0 (k + 1)))

theorem inv_mul_rev (a b : G) : Gp.inv (Gp.mul a b) = Gp.mul (Gp.inv b) (Gp.inv a) :=
  inv_unique Gp _ _ (by rw [Gp.assoc, ← Gp.assoc b, Gp.mul_inv, Gp.one_mul, Gp.mul_inv])

theorem inv_inv' (a : G) : Gp.inv (Gp.inv a) = a := inv_unique Gp _ _ (Gp.inv_mul a)

theorem pl_X (r0 k : Nat) : pl Gp H V r0 k = Gp.mul (H r0 k) (Gp.inv (Xb Gp H V r0 k)) := by
  unfold pl Xb
  rw [inv_mul_rev, inv_mul_rev, inv_inv', Gp.assoc, Gp.assoc]

theorem hp_tp (r : Nat) : ∀ k n, hp Gp H r k n = tp Gp (H r) k n
  | _, 0 => rfl
  | k, n + 1 => by show Gp.mul (H r k) (hp Gp H r (k + 1) n) = Gp.mul (H r k) (tp Gp (H r) (k + 1) n); rw [hp_tp r (k + 1) n]

theorem hinv_tinv (r : Nat) : ∀ n, hinv Gp H r n = tinv Gp (H r) n
  | 0 => rfl
  | n + 1 => by show Gp.mul (Gp.inv (H r n)) (hinv Gp H r n) = Gp.mul (Gp.inv (H r n)) (tinv Gp (H r) n); rw [hinv_tinv r n]

theorem Wl_zero (r0 : Nat) : Wl Gp R H V r0 0 = Gp.one := by
  unfold Wl
  show Gp.mul (hp Gp H r0 0 R) (Gp.mul Gp.one (Gp.mul (hinv Gp H (r0 + 0) R) Gp.one)) = Gp.one
  rw [Gp.one_mul, Gp.mul_one, Nat.add_zero, hp_tp, hinv_tinv]
  exact tp_tinv Gp (H r0) R

theorem gprod_Xb (r0 : Nat) : ∀ n k,
    gprod Gp (xl (Xb Gp H V r0) k n) = Gp.mul (Gp.mul (V r0 k) (hp Gp H (r0 + 1) k n)) (Gp.inv (V r0 (k + n))) := by
  intro n k
  have := tele Gp (H (r0 + 1)) (V r0) n k
  rw [hp_tp]
  exact this

/-- **The peeling identity.** -/
theorem peel_id (r0 T : Nat) :
    Gp.mul (gprod Gp (xl (Xb Gp H V r0) 0 R))
        (Gp.mul (rgt Gp R V r0 (T + 1)) (Gp.mul (hinv Gp H (r0 + (T + 1)) R) (linv Gp V r0 (T + 1))))
      = Gp.mul (Gp.mul (V r0 0) (Wl Gp R H V (r0 + 1) T)) (Gp.inv (V r0 0)) := by
  rw [gprod_Xb Gp H V r0 R 0, Nat.zero_add]
  show Gp.mul (Gp.mul (Gp.mul (V r0 0) (hp Gp H (r0 + 1) 0 R)) (Gp.inv (V r0 R)))
      (Gp.mul (Gp.mul (V r0 R) (rgt Gp R V (r0 + 1) T))
        (Gp.mul (hinv Gp H (r0 + (T + 1)) R) (Gp.mul (linv Gp V (r0 + 1) T) (Gp.inv (V r0 0)))))
    = Gp.mul (Gp.mul (V r0 0) (Gp.mul (hp Gp H (r0 + 1) 0 R) (Gp.mul (rgt Gp R V (r0 + 1) T)
        (Gp.mul (hinv Gp H (r0 + 1 + T) R) (linv Gp V (r0 + 1) T))))) (Gp.inv (V r0 0))
  rw [show r0 + (T + 1) = r0 + 1 + T from by rw [Nat.add_assoc, Nat.add_comm T 1]]
  -- cancel V r0 R ⁻¹ · V r0 R and reassociate
  rw [Gp.assoc (Gp.mul (V r0 0) (hp Gp H (r0 + 1) 0 R)), Gp.assoc (V r0 R), ← Gp.assoc (Gp.inv (V r0 R)) (V r0 R),
    Gp.inv_mul, Gp.one_mul]
  repeat rw [Gp.assoc]

end RectGeom

#print axioms RectGeom.pl_X
#print axioms RectGeom.Wl_zero
#print axioms RectGeom.peel_id
