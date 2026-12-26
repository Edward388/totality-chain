/-
  bsd/DiscIso.lean — BSD goal T39F-E4-2 (the discriminant under an integral change of variables): if E' is carried
  to E by x = u^2 x' + r, y = u^3 y' + s u^2 x' + t (the equations of Open.BSDF.IsoZ), then u^12 disc E' = disc E.
  Split: the translated curve (r, s, t) has the same discriminant (disc_rst), and scaling the coefficients by
  u, u^2, u^3, u^4, u^6 multiplies the discriminant by u^12 (disc_scale). The translation step uses the open
  polynomial identity D4Shift (stated here, an attack plan cell), so disc_iso is proved from D4Shift.
    rst           the translated curve
    d4, four_disc 4 disc = d4 (b2, b4, b6) with 4 b8 = b2 b6 - b4^2
    b8_rel        4 b8 = b2 b6 - b4^2
    D4Shift       the open cell: d4 is invariant under the r-shift of (b2, b4, b6)
    b2_rst, b4_rst, b6_rst   the b-invariants of the translated curve
    cancel4       4 x = 4 y -> x = y
    disc_rst      disc (rst E r s t) = disc E
    sc            the scaled curve
    b2_sc, b4_sc, b6_sc, d4_scale   weights 2, 4, 6 and 12
    disc_scale    disc (sc E u) = u^12 disc E
    disc_iso      D4Shift -> u^12 disc E' = disc E
  Lean 4 core plus stmt/bsdf/Curve, lib/IntRing. Proofs by hand.
-/
import stmt.bsdf.Curve
import lib.IntRing

namespace DiscIso
open LibInt Open.BSDF

/-- The curve after the translation (r, s, t), before scaling. -/
def rst (E : WCurve) (r s t : Int) : WCurve :=
  ⟨E.a1 + 2 * s, E.a2 - s * E.a1 + 3 * r - s * s, E.a3 + r * E.a1 + 2 * t,
   E.a4 - s * E.a3 + 2 * r * E.a2 - (t + r * s) * E.a1 + 3 * r * r - 2 * s * t,
   E.a6 + r * E.a4 + r * r * E.a2 + r * r * r - t * E.a3 - t * t - r * t * E.a1⟩

/-- 4 disc in terms of b2, b4, b6 (4 b8 = b2 b6 - b4^2). -/
def d4 (b2 b4 b6 : Int) : Int := -(b2 * b2 * (b2 * b6 - b4 * b4)) - 32 * (b4 * b4 * b4) - 108 * (b6 * b6) + 36 * (b2 * b4 * b6)

/-- **4 b8 = b2 b6 - b4^2.** -/
theorem b8_rel (E : WCurve) : 4 * b8 E = b2 E * b6 E - b4 E * b4 E := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := E
  dsimp only [b2, b4, b6, b8]
  lib_int

/-- **4 disc E = d4 (b2, b4, b6)** (the b-invariants as atoms). -/
theorem four_disc (E : WCurve) : 4 * disc E = d4 (b2 E) (b4 E) (b6 E) := by
  have h := b8_rel E
  show 4 * (-(b2 E * b2 E * b8 E) - 8 * (b4 E * b4 E * b4 E) - 27 * (b6 E * b6 E) + 9 * (b2 E * b4 E * b6 E))
    = d4 (b2 E) (b4 E) (b6 E)
  revert h
  generalize b2 E = B2
  generalize b4 E = B4
  generalize b6 E = B6
  generalize b8 E = B8
  intro h
  have e : 4 * (-(B2 * B2 * B8) - 8 * (B4 * B4 * B4) - 27 * (B6 * B6) + 9 * (B2 * B4 * B6))
      = d4 B2 B4 B6 + B2 * B2 * ((B2 * B6 - B4 * B4) - 4 * B8) := by
    dsimp only [d4]
    lib_int
  rw [e, ← h]
  have z : ∀ x y w : Int, x + y * (w - w) = x := fun x y w => by lib_int
  exact z _ _ _

/-- The open cell: d4 is invariant under the r-shift b2 -> b2 + 12 r, b4 -> b4 + r b2 + 6 r^2,
  b6 -> b6 + 2 r b4 + r^2 b2 + 4 r^3 (an identity of integer polynomials with coefficients up to 12^6). -/
def D4Shift : Prop := ∀ b2 b4 b6 r : Int,
  d4 (b2 + 12 * r) (b4 + r * b2 + 6 * (r * r)) (b6 + 2 * r * b4 + r * r * b2 + 4 * (r * r * r)) = d4 b2 b4 b6

theorem b2_rst (E : WCurve) (r s t : Int) : b2 (rst E r s t) = b2 E + 12 * r := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := E
  dsimp only [b2, rst]
  lib_int

theorem b4_rst (E : WCurve) (r s t : Int) : b4 (rst E r s t) = b4 E + r * b2 E + 6 * (r * r) := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := E
  dsimp only [b2, b4, rst]
  lib_int

theorem b6_rst (E : WCurve) (r s t : Int) :
    b6 (rst E r s t) = b6 E + 2 * r * b4 E + r * r * b2 E + 4 * (r * r * r) := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := E
  dsimp only [b2, b4, b6, rst]
  lib_int

/-- 4 x = 4 y gives x = y. -/
theorem cancel4 (x y : Int) (h : 4 * x = 4 * y) : x = y := by
  have e : 4 * (x - y) = 0 := by
    have e1 : 4 * (x - y) = 4 * x - 4 * y := by lib_int
    rw [e1, h]
    lib_int
  cases LibInt.int_noZD 4 (x - y) e with
  | inl h4 => exact absurd (Int.ofNat.inj h4) (fun h => Nat.noConfusion h)
  | inr h0 =>
    have e2 : x = (x - y) + y := by lib_int
    rw [e2, h0]
    show (0 : Int) + y = y
    lib_int

/-- **The translation does not change the discriminant.** -/
theorem disc_rst (hs : D4Shift) (E : WCurve) (r s t : Int) : disc (rst E r s t) = disc E := by
  apply cancel4
  rw [four_disc, four_disc, b2_rst, b4_rst, b6_rst, hs]

/-- The coefficients scaled by u, u^2, u^3, u^4, u^6. -/
def sc (E : WCurve) (u : Int) : WCurve :=
  ⟨u * E.a1, u * u * E.a2, u * u * u * E.a3, u * u * u * u * E.a4, u * u * u * u * u * u * E.a6⟩

theorem b2_sc (E : WCurve) (u : Int) : b2 (sc E u) = u * u * b2 E := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := E
  dsimp only [b2, sc]
  lib_int

theorem b4_sc (E : WCurve) (u : Int) : b4 (sc E u) = u * u * u * u * b4 E := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := E
  dsimp only [b4, sc]
  lib_int

theorem b6_sc (E : WCurve) (u : Int) : b6 (sc E u) = u * u * u * u * u * u * b6 E := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := E
  dsimp only [b6, sc]
  lib_int

/-- **d4 is homogeneous of weight 12.** -/
theorem d4_scale (b2 b4 b6 u : Int) :
    d4 (u * u * b2) (u * u * u * u * b4) (u * u * u * u * u * u * b6) = u * u * u * u * u * u * (u * u * u * u * u * u) * d4 b2 b4 b6 := by
  dsimp only [d4]
  lib_int

/-- **Scaling multiplies the discriminant by u^12.** -/
theorem disc_scale (E : WCurve) (u : Int) :
    disc (sc E u) = u * u * u * u * u * u * (u * u * u * u * u * u) * disc E := by
  apply cancel4
  rw [four_disc, b2_sc, b4_sc, b6_sc, d4_scale]
  have e : ∀ x y : Int, 4 * (x * y) = x * (4 * y) := fun x y => by lib_int
  rw [e, four_disc]

/-- **u^12 disc E' = disc E for an integral change of variables.** -/
theorem disc_iso (hs : D4Shift) (E' E : WCurve) (u r s t : Int)
    (h1 : u * E'.a1 = E.a1 + 2 * s)
    (h2 : u * u * E'.a2 = E.a2 - s * E.a1 + 3 * r - s * s)
    (h3 : u * u * u * E'.a3 = E.a3 + r * E.a1 + 2 * t)
    (h4 : u * u * u * u * E'.a4 = E.a4 - s * E.a3 + 2 * r * E.a2 - (t + r * s) * E.a1 + 3 * r * r - 2 * s * t)
    (h6 : u * u * u * u * u * u * E'.a6 =
      E.a6 + r * E.a4 + r * r * E.a2 + r * r * r - t * E.a3 - t * t - r * t * E.a1) :
    u * u * u * u * u * u * (u * u * u * u * u * u) * disc E' = disc E := by
  have e : sc E' u = rst E r s t := by
    show (⟨u * E'.a1, u * u * E'.a2, u * u * u * E'.a3, u * u * u * u * E'.a4, u * u * u * u * u * u * E'.a6⟩ : WCurve)
      = ⟨E.a1 + 2 * s, E.a2 - s * E.a1 + 3 * r - s * s, E.a3 + r * E.a1 + 2 * t,
         E.a4 - s * E.a3 + 2 * r * E.a2 - (t + r * s) * E.a1 + 3 * r * r - 2 * s * t,
         E.a6 + r * E.a4 + r * r * E.a2 + r * r * r - t * E.a3 - t * t - r * t * E.a1⟩
    rw [h1, h2, h3, h4, h6]
  rw [← disc_scale E' u, e, disc_rst hs]

end DiscIso

#print axioms DiscIso.rst
#print axioms DiscIso.d4
#print axioms DiscIso.four_disc
#print axioms DiscIso.D4Shift
#print axioms DiscIso.b8_rel
#print axioms DiscIso.b2_rst
#print axioms DiscIso.b4_rst
#print axioms DiscIso.b6_rst
#print axioms DiscIso.cancel4
#print axioms DiscIso.disc_rst
#print axioms DiscIso.sc
#print axioms DiscIso.b2_sc
#print axioms DiscIso.b4_sc
#print axioms DiscIso.b6_sc
#print axioms DiscIso.d4_scale
#print axioms DiscIso.disc_scale
#print axioms DiscIso.disc_iso
