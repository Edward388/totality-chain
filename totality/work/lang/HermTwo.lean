/-
  lang/HermTwo — T51 / G4 (b1) at all n, (sw2b′) minimum-2 case, reduction: **a positive binary Hermitian form of
  determinant 1 over O = ℤ[θ] taking the value 2 is equivalent to (2, r, W′) with 2W′ − N r = 1 and
  r ∈ {0, 1, θ, 1 − θ}** (lang/HermOne.two_basis gives the basis (u, w), lang/HermChange gives (2, B, W); the shear
  w ↦ w − λu moves B to B − 2λ, and lang/ModTwo11.red2 picks λ with B − 2λ a representative of O/2O).
    b_shift   B_(2, b, W)((1, 0), (l, 1)) = b + 2l          h_e1   H_(2, b, W)(1, 0) = 2
    det_e     det((1, 0), (l, 1)) = 1                        vec_id (x + y l) u + y w = x u + y (w + l u)
    two_class the statement
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import lang.HermOne
import lang.HermChange
import lang.ModTwo11
import lib.IntRing
import lib.RingTac

namespace HermTwo

open Euc11 (en)
open HermRed (ml cj tr)
open HermChange (Hi add sub B)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem b_shift (b : Int × Int) (W : Int) (l : Int × Int) :
    B 2 b W (1, 0) (0, 0) l (1, 0) = (b.1 + 2 * l.1, b.2 + 2 * l.2) :=
  Prod.ext (show ((((2 : Int) * (((1) + (0)) * (l.1) - 3 * ((-(0)) * (l.2)))) + (((1) + (0)) * ((b.1) * (1) - 3 * ((b.2) * (0))) - 3 * ((-(0)) * ((b.1) * (0) + (b.2) * (1) + (b.2) * (0))))) + (((0) + (0)) * (((b.1) + (b.2)) * (l.1) - 3 * ((-(b.2)) * (l.2))) - 3 * ((-(0)) * (((b.1) + (b.2)) * (l.2) + (-(b.2)) * (l.1) + (-(b.2)) * (l.2))))) + ((W) * (((0) + (0)) * (1) - 3 * ((-(0)) * (0)))) = b.1 + 2 * l.1 by lib_int)
    (show ((((2 : Int) * (((1) + (0)) * (l.2) + (-(0)) * (l.1) + (-(0)) * (l.2))) + (((1) + (0)) * ((b.1) * (0) + (b.2) * (1) + (b.2) * (0)) + (-(0)) * ((b.1) * (1) - 3 * ((b.2) * (0))) + (-(0)) * ((b.1) * (0) + (b.2) * (1) + (b.2) * (0)))) + (((0) + (0)) * (((b.1) + (b.2)) * (l.2) + (-(b.2)) * (l.1) + (-(b.2)) * (l.2)) + (-(0)) * (((b.1) + (b.2)) * (l.1) - 3 * ((-(b.2)) * (l.2))) + (-(0)) * (((b.1) + (b.2)) * (l.2) + (-(b.2)) * (l.1) + (-(b.2)) * (l.2)))) + ((W) * (((0) + (0)) * (0) + (-(0)) * (1) + (-(0)) * (0))) = b.2 + 2 * l.2 by lib_int)

theorem h_e1 (b : Int × Int) (W : Int) : Hi 2 b W (1, 0) (0, 0) = 2 :=
  show 2 * (((1 : Int)) * (1) + (1) * (0) + 3 * ((0) * (0))) + (2 * (((1) + (0)) * ((b.1) * (0) - 3 * ((b.2) * (0))) - 3 * ((-(0)) * ((b.1) * (0) + (b.2) * (0) + (b.2) * (0)))) + (((1) + (0)) * ((b.1) * (0) + (b.2) * (0) + (b.2) * (0)) + (-(0)) * ((b.1) * (0) - 3 * ((b.2) * (0))) + (-(0)) * ((b.1) * (0) + (b.2) * (0) + (b.2) * (0)))) + W * ((0) * (0) + (0) * (0) + 3 * ((0) * (0))) = 2 by lib_int

theorem det_e (l : Int × Int) : sub (ml (1, 0) (1, 0)) (ml (0, 0) l) = (1, 0) :=
  Prod.ext (show ((1 : Int) * 1 - 3 * (0 * 0)) - (0 * l.1 - 3 * (0 * l.2)) = 1 by lib_int)
    (show ((1 : Int) * 0 + 0 * 1 + 0 * 0) - (0 * l.2 + 0 * l.1 + 0 * l.2) = 0 by lib_int)

theorem add_eq (x y : Int × Int) : add x y = (𝕆).add x y := rfl

theorem one_eq : (𝕆).one = ((1, 0) : Int × Int) := rfl

theorem zero_eq : (𝕆).zero = ((0, 0) : Int × Int) := rfl

theorem vec_id (x y l u w : Int × Int) :
    add (ml (add (ml x (𝕆).one) (ml y l)) u) (ml (add (ml x (𝕆).zero) (ml y (𝕆).one)) w)
      = add (ml x u) (ml y (add w (ml l u))) := by
  repeat rw [HermOne.ml_eq]
  repeat rw [add_eq]
  lib_ring

theorem two_class (a0 c : Nat) (b u1 u2 : Int × Int) (hE : ((a0 + 1 : Nat) : Int) * ((c : Nat) : Int) - en b = 1)
    (hu : HermRed.H (a0 + 1) b c u1 u2 = 2) :
    ∃ w1 w2 r : Int × Int, ∃ W' : Int, 2 * W' - en r = 1 ∧
      (r = (0, 0) ∨ r = (1, 0) ∨ r = (0, 1) ∨ r = (1, -1)) ∧ ∀ x y : Int × Int,
      Hi ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) (add (ml x u1) (ml y w1)) (add (ml x u2) (ml y w2))
        = Hi 2 r W' x y := by
  obtain ⟨s, t, hst⟩ := HermOne.two_basis a0 c b u1 u2 hE hu
  have h1 := congrArg Prod.fst hst
  have h2 := congrArg Prod.snd hst
  change (s.1 * u1.1 + -((s.2 * u1.2 + s.2 * u1.2) + s.2 * u1.2))
      + (t.1 * u2.1 + -((t.2 * u2.2 + t.2 * u2.2) + t.2 * u2.2)) = 1 at h1
  change ((s.1 * u1.2 + s.2 * u1.1) + s.2 * u1.2) + ((t.1 * u2.2 + t.2 * u2.1) + t.2 * u2.2) = 0 at h2
  have hdet : sub (ml u1 s) (ml u2 (-t.1, -t.2)) = (1, 0) := Prod.ext
    ((show (u1.1 * s.1 - 3 * (u1.2 * s.2)) - (u2.1 * (-t.1) - 3 * (u2.2 * (-t.2)))
        = (s.1 * u1.1 + -((s.2 * u1.2 + s.2 * u1.2) + s.2 * u1.2))
          + (t.1 * u2.1 + -((t.2 * u2.2 + t.2 * u2.2) + t.2 * u2.2)) by lib_int).trans h1)
    ((show (u1.1 * s.2 + u1.2 * s.1 + u1.2 * s.2) - (u2.1 * (-t.2) + u2.2 * (-t.1) + u2.2 * (-t.2))
        = ((s.1 * u1.2 + s.2 * u1.1) + s.2 * u1.2) + ((t.1 * u2.2 + t.2 * u2.1) + t.2 * u2.2) by lib_int).trans h2)
  have hu' : Hi ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) u1 u2 = 2 :=
    (HermChange.H_eq (a0 + 1) c b u1 u2).symm.trans hu
  have hd := HermChange.det ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) u1 u2 (-t.1, -t.2) s
  rw [hu', hdet, hE] at hd
  have v1 : ∀ x y : Int × Int,
      Hi ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) (add (ml x u1) (ml y (-t.1, -t.2))) (add (ml x u2) (ml y s))
        = Hi 2 (B ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) u1 u2 (-t.1, -t.2) s)
            (Hi ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) (-t.1, -t.2) s) x y := fun x y => by
    rw [← HermChange.value, hu']
  generalize B ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) u1 u2 (-t.1, -t.2) s = Bv at hd v1
  generalize Hi ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) (-t.1, -t.2) s = W at hd v1
  have hW : 2 * W - en Bv = 1 := (show 2 * W - en Bv = 2 * W - en Bv from rfl).trans
    (hd.trans (show en ((1 : Int), (0 : Int)) * 1 = 1 from rfl))
  obtain ⟨l, r, hBv, hr⟩ := ModTwo11.red2 Bv
  have hd2 := HermChange.det 2 Bv W (1, 0) (0, 0) (-l.1, -l.2) (1, 0)
  have hshift : (Bv.1 + 2 * (-l.1, -l.2).1, Bv.2 + 2 * (-l.1, -l.2).2) = r := by
    rw [hBv]
    exact Prod.ext (show r.1 + 2 * l.1 + 2 * (-l.1) = r.1 by lib_int) (show r.2 + 2 * l.2 + 2 * (-l.2) = r.2 by lib_int)
  rw [h_e1, b_shift, det_e, hW, hshift] at hd2
  refine ⟨add (-t.1, -t.2) (ml (-l.1, -l.2) u1), add s (ml (-l.1, -l.2) u2), r,
    Hi 2 Bv W (-l.1, -l.2) (1, 0), ?_, hr, fun x y => ?_⟩
  · exact (show 2 * Hi 2 Bv W (-l.1, -l.2) (1, 0) - en r = 2 * Hi 2 Bv W (-l.1, -l.2) (1, 0) - en r from rfl).trans
      (hd2.trans (show en ((1 : Int), (0 : Int)) * 1 = 1 from rfl))
  · rw [← vec_id x y (-l.1, -l.2) u1 (-t.1, -t.2), ← vec_id x y (-l.1, -l.2) u2 s, v1,
      ← HermChange.value 2 Bv W (𝕆).one (𝕆).zero (-l.1, -l.2) (𝕆).one x y, one_eq, zero_eq, h_e1, b_shift, hshift]

end HermTwo

#print axioms HermTwo.one_eq
#print axioms HermTwo.zero_eq
#print axioms HermTwo.b_shift
#print axioms HermTwo.h_e1
#print axioms HermTwo.det_e
#print axioms HermTwo.add_eq
#print axioms HermTwo.vec_id
#print axioms HermTwo.two_class
