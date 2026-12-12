/-
  lang/HermOneB — T51 / G4 (b1) at all n, (sw2b′) minimum-1 case assembled: **a positive binary Hermitian form of
  determinant 1 over O = ℤ[θ] that takes the value 1 is equivalent to N(α) + N(β)**: with H(u) = 1, the Bezout
  relation of lang/HermOne gives w with u₁ w₂ − u₂ w₁ = 1; lang/HermChange.det gives H(w) − N B(u, w) = 1 and
  HermChange.value + lang/HermTrans.complete give
    H(x u + y w) = N(x + B y) + N(y).
    complete'  H_(1, b, c)(α, β) = N(α + b β) + (c − N b) N β
    one_class  the statement above
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.HermOne
import lang.HermChange
import lang.HermTrans
import lib.IntRing
import lib.RingTac

namespace HermOneB

open Euc11 (en)
open HermRed (ml cj tr)
open HermChange (Hi add sub B)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem complete' (b : Int × Int) (c : Int) (α β : Int × Int) :
    Hi 1 b c α β = en (add α (ml b β)) + (c - en b) * en β := by
  have h := HermTrans.complete α.1 α.2 β.1 β.2 b.1 b.2 c
  refine Eq.trans ?_ (h.trans rfl)
  show (1 : Int) * en α + tr (ml (cj α) (ml b β)) + c * en β = _
  rw [show (1 : Int) * en α = en α by generalize en α = E; lib_int]
  rfl

theorem one_class (a0 c : Nat) (b u1 u2 : Int × Int) (hE : ((a0 + 1 : Nat) : Int) * ((c : Nat) : Int) - en b = 1)
    (hu : HermRed.H (a0 + 1) b c u1 u2 = 1) :
    ∃ w1 w2 Bv : Int × Int, ∀ x y : Int × Int,
      Hi ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) (add (ml x u1) (ml y w1)) (add (ml x u2) (ml y w2))
        = en (add x (ml Bv y)) + en y := by
  obtain ⟨s, t, hst⟩ := HermOne.one_basis a0 c b u1 u2 hE hu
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
  have hu' : Hi ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) u1 u2 = 1 := (HermChange.H_eq (a0 + 1) c b u1 u2).symm.trans hu
  have hd := HermChange.det ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) u1 u2 (-t.1, -t.2) s
  rw [hu', hdet, hE] at hd
  refine ⟨(-t.1, -t.2), s, B ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) u1 u2 (-t.1, -t.2) s, fun x y => ?_⟩
  rw [← HermChange.value, hu', complete']
  generalize Hi ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) (-t.1, -t.2) s = W at hd ⊢
  generalize B ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) u1 u2 (-t.1, -t.2) s = Bv at hd ⊢
  have hW : W - en Bv = 1 := by
    have e : en ((1 : Int), (0 : Int)) * 1 = 1 := rfl
    rw [e] at hd
    exact (show W - en Bv = 1 * W - en Bv by generalize en Bv = N; lib_int).trans hd
  rw [hW]
  generalize en (add x (ml Bv y)) = P
  generalize en y = Q
  lib_int

end HermOneB

#print axioms HermOneB.complete'
#print axioms HermOneB.one_class
