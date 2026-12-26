/-
  hodge/UpLoL.lean — HODGE goal HC-T1c-f2c (xvii) (uniform injectivity, upper/lower, the limit): for e > 0 put
  δ = e/16^3. If the lines of the simplex maps sigMap s t (s upper) and sigMap s' t' (s' lower) make an angle <= δ
  in the limit (Open.HodgeF.AngleLe), then at one index the angle is <= 2δ and hodge/UpLoPair.up_lo gives points
  of |K| within 4 (300 (2δ)) = 2400 δ <= e.
    close_mono    CloseL with a bound d gives CloseL with any bound d' >= d
    hx_g, hr_g, zero_g, main_g   the ring identities over a generic commutative ring (no numeral is evaluated)
    num_le        1 - 2400/16^3 >= 0 from 16 c16 = 1 by a sum of squares
    bound_le      e - 2400 e/16^3 >= 0 (the constant 300 and 1/16 as atoms)
    up_lo_lim     the statement
  Lean 4 core plus hodge/UpLoPair, hodge/LoLoL, hodge/QLe. Proofs by hand.
-/
import hodge.UpLoPair
import hodge.LoLoL
import hodge.QLe

namespace UpLoL
open DetChain Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox QBle LibRing QAbs KPtUp P1OctC1

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "k2" => A ratR.one ratR.one
local notation "k3" => A (A ratR.one ratR.one) ratR.one
local notation "K100" => M (A (A k2 k3) (A k2 k3)) (A (A k2 k3) (A k2 k3))

/-- **A larger bound.** -/
theorem close_mono (s t : List Q) (d d' : Q) (h : CloseL s t d) (hd : ratPos.nn (A d' (N d))) : CloseL s t d' := by
  intro i hi
  have x := QLe.nn_sub_of_le (h i hi)
  apply QLe.le_of_nn_sub
  generalize absQ (subQ (nthD s i zeroQ) (nthD t i zeroQ)) = z at x ⊢
  exact PpLip.nn_eq (by show A d' (N z) = A (A d' (N d)) (A d (N z)); lib_ring) (ratPos.nn_add _ _ hd x)

/-- **16 c = 10 c + 6 c** (over any commutative ring). -/
theorem hx_g {R : Type} (K : CRing R) (c : R) : K.add (K.mul (K.add (K.add (K.add (K.one) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one))) (K.add (K.add (K.one) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one)))) (c)) (K.mul (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one))) (c)) = K.mul (K.add (K.add (K.add (K.add (K.one) (K.one)) (K.add (K.one) (K.one))) (K.add (K.add (K.one) (K.one)) (K.add (K.one) (K.one)))) (K.add (K.add (K.add (K.one) (K.one)) (K.add (K.one) (K.one))) (K.add (K.add (K.one) (K.one)) (K.add (K.one) (K.one))))) (c) := by
  lib_ring

/-- **(1 - 6 c) - t c = 1 - (t c + 6 c)** (over any commutative ring). -/
theorem hr_g {R : Type} (K : CRing R) (t c : R) : K.add (K.add (K.one) (K.neg (K.mul (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one))) (c)))) (K.neg (K.mul (t) (c))) = K.add (K.one) (K.neg (K.add (K.mul (t) (c)) (K.mul (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one))) (c)))) := by
  lib_ring

/-- **1 - 1 = 0** (over any commutative ring). -/
theorem zero_g {R : Type} (K : CRing R) : K.add (K.one) (K.neg (K.one)) = K.zero := by
  lib_ring

/-- **1 - 24 t^2 c^3 = (1 - d)^2 + 2 d r + 2 x d (6 c + r), x = t c, d = 12 c, r = 1 - 6 c - x**
  (over any commutative ring). -/
theorem main_g {R : Type} (K : CRing R) (t c : R) : K.add (K.one) (K.neg (K.mul (K.add (K.add (K.mul (K.add (K.add (K.one) (K.one)) (K.one)) (K.mul (t) (t))) (K.mul (K.add (K.add (K.one) (K.one)) (K.one)) (K.mul (t) (t)))) (K.add (K.mul (K.add (K.add (K.one) (K.one)) (K.one)) (K.mul (t) (t))) (K.mul (K.add (K.add (K.one) (K.one)) (K.one)) (K.mul (t) (t))))) (K.add (K.mul (K.mul (c) (c)) (c)) (K.mul (K.mul (c) (c)) (c))))) = K.add (K.add (K.mul (K.add (K.one) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one))) (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one)))) (c)))) (K.add (K.one) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one))) (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one)))) (c))))) (K.mul (K.mul (K.add (K.one) (K.one)) (K.mul (K.add (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one))) (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one)))) (c))) (K.add (K.add (K.one) (K.neg (K.mul (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one))) (c)))) (K.neg (K.mul (t) (c)))))) (K.mul (K.mul (K.mul (K.add (K.one) (K.one)) (K.mul (t) (c))) (K.mul (K.add (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one))) (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one)))) (c))) (K.add (K.mul (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one))) (c)) (K.add (K.add (K.one) (K.neg (K.mul (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (K.add (K.one) (K.one)) (K.one))) (c)))) (K.neg (K.mul (t) (c)))))) := by
  lib_ring

/-- **1 - 2400 c^3 >= 0 for c = 1/16** (the identities over a generic ring, then at Q). -/
theorem num_le : ratPos.nn (A ratR.one (N (M (A (A (M k3 K100) (M k3 K100)) (A (M k3 K100) (M k3 K100)))
    (A (M (M c16 c16) c16) (M (M c16 c16) c16))))) := by
  have u := UpUpL.s16_c16
  rw [← f8v, ← f4v] at u
  have hc := c16_nn
  have h0 : ratPos.nn ratR.zero := ⟨0, rfl⟩
  have h1 : ratPos.nn ratR.one := ⟨1, rfl⟩
  have h2 : ratPos.nn k2 := ratPos.nn_add _ _ h1 h1
  have h3 : ratPos.nn k3 := ratPos.nn_add _ _ h2 h1
  have h6 : ratPos.nn (A k3 k3) := ratPos.nn_add _ _ h3 h3
  have ht : ratPos.nn (A (A k2 k3) (A k2 k3)) := ratPos.nn_add _ _ (ratPos.nn_add _ _ h2 h3) (ratPos.nn_add _ _ h2 h3)
  have hx : A (M (A (A k2 k3) (A k2 k3)) c16) (M (A k3 k3) c16) = ratR.one := (hx_g ratR c16).trans u
  clear u
  revert hc ht hx
  generalize c16 = c
  generalize A (A k2 k3) (A k2 k3) = t
  intro hc ht hx
  have hr : A (A ratR.one (N (M (A k3 k3) c))) (N (M t c)) = ratR.zero := by
    rw [hr_g ratR t c, hx]
    exact zero_g ratR
  have hd : ratPos.nn (M (A (A k3 k3) (A k3 k3)) c) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ h6 h6) hc
  have hxn : ratPos.nn (M t c) := ratPos.nn_mul _ _ ht hc
  rw [main_g ratR t c]
  rw [hr]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ h2 hd) h0))
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ h2 hxn) hd) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h6 hc) h0))

/-- **2400 e/16^3 <= e.** -/
theorem bound_le (e : Q) (he : ratPos.nn e) :
    ratPos.nn (A e (N (A (A (M (M k3 K100) (A (M (M (M e c16) c16) c16) (M (M (M e c16) c16) c16)))
      (M (M k3 K100) (A (M (M (M e c16) c16) c16) (M (M (M e c16) c16) c16))))
      (A (M (M k3 K100) (A (M (M (M e c16) c16) c16) (M (M (M e c16) c16) c16)))
      (M (M k3 K100) (A (M (M (M e c16) c16) c16) (M (M (M e c16) c16) c16))))))) := by
  have h := num_le
  revert h
  generalize M k3 K100 = K
  generalize c16 = c
  intro h
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ he h)

/-- **Upper/lower uniform injectivity in the limit.** -/
theorem up_lo_lim (e : Q) (he : PosQ e) : ∃ δ, PosQ δ ∧ ∀ s s' t t', s ∈ UpUpA.upS → s' ∈ LoLoA.loS →
    InSimplex (s.length - 1) t → InSimplex (s'.length - 1) t' →
    AngleLe (sigMap s t) (sigMap s' t') δ → CloseL (kPoint 6 s t) (kPoint 6 s' t') e := by
  have hδ : PosQ (mulQ (mulQ (mulQ e c16) c16) c16) := de_pos _ (de_pos _ (de_pos e he))
  refine ⟨mulQ (mulQ (mulQ e c16) c16) c16, hδ, ?_⟩
  intro s s' t t' hs hs' ht ht' hA
  obtain ⟨N0, hN⟩ := hA _ hδ
  have h1 := hN N0 (Nat.le_refl N0)
  rw [UpUpL.sig_up s hs t N0, LoLoL.sig_lo s' hs' t' N0] at h1
  have hd : ratPos.nn (mulQ (mulQ (mulQ e c16) c16) c16) := TriangPt0.nn_of_pos _ hδ
  have c := UpLoPair.up_lo s s' hs hs' t t' ht ht' _ (ratPos.nn_add _ _ hd hd) h1
  exact close_mono _ _ _ _ c (bound_le e (TriangPt0.nn_of_pos _ he))

end UpLoL

#print axioms UpLoL.close_mono
#print axioms UpLoL.hx_g
#print axioms UpLoL.hr_g
#print axioms UpLoL.zero_g
#print axioms UpLoL.main_g
#print axioms UpLoL.num_le
#print axioms UpLoL.bound_le
#print axioms UpLoL.up_lo_lim
