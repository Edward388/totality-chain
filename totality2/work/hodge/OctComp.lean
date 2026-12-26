/-
  hodge/OctComp.lean — HODGE goal HC-T1d-2c-6b (the factor maps in the form of hodge/LipProd): for every octahedral
  simplex s of P^1 with at most five vertices and each coordinate i <= 1, the rational coordinate fv s i of the map and
  fd s i b of its derivative (map_eq, der_eq: sigMap and sigDer are these, as constant sequences) satisfy
      a value bound X and a derivative bound D, uniform over the simplex and over b < d     (bd_val, bd_der)
      the quadratic remainder bound |rem| <= 16 h^2                                          (rem_on)
  from hodge/UnifBd.unif_bd with hodge/OctSmoothL.map_uc, der_uc, and the exact remainders hodge/P1OctRem.rem_lo1,
  rem_lo2, rem_up1, rem_up2 with the boxes hodge/P1OctBox.box_lo1, box_lo2.
    fv, fd, map_eq, der_eq, L16, l16_sq, rem1_alg, rem2_alg, rem0_alg, rem_on, ev_cst, bd_grow, bd_all, bd_val, bd_der
  Lean 4 core plus hodge/LipProd, hodge/OctSmoothL, hodge/UnifBd, hodge/P1OctC1. Proofs by hand.
-/
import hodge.LipProd
import hodge.OctSmoothL
import hodge.UnifBd
import hodge.P1OctC1

namespace OctComp
open Open.HodgeF LibRat Open.RQ LibRing P1Oct P1OctMap P1OctBump P1OctRem P1OctBox P1OctC1 GridBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F4" => A (A ratR.one ratR.one) (A ratR.one ratR.one)
local notation "F8" => A F4 F4

/-- Coordinate i of the octahedral map, as a rational complex number. -/
def fv (s : Simp) (i : Nat) (t : List Q) : GQ :=
  nthD (cond (south s) (loL (qOf s t) (mOf s t)) (upL (qOf s t) (mOf s t))) i gzero

/-- Coordinate i of its derivative in direction b. -/
def fd (s : Simp) (i : Nat) (b : Nat) (t : List Q) : GQ :=
  nthD (cond (south s) (loD (qOf s t) (dq s b) (mOf s t) (dm s b)) (upD (qOf s t) (dq s b) (mOf s t) (dm s b))) i gzero

theorem map_eq (s : Simp) (t : List Q) (i : Nat) (hi : i ≤ 1) : nthD (sigMap s t) i zeroC = cst (fv s i t) := by
  cases lt2_cases i hi with
  | inl h0 =>
    rw [h0]
    unfold sigMap fv
    cases south s <;> rfl
  | inr h1 =>
    rw [h1]
    unfold sigMap fv
    cases south s <;> rfl

theorem der_eq (s : Simp) (b : Nat) (t : List Q) (i : Nat) (hi : i ≤ 1) :
    nthD (sigDer s b t) i zeroC = cst (fd s i b t) := by
  cases lt2_cases i hi with
  | inl h0 =>
    rw [h0]
    unfold sigDer fd
    cases south s <;> rfl
  | inr h1 =>
    rw [h1]
    unfold sigDer fd
    cases south s <;> rfl

/-- The remainder constant 16. -/
def L16 : Q := M F4 F4

theorem l16_sq : M L16 L16 = big := by
  show M (M F4 F4) (M F4 F4) = M F4 (M F8 F8)
  lib_ring

theorem rem1_alg (x G : Q) (hG : ratPos.nn (A big (N G))) :
    ratPos.nn (A (M (M L16 x) (M L16 x)) (N (M (M x x) G))) := by
  have e : A (M (M L16 x) (M L16 x)) (N (M (M x x) G)) = M (M x x) (A (M L16 L16) (N G)) := by
    generalize L16 = l
    lib_ring
  rw [e, l16_sq]
  exact ratPos.nn_mul _ _ (ratPos.nn_sq x) hG

theorem rem2_alg (x D : Q) (hG : ratPos.nn (A big (N (A (M D D) (M ratR.zero ratR.zero))))) :
    ratPos.nn (A (M (M L16 x) (M L16 x)) (N (A (M (M x D) (M x D)) (M (M x ratR.zero) (M x ratR.zero))))) := by
  have e : A (M (M L16 x) (M L16 x)) (N (A (M (M x D) (M x D)) (M (M x ratR.zero) (M x ratR.zero))))
      = M (M x x) (A (M L16 L16) (N (A (M D D) (M ratR.zero ratR.zero)))) := by
    generalize L16 = l
    lib_ring
  rw [e, l16_sq]
  exact ratPos.nn_mul _ _ (ratPos.nn_sq x) hG

theorem rem0_alg (x : Q) :
    ratPos.nn (A (M (M L16 x) (M L16 x)) (N (A (M ratR.zero ratR.zero) (M ratR.zero ratR.zero)))) := by
  have e : A (M (M L16 x) (M L16 x)) (N (A (M ratR.zero ratR.zero) (M ratR.zero ratR.zero))) = M (M L16 x) (M L16 x) := by
    generalize L16 = l
    lib_ring
  rw [e]
  exact ratPos.nn_sq _

/-- **The quadratic remainder bound 16 h^2 for each coordinate.** -/
theorem rem_on (s : Simp) (i : Nat) (hi : i ≤ 1) : LipProd.RemOn (s.length - 1) (fv s i) (fd s i) L16 := by
  intro t b h hb ht _
  have hl : (dropN 1 s).length = t.length := (len_drop1 s).trans ht.1.symm
  have hbt : b < t.length := by rw [ht.1]; exact hb
  cases lt2_cases i hi with
  | inl i0 =>
    rw [i0]
    cases hS : south s with
    | true =>
      have e : LipProd.rem (fv s 0) (fd s 0) t b h
          = gscale (mulQ h h) (gscale (addQ (dm s b) (dm s b)) (gconj (dq s b))) := by
        unfold LipProd.rem fv fd
        rw [hS, q_bump s t b h hbt hl, m_bump s t b h hbt hl]
        exact rem_lo1 (qOf s t) (dq s b) (mOf s t) (dm s b) h
      rw [e, gn_scale]
      exact rem1_alg (M h h) _ (box_lo1 s b)
    | false =>
      have e : LipProd.rem (fv s 0) (fd s 0) t b h = gzero := by
        unfold LipProd.rem fv fd
        rw [hS]
        exact rem_up1 h
      rw [e]
      exact rem0_alg (M h h)
  | inr i1 =>
    rw [i1]
    cases hS : south s with
    | true =>
      have e : LipProd.rem (fv s 1) (fd s 1) t b h
          = (mulQ (mulQ h h) (addQ (gnorm2 (dq s b)) (gnorm2 (dq s b))), mulQ (mulQ h h) zeroQ) := by
        unfold LipProd.rem fv fd
        rw [hS, q_bump s t b h hbt hl, m_bump s t b h hbt hl]
        exact rem_lo2 (qOf s t) (dq s b) (mOf s t) (dm s b) h
      rw [e]
      exact rem2_alg (M h h) _ (box_lo2 s b)
    | false =>
      have e : LipProd.rem (fv s 1) (fd s 1) t b h = gzero := by
        unfold LipProd.rem fv fd
        rw [hS, q_bump s t b h hbt hl]
        exact rem_up2 (qOf s t) (dq s b) h
      rw [e]
      exact rem0_alg (M h h)

theorem len_der (s : Simp) (b : Nat) (t : List Q) : (sigDer s b t).length = 2 := by
  unfold sigDer
  cases south s <;> rfl

/-- An eventual bound of a constant sequence is a bound. -/
theorem ev_cst (x : GQ) (B : Q) (h : EvBd (cst x) B) : ratPos.nn (A (M B B) (N (gnorm2 x))) := by
  obtain ⟨K, hK⟩ := h
  exact hK K (Nat.le_refl K)

/-- A bound stays a bound when a nonnegative amount is added. -/
theorem bd_grow (B C G : Q) (hB : ratPos.nn B) (hC : ratPos.nn C) (h : ratPos.nn (A (M B B) (N G))) :
    ratPos.nn (A (M (A B C) (A B C)) (N G)) := by
  have e : A (M (A B C) (A B C)) (N G) = A (A (M B B) (N G)) (A (M C C) (A (M B C) (M B C))) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ h (ratPos.nn_add _ _ (ratPos.nn_sq C)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hB hC) (ratPos.nn_mul _ _ hB hC)))

/-- Finitely many bounds give one bound. -/
theorem bd_all (P : Nat → Q → Prop) (hmono : ∀ b B C, ratPos.nn B → ratPos.nn C → P b B → P b (A B C))
    (hmono' : ∀ b B C, ratPos.nn B → ratPos.nn C → P b C → P b (A B C))
    (hex : ∀ b, ∃ B, ratPos.nn B ∧ P b B) : ∀ d, ∃ B, ratPos.nn B ∧ ∀ b, b < d → P b B
  | 0 => ⟨M ratR.zero ratR.zero, ratPos.nn_sq _, fun _ hb => absurd hb (Nat.not_lt_zero _)⟩
  | d + 1 => by
    obtain ⟨B, hB, hP⟩ := bd_all P hmono hmono' hex d
    obtain ⟨C, hC, hQ⟩ := hex d
    refine ⟨A B C, ratPos.nn_add _ _ hB hC, fun b hb => ?_⟩
    cases Nat.lt_or_ge b d with
    | inl h => exact hmono b B C hB hC (hP b h)
    | inr h =>
      have e : b = d := Nat.le_antisymm (Nat.le_of_lt_succ hb) h
      rw [e]
      exact hmono' d B C hB hC hQ

/-- **A value bound for both coordinates.** -/
theorem bd_val (s : Simp) (hs : s.length ≤ 5) :
    ∃ X, ratPos.nn X ∧ ∀ i, i ≤ 1 → LipProd.BdOn (s.length - 1) (fv s i) X := by
  obtain ⟨B, hB, hb⟩ := UnifBd.unif_bd _ _ _ (OctSmoothL.map_uc s hs)
  refine ⟨B, hB, fun i hi t ht => ?_⟩
  have e := hb t ht i (by rw [len_sig]; exact Nat.lt_succ_of_le hi)
  rw [map_eq s t i hi] at e
  exact ev_cst _ _ e

/-- **A derivative bound for both coordinates and every direction.** -/
theorem bd_der (s : Simp) (hs : s.length ≤ 5) :
    ∃ D, ratPos.nn D ∧ ∀ b, b < s.length - 1 → ∀ i, i ≤ 1 → LipProd.BdOn (s.length - 1) (fd s i b) D := by
  refine bd_all (fun b D => ∀ i, i ≤ 1 → LipProd.BdOn (s.length - 1) (fd s i b) D) ?_ ?_ ?_ (s.length - 1)
  · intro b B C hB hC h i hi t ht
    exact bd_grow B C _ hB hC (h i hi t ht)
  · intro b B C hB hC h i hi t ht
    have e : A B C = A C B := by lib_ring
    rw [e]
    exact bd_grow C B _ hC hB (h i hi t ht)
  · intro b
    obtain ⟨B, hB, hb⟩ := UnifBd.unif_bd _ _ _ (OctSmoothL.der_uc s hs b)
    refine ⟨B, hB, fun i hi t ht => ?_⟩
    have e := hb t ht i (by rw [len_der]; exact Nat.lt_succ_of_le hi)
    rw [der_eq s b t i hi] at e
    exact ev_cst _ _ e

end OctComp

#print axioms OctComp.fv
#print axioms OctComp.fd
#print axioms OctComp.map_eq
#print axioms OctComp.der_eq
#print axioms OctComp.L16
#print axioms OctComp.l16_sq
#print axioms OctComp.rem1_alg
#print axioms OctComp.rem2_alg
#print axioms OctComp.rem0_alg
#print axioms OctComp.rem_on
#print axioms OctComp.len_der
#print axioms OctComp.ev_cst
#print axioms OctComp.bd_grow
#print axioms OctComp.bd_all
#print axioms OctComp.bd_val
#print axioms OctComp.bd_der
