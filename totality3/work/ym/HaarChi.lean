/-
  ym/HaarChi — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 34b): the moments of the unit sphere and the characters
  of SU(2).  A polynomial p in the trace y = 2 x₀ is a polynomial on the quaternions, and its moment is the Haar integral of ym/SU2Haar.
    mom_b     2^j ∫ x₀^j is the Haar moment of the j-th power of the trace
    Cg, Cp    the polynomial p(2 x₀)
    ev_Cp     its values
    mo_Cp     **its moment is SU2Haar.I p**
    orth      **so the characters are orthonormal for the moments**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ConjAvg
import ym.PeakSU2

namespace HaarChi

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.AltFact Open.YangMillsC.HaarScale Open.YangMillsC.GaussRotS SphPos LeftInv SphStrict SU2Char
open PeakSU2 (zs bs bs_step cnt0 cntS zs_mem)

def two : Q := ratR.add ratR.one ratR.one
def pw (y : Q) : Nat → Q
  | 0 => ratR.one
  | m + 1 => ratR.mul y (pw y m)

/-- **the moments of x₀ and the walks** -/
theorem mom_b : ∀ j, cN ratR (SU2Haar.mom j) = ratR.mul (pw two j) (bs j) ∧ cN ratR (SU2Haar.mom (j + 1)) = ratR.mul (pw two (j + 1)) (bs (j + 1))
  | 0 => ⟨by decide, by decide⟩
  | j + 1 => by
    obtain ⟨a, b⟩ := mom_b j
    refine ⟨b, ?_⟩
    have e := congrArg (cN ratR) (PeakMom.mom_step j)
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul, a, HaarPos.cN_q (j + 4), HaarPos.cN_q (j + 1)] at e
    have s := bs_step j
    refine ConjAvg.canc (qN (j + 4)) _ _ (qN_ne (j + 3)) (e.trans ?_)
    show _ = ratR.mul (qN (j + 4)) (ratR.mul (ratR.mul two (ratR.mul two (pw two j))) (bs (j + 2)))
    have f : cN ratR 4 = ratR.mul two two := by decide
    rw [f]
    generalize two = t
    generalize pw t j = p
    refine Eq.trans (b := ratR.mul (ratR.mul t (ratR.mul t p)) (ratR.mul (qN (j + 1)) (bs j))) ?_ ?_
    · generalize qN (j + 1) = u
      generalize bs j = v
      lib_ring
    · rw [← s]
      generalize qN (j + 4) = u
      generalize bs (j + 2) = v
      lib_ring

theorem mo_z (j : Nat) : momP [(oneQ, zs j)] = bs j := by
  show addQ (mulQ oneQ (momS3 (cntN 0 (zs j)) (cntN 1 (zs j)) (cntN 2 (zs j)) (cntN 3 (zs j)))) zeroQ = _
  rw [cnt0, cntS 0, cntS 1, cntS 2]
  show ratR.add (ratR.mul ratR.one (bs j)) ratR.zero = bs j
  generalize bs j = x
  lib_ring

/-- the polynomial y^m p(y) at y = 2 x₀ -/
def Cg : Nat → List Q → MP
  | _, [] => []
  | m, c :: p => (ratR.mul c (pw two m), zs m) :: Cg (m + 1) p
def Cp (p : List Q) : MP := Cg 0 p

theorem mo_Cg : ∀ (p : List Q) (m : Nat), momP (Cg m p) = SU2Haar.Im ratR m p
  | [], _ => rfl
  | c :: p, m => by
    show momP ((ratR.mul c (pw two m), zs m) :: Cg (m + 1) p) = ratR.add (ratR.mul c (cN ratR (SU2Haar.mom m))) (SU2Haar.Im ratR (m + 1) p)
    rw [ConjAvg.mom_co, mo_z, mo_Cg p (m + 1), (mom_b m).1]
    generalize SU2Haar.Im ratR (m + 1) p = x
    generalize pw two m = y
    generalize bs m = z
    lib_ring
/-- **the moment** -/
theorem mo_Cp (p : List Q) : momP (Cp p) = SU2Haar.I ratR p := mo_Cg p 0

theorem ev_z (ρ : Nat → Q) : ∀ m, ratR.mul (pw two m) (evMono ρ (zs m)) = pw (ratR.mul two (ρ 0)) m
  | 0 => ratR.one_mul _
  | m + 1 => by
    show ratR.mul (ratR.mul two (pw two m)) (ratR.mul (ρ 0) (evMono ρ (zs m))) = ratR.mul (ratR.mul two (ρ 0)) (pw (ratR.mul two (ρ 0)) m)
    rw [← ev_z ρ m]
    generalize two = t
    generalize pw t m = y
    generalize evMono ρ (zs m) = z
    lib_ring

theorem ev_Cg (ρ : Nat → Q) : ∀ (p : List Q) (m : Nat), evP ρ (Cg m p) = ratR.mul (pw (ratR.mul two (ρ 0)) m) (SU2Char.ev ratR p (ratR.mul two (ρ 0)))
  | [], m => by
    show ratR.zero = ratR.mul _ ratR.zero
    generalize pw (ratR.mul two (ρ 0)) m = x
    lib_ring
  | c :: p, m => by
    show ratR.add (ratR.mul (ratR.mul c (pw two m)) (evMono ρ (zs m))) (evP ρ (Cg (m + 1) p)) = ratR.mul (pw (ratR.mul two (ρ 0)) m) (ratR.add c (ratR.mul (ratR.mul two (ρ 0)) (SU2Char.ev ratR p (ratR.mul two (ρ 0)))))
    rw [ev_Cg ρ p (m + 1), show pw (ratR.mul two (ρ 0)) (m + 1) = ratR.mul (ratR.mul two (ρ 0)) (pw (ratR.mul two (ρ 0)) m) from rfl, ← ev_z ρ m]
    generalize SU2Char.ev ratR p (ratR.mul two (ρ 0)) = x
    generalize pw two m = y
    generalize evMono ρ (zs m) = z
    generalize ratR.mul two (ρ 0) = t
    lib_ring
/-- **the values** -/
theorem ev_Cp (ρ : Nat → Q) (p : List Q) : evP ρ (Cp p) = SU2Char.ev ratR p (ratR.mul two (ρ 0)) := (ev_Cg ρ p 0).trans (ratR.one_mul _)

theorem vl_Cg : ∀ (p : List Q) (m : Nat), MPIdent.VarsLt 4 (Cg m p)
  | [], _ => fun _ h => nomatch h
  | c :: p, m => fun t ht v hv => by
    cases ht with
    | head =>
      rw [zs_mem m v hv]
      decide
    | tail _ k => exact vl_Cg p (m + 1) t k v hv
theorem vl_Cp (p : List Q) : MPIdent.VarsLt 4 (Cp p) := vl_Cg p 0

theorem zs_len : ∀ m, (zs m).length = m
  | 0 => rfl
  | m + 1 => congrArg (· + 1) (zs_len m)
theorem dg_Cg (D : Nat) : ∀ (p : List Q) (m : Nat), m + p.length ≤ D + 1 → CubLink.DegLe D (Cg m p)
  | [], _, _ => fun _ h => nomatch h
  | c :: p, m, hm => fun t ht => by
    have h1 : m + 1 + p.length ≤ D + 1 := by
      rw [Nat.add_right_comm]
      exact hm
    cases ht with
    | head =>
      show (zs m).length ≤ D
      rw [zs_len]
      exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right (m + 1) p.length) h1)
    | tail _ k => exact dg_Cg D p (m + 1) h1 t k
theorem dg_Cp (D : Nat) (p : List Q) (h : p.length ≤ D + 1) : CubLink.DegLe D (Cp p) := dg_Cg D p 0 (by
  rw [Nat.zero_add]
  exact h)

/-- the product of two polynomials in the trace -/
theorem ev_mulL (y : Q) (q : List Q) : ∀ p : List Q, SU2Char.ev ratR (mulL ratR p q) y = ratR.mul (SU2Char.ev ratR p y) (SU2Char.ev ratR q y)
  | [] => by
    show ratR.zero = ratR.mul ratR.zero _
    generalize SU2Char.ev ratR q y = x
    lib_ring
  | a :: p => by
    show SU2Char.ev ratR (SU2Haar.addL ratR (SU2Haar.smulL ratR a q) (ratR.zero :: mulL ratR p q)) y = _
    rw [ev_addL, ev_smulL]
    show ratR.add _ (ratR.add ratR.zero (ratR.mul y (SU2Char.ev ratR (mulL ratR p q) y))) = ratR.mul (ratR.add a (ratR.mul y (SU2Char.ev ratR p y))) _
    rw [ev_mulL y q p]
    generalize SU2Char.ev ratR p y = u
    generalize SU2Char.ev ratR q y = v
    lib_ring

/-- **the characters are orthonormal for the moments** -/
theorem orth (P : MP) (hP : MPIdent.VarsLt 4 P) (k n : Nat)
    (h : ∀ ρ, n4 ρ = ratR.one → evP ρ P = ratR.mul (SU2Char.ev ratR (chiC ratR k) (ratR.mul two (ρ 0))) (SU2Char.ev ratR (chiC ratR n) (ratR.mul two (ρ 0)))) :
    momP P = cN ratR (SU2Haar.dl n k) := by
  refine (LeftInv.mom_unit P (Cp (mulL ratR (chiC ratR k) (chiC ratR n))) hP (vl_Cp _) (fun ρ hρ => ?_)).trans ((mo_Cp _).trans (orthogonality ratR k n))
  rw [h ρ hρ, ev_Cp, ev_mulL]

end HaarChi

#print axioms HaarChi.mom_b
#print axioms HaarChi.mo_Cp
#print axioms HaarChi.ev_Cp
#print axioms HaarChi.orth
