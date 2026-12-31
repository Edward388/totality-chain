/-
  ym/TwLift — T45, CL1-b3 (Band, large boxes, step 47m-16h): **the lowering of the step for the complex fields of a mode**.
  In each direction φ = c + i s is half the phase of the mode, d = φ² − 1, E = C + i D half the change of the background, φ' = φ Ē, and
  e = −2 i D Ē φ² the change of d as in ym/TwStep (ed).  The numbers of the mode are 2 s and 2 s', and ε = 2 D c.
    neww     d + e = φ'² − 1
    chgs     **2 s' − 2 s = − ε − 2 s (1 − C)**: to first order −ε is the change of the numbers of the mode
    fld      for the field u = i φ' p with p real: conj(e) u = −2 D p conj(φ)
    trv      conj(d + e) u = 2 s' p, so u is transverse for the new background when Σ s' p = 0
    size     |u|² = p²
    low      **|Σ conj(e) u|² ≥ (Σ ε p)²**
    gains    **for p = m' ε − (a'·ε) a' (ym/TwPola): m' |Σ conj(e) u|² ≥ X |u|²**, m' = |a'|², X = m' |ε|² − (a'·ε)², a' = 2 s'
  So the lowering 4 w |Σ conj(e) u|² of ym/TwAnti, with w the inverse of the mass m of the old background, is for the unit field along u at least
  4 w X / m', with the exact numbers 2 sin of half the phases and no error term.  In ym/TwPola.gain the number is δ = X / m² with one mass; the two
  differ by the quotient of the masses of neighbouring sites, which belongs into the constant κ there and is not inserted here.  Not treated either:
  the field u turns with the background, which changes the links of the chain (ym/TwGain), the errors of ym/TwStep and the sum along the chain.
  Over every ordered commutative ring.
  Lean 4 core only, no axioms.
-/
import ym.TwPola

namespace TwLift

open YMChain QBinom UVRec
open GaussLoss hiding dt
open TwMode (Cx cm ca cn cc cq re cxe dv ma)
open TwCurl (mo)
open TwFour (rs rs_1)
open TwVert (rl)
open TwStep (ed)
open TwAng (ip sq3)
open TwPola (dt pc xx)

variable {R : Type} (K : DetChain.CRing R)

/-- φ² − 1 -/
def dd (φ : Cx R) : Cx R := ca K (cm K φ φ) (mo K)
/-- φ Ē -/
def nw (φ : Cx R) (C D : R) : Cx R := cm K φ ⟨C, K.neg D⟩
/-- i φ' p -/
def fd (φ : Cx R) (C D p : R) : Cx R := cm K ⟨K.zero, K.one⟩ (rs K p (nw K φ C D))

section
variable (φ : Cx R) (C D p : R) (hE : K.add (K.mul C C) (K.mul D D) = K.one) (hφ : cq K φ = K.one)

include hE in
/-- **the new background** -/
theorem neww : ca K (dd K φ) (ed K C D (dd K φ)) = dd K (nw K φ C D) := by
  have a : ca K (dd K φ) (ed K C D (dd K φ)) = ca K (dd K (nw K φ C D)) (rs K (K.add K.one (K.neg (K.add (K.mul C C) (K.mul D D)))) (cm K φ φ)) := by
    cases φ
    apply cxe <;> dsimp only [dd, ed, nw, ca, cm, rs, mo, rl] <;> lib_ring
  rw [a, hE]
  cases φ
  apply cxe <;> dsimp only [dd, nw, ca, cm, rs, mo] <;> lib_ring

/-- the change of the numbers of the mode -/
theorem chgs : K.add (K.mul (tw K) (nw K φ C D).b) (K.neg (K.mul (tw K) φ.b)) =
    K.add (K.neg (K.mul (tw K) (K.mul D φ.a))) (K.neg (K.mul (K.mul (tw K) φ.b) (K.add K.one (K.neg C)))) := by
  cases φ
  dsimp only [nw, cm]
  unfold tw
  lib_ring

include hE hφ in
/-- **the coupling of the field** -/
theorem fld : cm K (cc K (ed K C D (dd K φ))) (fd K φ C D p) = ⟨K.neg (K.mul (K.mul (tw K) (K.mul D φ.a)) p), K.mul (K.mul (tw K) (K.mul D φ.b)) p⟩ := by
  have a : cm K (cc K (ed K C D (dd K φ))) (fd K φ C D p) = rs K (K.mul (K.add (K.mul C C) (K.mul D D)) (cq K φ))
      ⟨K.neg (K.mul (K.mul (tw K) (K.mul D φ.a)) p), K.mul (K.mul (tw K) (K.mul D φ.b)) p⟩ := by
    cases φ
    apply cxe <;> dsimp only [dd, ed, fd, nw, ca, cm, cc, rs, mo, rl, cq, tw] <;> lib_ring
  rw [a, hE, hφ, K.one_mul, rs_1]

include hE hφ in
theorem nw_1 : cq K (nw K φ C D) = K.one := by
  have a : cq K (nw K φ C D) = K.mul (K.add (K.mul C C) (K.mul D D)) (cq K φ) := by
    cases φ
    dsimp only [nw, cm, cq]
    lib_ring
  rw [a, hE, hφ, K.one_mul]

theorem trv_e (ψ : Cx R) (h : cq K ψ = K.one) : cm K (cc K (dd K ψ)) (cm K ⟨K.zero, K.one⟩ (rs K p ψ)) = ⟨K.mul (K.mul (tw K) ψ.b) p, K.zero⟩ := by
  have a : cm K (cc K (dd K ψ)) (cm K ⟨K.zero, K.one⟩ (rs K p ψ)) =
      ca K ⟨K.mul (K.mul (tw K) ψ.b) p, K.zero⟩ (rs K (K.mul p (K.add (cq K ψ) (K.neg K.one))) ⟨ψ.b, ψ.a⟩) := by
    cases ψ
    apply cxe <;> dsimp only [dd, ca, cm, cc, rs, mo, cq, tw] <;> lib_ring
  rw [a, h]
  cases ψ
  apply cxe <;> dsimp only [ca, rs] <;> lib_ring

include hE hφ in
/-- **transverse for the new background** -/
theorem trv : cm K (cc K (ca K (dd K φ) (ed K C D (dd K φ)))) (fd K φ C D p) = ⟨K.mul (K.mul (tw K) (nw K φ C D).b) p, K.zero⟩ := by
  rw [neww K φ C D hE]
  exact trv_e K p _ (nw_1 K φ C D hE hφ)

include hE hφ in
/-- the size -/
theorem size : cq K (fd K φ C D p) = K.mul p p := by
  have a : cq K (fd K φ C D p) = K.mul (cq K (nw K φ C D)) (K.mul p p) := by
    unfold fd
    generalize nw K φ C D = ψ
    cases ψ
    dsimp only [cm, rs, cq]
    lib_ring
  rw [a, nw_1 K φ C D hE hφ, K.one_mul]
end

section
variable (φ1 φ2 φ3 : Cx R) (C1 C2 C3 D1 D2 D3 : R)
  (h1 : cq K φ1 = K.one) (h2 : cq K φ2 = K.one) (h3 : cq K φ3 = K.one)
  (k1 : K.add (K.mul C1 C1) (K.mul D1 D1) = K.one) (k2 : K.add (K.mul C2 C2) (K.mul D2 D2) = K.one) (k3 : K.add (K.mul C3 C3) (K.mul D3 D3) = K.one)

/-- Σ conj(e) u -/
def cpl (p1 p2 p3 : R) : Cx R := dv K (ed K C1 D1 (dd K φ1)) (ed K C2 D2 (dd K φ2)) (ed K C3 D3 (dd K φ3)) (fd K φ1 C1 D1 p1) (fd K φ2 C2 D2 p2) (fd K φ3 C3 D3 p3)

/-- 2 D c -/
def ep (φ : Cx R) (D : R) : R := K.mul (tw K) (K.mul D φ.a)
/-- 2 s' -/
def an (φ : Cx R) (C D : R) : R := K.mul (tw K) (nw K φ C D).b

include h1 h2 h3 k1 k2 k3 in
theorem cpl_e (p1 p2 p3 : R) : cpl K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3 p1 p2 p3 =
    ⟨K.neg (dt K (ep K φ1 D1) (ep K φ2 D2) (ep K φ3 D3) p1 p2 p3),
     dt K (K.mul (tw K) (K.mul D1 φ1.b)) (K.mul (tw K) (K.mul D2 φ2.b)) (K.mul (tw K) (K.mul D3 φ3.b)) p1 p2 p3⟩ := by
  unfold cpl dv
  rw [fld K φ1 C1 D1 p1 k1 h1, fld K φ2 C2 D2 p2 k2 h2, fld K φ3 C3 D3 p3 k3 h3]
  apply cxe <;> dsimp only [ca, dt, ep] <;> lib_ring

include h1 h2 h3 k1 k2 k3 in
/-- **the field is transverse for the new background** -/
theorem trans (p1 p2 p3 : R) (h : dt K (an K φ1 C1 D1) (an K φ2 C2 D2) (an K φ3 C3 D3) p1 p2 p3 = K.zero) :
    dv K (ca K (dd K φ1) (ed K C1 D1 (dd K φ1))) (ca K (dd K φ2) (ed K C2 D2 (dd K φ2))) (ca K (dd K φ3) (ed K C3 D3 (dd K φ3)))
      (fd K φ1 C1 D1 p1) (fd K φ2 C2 D2 p2) (fd K φ3 C3 D3 p3) = ⟨K.zero, K.zero⟩ := by
  unfold dv
  rw [trv K φ1 C1 D1 p1 k1 h1, trv K φ2 C2 D2 p2 k2 h2, trv K φ3 C3 D3 p3 k3 h3]
  apply cxe
  · dsimp only [ca]
    rw [← h]
    unfold dt an
    lib_ring
  · dsimp only [ca]
    lib_ring

variable (O : ORing K)

include h1 h2 h3 k1 k2 k3 in
/-- **the lowering is at least that of the real numbers** -/
theorem low (p1 p2 p3 : R) : O.le (K.mul (dt K (ep K φ1 D1) (ep K φ2 D2) (ep K φ3 D3) p1 p2 p3) (dt K (ep K φ1 D1) (ep K φ2 D2) (ep K φ3 D3) p1 p2 p3))
    (cq K (cpl K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3 p1 p2 p3)) := by
  rw [cpl_e K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3 h1 h2 h3 k1 k2 k3 p1 p2 p3]
  refine of_cert K O _ _ _ (TwistGap.sq0 K O (dt K (K.mul (tw K) (K.mul D1 φ1.b)) (K.mul (tw K) (K.mul D2 φ2.b)) (K.mul (tw K) (K.mul D3 φ3.b)) p1 p2 p3)) ?_
  dsimp only [cq]
  generalize dt K (ep K φ1 D1) (ep K φ2 D2) (ep K φ3 D3) p1 p2 p3 = x
  generalize dt K (K.mul (tw K) (K.mul D1 φ1.b)) (K.mul (tw K) (K.mul D2 φ2.b)) (K.mul (tw K) (K.mul D3 φ3.b)) p1 p2 p3 = y
  lib_ring

/-- the numbers of the new background -/
def mn : R := sq3 K (an K φ1 C1 D1) (an K φ2 C2 D2) (an K φ3 C3 D3)
/-- a'·ε -/
def ae : R := dt K (an K φ1 C1 D1) (an K φ2 C2 D2) (an K φ3 C3 D3) (ep K φ1 D1) (ep K φ2 D2) (ep K φ3 D3)

include h1 h2 h3 k1 k2 k3 in
/-- **the gain of the field along p** -/
theorem gains (p1 p2 p3 : R) (e1 : p1 = pc K (mn K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3) (ae K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3) (ep K φ1 D1) (an K φ1 C1 D1))
    (e2 : p2 = pc K (mn K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3) (ae K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3) (ep K φ2 D2) (an K φ2 C2 D2))
    (e3 : p3 = pc K (mn K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3) (ae K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3) (ep K φ3 D3) (an K φ3 C3 D3)) :
    dv K (ca K (dd K φ1) (ed K C1 D1 (dd K φ1))) (ca K (dd K φ2) (ed K C2 D2 (dd K φ2))) (ca K (dd K φ3) (ed K C3 D3 (dd K φ3)))
      (fd K φ1 C1 D1 p1) (fd K φ2 C2 D2 p2) (fd K φ3 C3 D3 p3) = ⟨K.zero, K.zero⟩ ∧
    O.le (K.mul (xx K (an K φ1 C1 D1) (an K φ2 C2 D2) (an K φ3 C3 D3) (ep K φ1 D1) (ep K φ2 D2) (ep K φ3 D3))
        (ma K (fd K φ1 C1 D1 p1) (fd K φ2 C2 D2 p2) (fd K φ3 C3 D3 p3)))
      (K.mul (mn K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3) (cq K (cpl K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3 p1 p2 p3))) := by
  have o := TwPola.orth K (an K φ1 C1 D1) (an K φ2 C2 D2) (an K φ3 C3 D3) (ep K φ1 D1) (ep K φ2 D2) (ep K φ3 D3)
  have l := TwPola.leng K (an K φ1 C1 D1) (an K φ2 C2 D2) (an K φ3 C3 D3) (ep K φ1 D1) (ep K φ2 D2) (ep K φ3 D3)
  have x := TwPola.along K (an K φ1 C1 D1) (an K φ2 C2 D2) (an K φ3 C3 D3) (ep K φ1 D1) (ep K φ2 D2) (ep K φ3 D3)
  unfold mn ae at e1 e2 e3
  rw [← e1, ← e2, ← e3] at o l x
  refine ⟨trans K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3 h1 h2 h3 k1 k2 k3 p1 p2 p3 o, ?_⟩
  have q := low K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3 h1 h2 h3 k1 k2 k3 O p1 p2 p3
  rw [x] at q
  have m0 : O.le K.zero (mn K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3) := nn_add K O _ _ (TwistGap.sq0 K O _) (nn_add K O _ _ (TwistGap.sq0 K O _) (TwistGap.sq0 K O _))
  have s : ma K (fd K φ1 C1 D1 p1) (fd K φ2 C2 D2 p2) (fd K φ3 C3 D3 p3) = sq3 K p1 p2 p3 := by
    unfold ma sq3
    rw [size K φ1 C1 D1 p1 k1 h1, size K φ2 C2 D2 p2 k2 h2, size K φ3 C3 D3 p3 k3 h3]
  rw [s, l]
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ m0 (to_sub K O _ _ q)) ?_
  unfold mn
  generalize sq3 K (an K φ1 C1 D1) (an K φ2 C2 D2) (an K φ3 C3 D3) = m
  generalize xx K (an K φ1 C1 D1) (an K φ2 C2 D2) (an K φ3 C3 D3) (ep K φ1 D1) (ep K φ2 D2) (ep K φ3 D3) = X
  generalize cq K (cpl K φ1 φ2 φ3 C1 C2 C3 D1 D2 D3 p1 p2 p3) = y
  lib_ring
end

end TwLift
#print axioms TwLift.neww
#print axioms TwLift.chgs
#print axioms TwLift.fld
#print axioms TwLift.nw_1
#print axioms TwLift.trv_e
#print axioms TwLift.trv
#print axioms TwLift.size
#print axioms TwLift.cpl_e
#print axioms TwLift.trans
#print axioms TwLift.low
#print axioms TwLift.gains
