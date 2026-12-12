/-
  lang/HomVal — the t-adic leading term of a homogenised integrality polynomial (LGL P2d-0, T4, Tr23f-3g, K7c,
  MG8-d1: towards "z/ℓ integral ⇒ z ∈ ℓR"). For cs = [c_0, …, c_(n−1)] the homogenised monic polynomial
      Q = z^n + c_0 ℓ z^(n−1) + c_1 ℓ^2 z^(n−2) + … + c_(n−1) ℓ^n      (hq, Horner with an accumulator)
  When z = t^j u + L w and ℓ = t^(j+r+1) a0 + L b0 (that is, t^j is a smaller power of t than ℓ), every term after the
  first has more factors t than z^n:
      Q = t^(j n) (u^n + t A) + L B                                                                 (hom_val)
    hq, pw_add', pw_pw, lpow, hom_step, hom_val
  Lean 4 core plus lang/UnitNil (bin_l, pw_mul'), lib/Semi (lib_nat); proofs by hand (lib_ring), no axioms.
-/
import lang.UnitNil
import lib.RingTac
import lib.Semi

namespace HomVal

open DetChain LibRing UnitNil

section
variable {R : Type} (K : CRing R)

/-- Horner for the homogenised polynomial: acc ↦ acc z + c ℓ^(k+1). -/
def hq (z l : R) : Nat → List R → R → R
  | _, [], acc => acc
  | k, c :: cs, acc => hq z l (k + 1) cs (K.add (K.mul acc z) (K.mul c (pw K l (k + 1))))

theorem pw_add' (t : R) (a : Nat) : ∀ b, pw K t (a + b) = K.mul (pw K t a) (pw K t b)
  | 0 => by
    show pw K t a = K.mul (pw K t a) K.one
    lib_ring
  | b + 1 => by
    show K.mul (pw K t (a + b)) t = K.mul (pw K t a) (K.mul (pw K t b) t)
    rw [pw_add' t a b]
    lib_ring

theorem pw_pw (t : R) (e : Nat) : ∀ m, pw K (pw K t e) m = pw K t (e * m)
  | 0 => rfl
  | m + 1 => by
    show K.mul (pw K (pw K t e) m) (pw K t e) = pw K t (e * m + e)
    rw [pw_pw t e m, pw_add']

/-- ℓ^m = t^(e m) a0^m + L Z. -/
theorem lpow (t l L a0 b0 : R) (e : Nat) (hl : l = K.add (K.mul (pw K t e) a0) (K.mul L b0)) (m : Nat) :
    Exists fun Z : R => pw K l m = K.add (K.mul (pw K t (e * m)) (pw K a0 m)) (K.mul L Z) := by
  obtain ⟨Z, hZ⟩ := bin_l K (K.mul (pw K t e) a0) b0 L m
  refine ⟨Z, ?_⟩
  rw [hl, hZ, pw_mul', pw_pw]

theorem exp_eq (j r k : Nat) : (j + r + 1) * (k + 1) = j * k + j + 1 + (r * (k + 1) + k) := by lib_nat

/-- one Horner step keeps the shape t^(j k) (u^k + t A) + L B. -/
theorem hom_step (z u w t l L a0 b0 c acc : R) (j r k : Nat)
    (hz : z = K.add (K.mul (pw K t j) u) (K.mul L w))
    (hl : l = K.add (K.mul (pw K t (j + r + 1)) a0) (K.mul L b0))
    (h : Exists fun A : R => Exists fun B : R =>
      acc = K.add (K.mul (pw K t (j * k)) (K.add (pw K u k) (K.mul t A))) (K.mul L B)) :
    Exists fun A : R => Exists fun B : R =>
      K.add (K.mul acc z) (K.mul c (pw K l (k + 1)))
        = K.add (K.mul (pw K t (j * (k + 1))) (K.add (pw K u (k + 1)) (K.mul t A))) (K.mul L B) := by
  obtain ⟨A, B, hA⟩ := h
  obtain ⟨Z, hZ⟩ := lpow K t l L a0 b0 (j + r + 1) hl (k + 1)
  refine ⟨K.add (K.mul A u) (K.mul c (K.mul (pw K t (r * (k + 1) + k)) (pw K a0 (k + 1)))),
    K.add (K.add (K.mul B z) (K.mul (K.mul (pw K t (j * k)) (K.add (pw K u k) (K.mul t A))) w)) (K.mul c Z), ?_⟩
  rw [show j * (k + 1) = j * k + j from rfl, hZ, exp_eq, pw_add' K t (j * k + j + 1) (r * (k + 1) + k),
    pw_add' K t (j * k + j) 1, pw_add' K t (j * k) j]
  show K.add (K.mul acc z) (K.mul c (K.add (K.mul (K.mul (K.mul (K.mul (pw K t (j * k)) (pw K t j)) (K.mul K.one t))
      (pw K t (r * (k + 1) + k))) (pw K a0 (k + 1))) (K.mul L Z)))
    = K.add (K.mul (K.mul (pw K t (j * k)) (pw K t j)) (K.add (K.mul (pw K u k) u)
        (K.mul t (K.add (K.mul A u) (K.mul c (K.mul (pw K t (r * (k + 1) + k)) (pw K a0 (k + 1))))))))
      (K.mul L (K.add (K.add (K.mul B z) (K.mul (K.mul (pw K t (j * k)) (K.add (pw K u k) (K.mul t A))) w))
        (K.mul c Z)))
  rw [hA, hz]
  lib_ring

theorem succ_add' (a : Nat) : ∀ b, a + 1 + b = a + b + 1
  | 0 => rfl
  | b + 1 => congrArg (· + 1) (succ_add' a b)

/-- **the leading t-power of the homogenised integrality polynomial.** -/
theorem hom_val (z u w t l L a0 b0 : R) (j r : Nat)
    (hz : z = K.add (K.mul (pw K t j) u) (K.mul L w))
    (hl : l = K.add (K.mul (pw K t (j + r + 1)) a0) (K.mul L b0)) :
    ∀ (cs : List R) (k : Nat) (acc : R), (Exists fun A : R => Exists fun B : R =>
      acc = K.add (K.mul (pw K t (j * k)) (K.add (pw K u k) (K.mul t A))) (K.mul L B)) →
    Exists fun A : R => Exists fun B : R =>
      hq K z l k cs acc = K.add (K.mul (pw K t (j * (k + cs.length))) (K.add (pw K u (k + cs.length)) (K.mul t A)))
        (K.mul L B)
  | [], k, acc, h => h
  | c :: cs, k, acc, h => by
    have h2 := hom_val z u w t l L a0 b0 j r hz hl cs (k + 1) _ (hom_step K z u w t l L a0 b0 c acc j r k hz hl h)
    show Exists fun A : R => Exists fun B : R =>
      hq K z l (k + 1) cs (K.add (K.mul acc z) (K.mul c (pw K l (k + 1))))
        = K.add (K.mul (pw K t (j * (k + (cs.length + 1)))) (K.add (pw K u (k + (cs.length + 1))) (K.mul t A)))
          (K.mul L B)
    rw [show k + (cs.length + 1) = k + 1 + cs.length from (succ_add' k cs.length).symm]
    exact h2

end

end HomVal

#print axioms HomVal.hq
#print axioms HomVal.pw_add'
#print axioms HomVal.pw_pw
#print axioms HomVal.lpow
#print axioms HomVal.exp_eq
#print axioms HomVal.hom_step
#print axioms HomVal.succ_add'
#print axioms HomVal.hom_val
