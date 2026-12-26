/-
  lang/KummerEtN — LGL Shimura step, piece E1 (Kummer coverings in general): x^(m+1) − u is standard étale over R
  when (m+1)·u is a unit. Coefficients are read through cf (the i-th coefficient, 0 past the end), which turns the
  coefficient-list identities into pointwise ring identities (cf_addP, cf_negP, cf_mulC, cf_derP, coefEq_of_cf).
  With w ((m+1) u) = 1 the polynomials a = −(m+1) w and b = w x give a f + b f' = 1 coefficientwise (kummer_cert):
  at index 0 this is (m+1) w u = 1, and at index i+1 it is w δ_(m,i) ((i+1) − (m+1)) = 0 (dl_nR). Hence at every root
  of x^(m+1) − u the derivative is a unit (kummer_unit), and x^(m+1) − 1 is étale when m+1 is a unit (cyclo_cert).
    nR, cf, cf_addP, cf_negP, allZ_of_cf, coefEq_of_cf, cf_mulC, cf_zero1, cf_mul_const, cf_mul_x0, cf_mul_xS,
    cf_derP, dl, mono, cf_mono, dl_nR, fK, aK, bK, kummer_cert, kummer_unit, cyclo_cert
  Lean 4 core plus lang/StdEtale; proofs by hand (lib_ring), no axioms.
-/
import lang.StdEtale
import lib.RingTac

namespace KummerEtN

open DetChain LibRing LibPoly StdEtale

section
variable {R : Type} (K : CRing R)

/-- the image of a natural number. -/
def nR : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (nR n) K.one

/-- the i-th coefficient of a coefficient list (0 past the end). -/
def cf : List R → Nat → R
  | [], _ => K.zero
  | c :: _, 0 => c
  | _ :: p, i + 1 => cf p i

theorem cf_addP : ∀ (p q : List R) (i : Nat), cf K (addP K p q) i = K.add (cf K p i) (cf K q i)
  | [], q, i => by
    show cf K q i = K.add K.zero (cf K q i)
    lib_ring
  | c :: p, [], i => by
    show cf K (c :: p) i = K.add (cf K (c :: p) i) K.zero
    lib_ring
  | _ :: _, _ :: _, 0 => rfl
  | _ :: p, _ :: q, i + 1 => cf_addP p q i

theorem cf_negP : ∀ (p : List R) (i : Nat), cf K (negP K p) i = K.neg (cf K p i)
  | [], _ => by
    show K.zero = K.neg K.zero
    lib_ring
  | _ :: _, 0 => rfl
  | _ :: p, i + 1 => cf_negP p i

theorem allZ_of_cf : ∀ p : List R, (∀ i, cf K p i = K.zero) → AllZ K p
  | [], _ => trivial
  | _ :: p, h => ⟨h 0, allZ_of_cf p (fun i => h (i + 1))⟩

/-- **equal coefficients give CoefEq.** -/
theorem coefEq_of_cf (p q : List R) (h : ∀ i, cf K p i = cf K q i) : CoefEq K p q := by
  show AllZ K (addP K p (negP K q))
  refine allZ_of_cf K _ (fun i => ?_)
  rw [cf_addP, cf_negP, h i]
  lib_ring

theorem cf_mulC (c : R) : ∀ (p : List R) (i : Nat), cf K (mulC K c p) i = K.mul c (cf K p i)
  | [], _ => by
    show K.zero = K.mul c K.zero
    lib_ring
  | _ :: _, 0 => rfl
  | _ :: p, i + 1 => cf_mulC c p i

theorem cf_zero1 : ∀ i : Nat, cf K [K.zero] i = K.zero
  | 0 => rfl
  | _ + 1 => rfl

theorem cf_mul_const (c : R) (g : List R) (i : Nat) : cf K (mulP K [c] g) i = K.mul c (cf K g i) := by
  show cf K (addP K (mulC K c g) [K.zero]) i = K.mul c (cf K g i)
  rw [cf_addP, cf_mulC, cf_zero1]
  lib_ring

theorem cf_mul_x0 (w : R) (g : List R) : cf K (mulP K [K.zero, w] g) 0 = K.zero := by
  show cf K (addP K (mulC K K.zero g) (K.zero :: mulP K [w] g)) 0 = K.zero
  rw [cf_addP, cf_mulC]
  show K.add (K.mul K.zero (cf K g 0)) K.zero = K.zero
  lib_ring

theorem cf_mul_xS (w : R) (g : List R) (i : Nat) :
    cf K (mulP K [K.zero, w] g) (i + 1) = K.mul w (cf K g i) := by
  show cf K (addP K (mulC K K.zero g) (K.zero :: mulP K [w] g)) (i + 1) = K.mul w (cf K g i)
  rw [cf_addP, cf_mulC]
  show K.add (K.mul K.zero (cf K g (i + 1))) (cf K (mulP K [w] g) i) = K.mul w (cf K g i)
  rw [cf_mul_const]
  lib_ring

/-- **the coefficients of the formal derivative: f'_i = (i+1) f_(i+1).** -/
theorem cf_derP : ∀ (p : List R) (i : Nat), cf K (derP K p) i = K.mul (nR K (i + 1)) (cf K p (i + 1))
  | [], i => by
    show K.zero = K.mul (nR K (i + 1)) K.zero
    lib_ring
  | _ :: p, 0 => by
    show cf K (addP K p (K.zero :: derP K p)) 0 = K.mul (K.add K.zero K.one) (cf K p 0)
    rw [cf_addP]
    show K.add (cf K p 0) K.zero = K.mul (K.add K.zero K.one) (cf K p 0)
    lib_ring
  | _ :: p, i + 1 => by
    show cf K (addP K p (K.zero :: derP K p)) (i + 1) = K.mul (K.add (nR K (i + 1)) K.one) (cf K p (i + 1))
    rw [cf_addP]
    show K.add (cf K p (i + 1)) (cf K (derP K p) i) = K.mul (K.add (nR K (i + 1)) K.one) (cf K p (i + 1))
    rw [cf_derP p i]
    lib_ring

/-- the Kronecker delta δ_(m,i) in R. -/
def dl : Nat → Nat → R
  | 0, 0 => K.one
  | 0, _ + 1 => K.zero
  | _ + 1, 0 => K.zero
  | m + 1, i + 1 => dl m i

/-- the monomial x^m. -/
def mono : Nat → List R
  | 0 => [K.one]
  | k + 1 => K.zero :: mono k

theorem cf_mono : ∀ m i : Nat, cf K (mono K m) i = dl K m i
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | m + 1, i + 1 => cf_mono m i

/-- **δ_(m,i) i = δ_(m,i) m.** -/
theorem dl_nR : ∀ m i : Nat, K.mul (dl K m i) (nR K i) = K.mul (dl K m i) (nR K m)
  | 0, 0 => rfl
  | 0, i + 1 => by
    show K.mul K.zero (nR K (i + 1)) = K.mul K.zero K.zero
    lib_ring
  | m + 1, 0 => by
    show K.mul K.zero K.zero = K.mul K.zero (nR K (m + 1))
    lib_ring
  | m + 1, i + 1 => by
    show K.mul (dl K m i) (K.add (nR K i) K.one) = K.mul (dl K m i) (K.add (nR K m) K.one)
    have e1 : K.mul (dl K m i) (K.add (nR K i) K.one) = K.add (K.mul (dl K m i) (nR K i)) (dl K m i) := by
      lib_ring
    have e2 : K.mul (dl K m i) (K.add (nR K m) K.one) = K.add (K.mul (dl K m i) (nR K m)) (dl K m i) := by
      lib_ring
    rw [e1, e2, dl_nR m i]

/-- x^(m+1) − u. -/
def fK (m : Nat) (u : R) : List R := K.neg u :: mono K m

/-- a = −(m+1) w. -/
def aK (m : Nat) (w : R) : List R := [K.neg (K.mul (nR K (m + 1)) w)]

/-- b = w x. -/
def bK (w : R) : List R := [K.zero, w]

/-- **an étale certificate for x^(m+1) − u when w ((m+1) u) = 1.** -/
theorem kummer_cert (m : Nat) (u w : R) (hw : K.mul w (K.mul (nR K (m + 1)) u) = K.one) :
    Cert K (fK K m u) (aK K m w) (bK K w) := by
  show CoefEq K (addP K (mulP K [K.neg (K.mul (nR K (m + 1)) w)] (fK K m u))
    (mulP K [K.zero, w] (derP K (fK K m u)))) [K.one]
  refine coefEq_of_cf K _ _ (fun i => ?_)
  rw [cf_addP]
  cases i with
  | zero =>
    rw [cf_mul_const, cf_mul_x0]
    show K.add (K.mul (K.neg (K.mul (nR K (m + 1)) w)) (K.neg u)) K.zero = K.one
    have e : K.add (K.mul (K.neg (K.mul (nR K (m + 1)) w)) (K.neg u)) K.zero
        = K.mul w (K.mul (nR K (m + 1)) u) := by lib_ring
    rw [e, hw]
  | succ i =>
    rw [cf_mul_const, cf_mul_xS, cf_derP]
    show K.add (K.mul (K.neg (K.mul (nR K (m + 1)) w)) (cf K (mono K m) i))
        (K.mul w (K.mul (nR K (i + 1)) (cf K (mono K m) i))) = K.zero
    rw [cf_mono]
    have e : K.mul (dl K m i) (nR K (i + 1)) = K.mul (dl K m i) (nR K (m + 1)) := dl_nR K (m + 1) (i + 1)
    have e2 : K.add (K.mul (K.neg (K.mul (nR K (m + 1)) w)) (dl K m i))
        (K.mul w (K.mul (nR K (i + 1)) (dl K m i)))
        = K.add (K.mul w (K.mul (dl K m i) (nR K (i + 1))))
          (K.neg (K.mul w (K.mul (dl K m i) (nR K (m + 1))))) := by lib_ring
    rw [e2, e]
    lib_ring

/-- **at a root of x^(m+1) − u the derivative is a unit when (m+1) u is.** -/
theorem kummer_unit (m : Nat) (u w : R) (hw : K.mul w (K.mul (nR K (m + 1)) u) = K.one) (x : R)
    (h0 : ev K (fK K m u) x = K.zero) : K.mul (ev K (bK K w) x) (ev K (derP K (fK K m u)) x) = K.one :=
  deriv_unit K (fK K m u) (aK K m w) (bK K w) (kummer_cert K m u w hw) x h0

/-- **x^(m+1) − 1 is standard étale when m + 1 is a unit.** -/
theorem cyclo_cert (m : Nat) (w : R) (hw : K.mul w (nR K (m + 1)) = K.one) :
    Cert K (fK K m K.one) (aK K m w) (bK K w) := by
  refine kummer_cert K m K.one w ?_
  have e : K.mul w (K.mul (nR K (m + 1)) K.one) = K.mul w (nR K (m + 1)) := by lib_ring
  rw [e, hw]

end

end KummerEtN

#print axioms KummerEtN.nR
#print axioms KummerEtN.cf
#print axioms KummerEtN.cf_addP
#print axioms KummerEtN.cf_negP
#print axioms KummerEtN.allZ_of_cf
#print axioms KummerEtN.coefEq_of_cf
#print axioms KummerEtN.cf_mulC
#print axioms KummerEtN.cf_zero1
#print axioms KummerEtN.cf_mul_const
#print axioms KummerEtN.cf_mul_x0
#print axioms KummerEtN.cf_mul_xS
#print axioms KummerEtN.cf_derP
#print axioms KummerEtN.dl
#print axioms KummerEtN.mono
#print axioms KummerEtN.cf_mono
#print axioms KummerEtN.dl_nR
#print axioms KummerEtN.fK
#print axioms KummerEtN.aK
#print axioms KummerEtN.bK
#print axioms KummerEtN.kummer_cert
#print axioms KummerEtN.kummer_unit
#print axioms KummerEtN.cyclo_cert
