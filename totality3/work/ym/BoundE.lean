/-
  ym/BoundE — T45C-g1 step 33 (Wilson weight, part 1): certified absolute bounds over a code-indexed Haar structure
  (ym/HaarE).  Bd A x means that A − x and A + x are both certified, i.e. |x| ≤ A on the support of the measure.
    bd_add      Bd A x, Bd B y ⇒ Bd (A + B) (x + y)
    bd_mul      Bd A x, Bd B y ⇒ Bd (A B) (x y), by 2(AB ∓ xy) = (A − x)(B ± y) + (A + x)(B ∓ y)
    bd_scale    a ≥ 0 ⇒ Bd (a A) (a x)
    bd_mono     Bd A x, A ≤ A' ⇒ Bd A' x
    bd_zero     A ≥ 0 ⇒ Bd A 0
    bd_I        Bd A x ⇒ −A ≤ I x ≤ A
  Lean 4 core only, no axioms.
-/
import ym.PowCertE

namespace BoundE

open YMChain HaarE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L)

/-- |x| ≤ A, certified -/
def Bd (A : R) (x : H.A) : Prop :=
  H.Cert (H.add (H.const A) (H.neg x)) ∧ H.Cert (H.add (H.const A) x)

theorem bd_add (A B : R) (x y : H.A) (hx : Bd K O H A x) (hy : Bd K O H B y) :
    Bd K O H (K.add A B) (H.add x y) := by
  constructor
  · refine H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ hx.1 hy.1)
    ev_norm
    generalize H.ev x c = X; generalize H.ev y c = Y
    lib_ring
  · refine H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ hx.2 hy.2)
    ev_norm
    generalize H.ev x c = X; generalize H.ev y c = Y
    lib_ring

theorem bd_mul (A B : R) (x y : H.A) (hx : Bd K O H A x) (hy : Bd K O H B y) :
    Bd K O H (K.mul A B) (H.mul x y) := by
  constructor
  · refine H.cert_half _ (H.cert_ext _ _ (fun c => ?_)
      (H.cert_add _ _ (H.cert_mul _ _ hx.1 hy.2) (H.cert_mul _ _ hx.2 hy.1)))
    ev_norm
    generalize H.ev x c = X; generalize H.ev y c = Y
    lib_ring
  · refine H.cert_half _ (H.cert_ext _ _ (fun c => ?_)
      (H.cert_add _ _ (H.cert_mul _ _ hx.1 hy.1) (H.cert_mul _ _ hx.2 hy.2)))
    ev_norm
    generalize H.ev x c = X; generalize H.ev y c = Y
    lib_ring

theorem bd_scale (a A : R) (x : H.A) (ha : O.le K.zero a) (hx : Bd K O H A x) :
    Bd K O H (K.mul a A) (H.mul (H.const a) x) := by
  constructor
  · refine H.cert_ext _ _ (fun c => ?_) (H.cert_mul _ _ (H.cert_const _ ha) hx.1)
    ev_norm
    generalize H.ev x c = X
    lib_ring
  · refine H.cert_ext _ _ (fun c => ?_) (H.cert_mul _ _ (H.cert_const _ ha) hx.2)
    ev_norm
    generalize H.ev x c = X
    lib_ring

theorem bd_mono (A A' : R) (x : H.A) (hA : O.le A A') (hx : Bd K O H A x) : Bd K O H A' x := by
  have hd : O.le K.zero (K.add A' (K.neg A)) := by
    have s := O.add_le_add _ _ _ _ hA (O.le_refl (K.neg A))
    rw [K.add_neg] at s
    exact s
  constructor
  · refine H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ (H.cert_const _ hd) hx.1)
    ev_norm
    generalize H.ev x c = X
    lib_ring
  · refine H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ (H.cert_const _ hd) hx.2)
    ev_norm
    generalize H.ev x c = X
    lib_ring

theorem bd_zero (A : R) (hA : O.le K.zero A) : Bd K O H A (H.const K.zero) := by
  constructor
  · exact H.cert_ext _ _ (fun c => by ev_norm; lib_ring) (H.cert_const _ hA)
  · exact H.cert_ext _ _ (fun c => by ev_norm; lib_ring) (H.cert_const _ hA)

theorem bd_ext (A : R) (x y : H.A) (e : ∀ c, H.ev x c = H.ev y c) (hx : Bd K O H A x) : Bd K O H A y := by
  constructor
  · exact H.cert_ext _ _ (fun c => by ev_norm; rw [e c]) hx.1
  · exact H.cert_ext _ _ (fun c => by ev_norm; rw [e c]) hx.2

/-- **the integral of a certified bounded code**: −A ≤ I x ≤ A -/
theorem bd_I (A : R) (x : H.A) (hx : Bd K O H A x) : O.le (K.neg A) (H.I x) ∧ O.le (H.I x) A := by
  have p1 := H.I_pos _ hx.1
  have p2 := H.I_pos _ hx.2
  rw [H.I_add, I_const K O H, I_neg K O H] at p1
  rw [H.I_add, I_const K O H] at p2
  constructor
  · have s := O.add_le_add _ _ _ _ p2 (O.le_refl (K.neg A))
    rw [show K.add K.zero (K.neg A) = K.neg A from by lib_ring,
      show K.add (K.add A (H.I x)) (K.neg A) = H.I x from by lib_ring] at s
    exact s
  · have s := O.add_le_add _ _ _ _ p1 (O.le_refl (H.I x))
    rw [show K.add K.zero (H.I x) = H.I x from by lib_ring,
      show K.add (K.add A (K.neg (H.I x))) (H.I x) = A from by lib_ring] at s
    exact s

/-- powers: Bd A x ⇒ Bd (A^k) (x^k) -/
theorem bd_pow (h1 : O.le K.zero K.one) (A : R) (x : H.A) (hx : Bd K O H A x) :
    ∀ k : Nat, Bd K O H (LinkIntegral.pwR K A k) (PowCertE.powC K O H x k)
  | 0 => ⟨PowCertE.cert_zero K O H, PowCertE.cert_one K O H h1⟩
  | k + 1 => bd_mul K O H _ _ _ _ (bd_pow h1 A x hx k) hx

end BoundE

#print axioms BoundE.bd_add
#print axioms BoundE.bd_mul
#print axioms BoundE.bd_scale
#print axioms BoundE.bd_mono
#print axioms BoundE.bd_zero
#print axioms BoundE.bd_ext
#print axioms BoundE.bd_I
#print axioms BoundE.bd_pow
