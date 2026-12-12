/-
  ym/PowCertE — T45C-g1 step 26 (plaquette weights, part 1): certified bounds of polynomials in a certified
  bounded code w over a code-indexed Haar structure (ym/HaarE).  From certified 1 − w ≥ 0 and 1 + w ≥ 0:
    cert_pow     1 ∓ w^k certified for every k, by
                 2 (1 ± w^{k+1}) = (1 + w)(1 ± w^k) + (1 − w)(1 ∓ w^k)
    cert_sumC    S ∓ Σ_{k<n} a_k w^k certified when every a_k ≥ 0, S = Σ_{k<n} a_k
  These are the bounds |f| ≤ ε required by ym/GapHE.gap_HE for plaquette weights that are truncated power series
  in w = Re tr U_p / N.  Lean 4 core only, no axioms.
-/
import ym.HaarE
import lib.RingTac

namespace PowCertE

open YMChain HaarE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L)

/-- w^k as a code -/
def powC (w : H.A) : Nat → H.A
  | 0 => H.const K.one
  | k + 1 => H.mul (powC w k) w

/-- Σ_{k<n} a_k w^k as a code -/
def sumC (a : Nat → R) (w : H.A) : Nat → H.A
  | 0 => H.const K.zero
  | n + 1 => H.add (sumC a w n) (H.mul (H.const (a n)) (powC K O H w n))

/-- Σ_{k<n} a_k -/
def sumA (a : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sumA a n) (a n)

theorem cert_one (h1 : O.le K.zero K.one) : H.Cert (H.add (H.const K.one) (H.const K.one)) :=
  H.cert_add _ _ (H.cert_const _ h1) (H.cert_const _ h1)

theorem cert_zero : H.Cert (H.add (H.const K.one) (H.neg (H.const K.one))) :=
  H.cert_ext (H.const K.zero) _ (fun c => by ev_norm; lib_ring) (H.cert_const _ (O.le_refl _))

/-- **1 ∓ w^k is certified** -/
theorem cert_pow (h1 : O.le K.zero K.one) (w : H.A) (hm : H.Cert (H.add (H.const K.one) (H.neg w)))
    (hp : H.Cert (H.add (H.const K.one) w)) : ∀ k : Nat,
    H.Cert (H.add (H.const K.one) (H.neg (powC K O H w k))) ∧ H.Cert (H.add (H.const K.one) (powC K O H w k))
  | 0 => ⟨cert_zero K O H, cert_one K O H h1⟩
  | k + 1 => by
    obtain ⟨a, b⟩ := cert_pow h1 w hm hp k
    constructor
    · show H.Cert (H.add (H.const K.one) (H.neg (H.mul (powC K O H w k) w)))
      refine H.cert_half _ (H.cert_ext _ _ (fun c => ?_)
        (H.cert_add _ _ (H.cert_mul _ _ hp a) (H.cert_mul _ _ hm b)))
      ev_norm
      generalize H.ev (powC K O H w k) c = X; generalize H.ev w c = Y
      lib_ring
    · show H.Cert (H.add (H.const K.one) (H.mul (powC K O H w k) w))
      refine H.cert_half _ (H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ (H.cert_mul _ _ hp b) (H.cert_mul _ _ hm a)))
      ev_norm
      generalize H.ev (powC K O H w k) c = X; generalize H.ev w c = Y
      lib_ring

/-- **S ∓ Σ a_k w^k is certified for nonnegative a_k** -/
theorem cert_sumC (h1 : O.le K.zero K.one) (w : H.A) (hm : H.Cert (H.add (H.const K.one) (H.neg w)))
    (hp : H.Cert (H.add (H.const K.one) w)) (a : Nat → R) (ha : ∀ k, O.le K.zero (a k)) : ∀ n : Nat,
    H.Cert (H.add (H.const (sumA K a n)) (H.neg (sumC K O H a w n))) ∧
      H.Cert (H.add (H.const (sumA K a n)) (sumC K O H a w n))
  | 0 => by
    constructor
    · exact H.cert_ext (H.const K.zero) _ (fun c => by
        show H.ev (H.const K.zero) c = H.ev (H.add (H.const K.zero) (H.neg (H.const K.zero))) c
        ev_norm; lib_ring) (H.cert_const _ (O.le_refl _))
    · exact H.cert_ext (H.const K.zero) _ (fun c => by
        show H.ev (H.const K.zero) c = H.ev (H.add (H.const K.zero) (H.const K.zero)) c
        ev_norm; lib_ring) (H.cert_const _ (O.le_refl _))
  | n + 1 => by
    obtain ⟨s1, s2⟩ := cert_sumC h1 w hm hp a ha n
    obtain ⟨p1, p2⟩ := cert_pow K O H h1 w hm hp n
    constructor
    · refine H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ s1 (H.cert_mul _ _ (H.cert_const _ (ha n)) p1))
      show _ = H.ev (H.add (H.const (K.add (sumA K a n) (a n)))
        (H.neg (H.add (sumC K O H a w n) (H.mul (H.const (a n)) (powC K O H w n))))) c
      ev_norm
      generalize H.ev (powC K O H w n) c = X; generalize H.ev (sumC K O H a w n) c = Y
      lib_ring
    · refine H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ s2 (H.cert_mul _ _ (H.cert_const _ (ha n)) p2))
      show _ = H.ev (H.add (H.const (K.add (sumA K a n) (a n)))
        (H.add (sumC K O H a w n) (H.mul (H.const (a n)) (powC K O H w n)))) c
      ev_norm
      generalize H.ev (powC K O H w n) c = X; generalize H.ev (sumC K O H a w n) c = Y
      lib_ring

end PowCertE

#print axioms PowCertE.cert_pow
#print axioms PowCertE.cert_sumC
