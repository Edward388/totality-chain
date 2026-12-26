/-
  ym/JensenHaar — T45, UV2 step (a), second half: Jensen's inequality for the truncated exponential under a certified Haar integral
  (ym/HaarE; the polynomial model of every gauge group with a Haar integral is an instance, ym/HaarGenE).
    EH          the code of n! times the truncated exponential of a code Y
    jensen      I(q² E_{2m+2}(Y)) ≥ E_{2m+2}(a) I(q²) + (2m+2) E_{2m+1}(a) (I(q² Y) − a I(q²))   for every constant a
    jensen_mean **with a the mean of Y in the weight q²: I(q² E_{2m+2}(Y)) ≥ E_{2m+2}(a) I(q²)**
  No boundedness of Y and no pointwise positivity is used.  Lean 4 core only, no axioms.
-/
import ym.PolyJensen
import ym.HaarE
import ym.VThetaLo

namespace JensenHaar

open YMChain LinkIntegral SU2Char HaarE PolyJensen

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE.HaarE K O G L)

def pwH (Y : H.A) : Nat → H.A
  | 0 => H.const K.one
  | n + 1 => H.mul (pwH Y n) Y

def EH (Y : H.A) : Nat → H.A
  | 0 => H.const K.one
  | n + 1 => H.add (pwH K O H Y (n + 1)) (H.mul (H.const (cN K (n + 1))) (EH Y n))

theorem ev_pw (Y : H.A) (c : List G) : ∀ n, H.ev (pwH K O H Y n) c = pwR K (H.ev Y c) n
  | 0 => H.ev_const _ _
  | n + 1 => by
    show H.ev (H.mul (pwH K O H Y n) Y) c = K.mul (pwR K (H.ev Y c) n) (H.ev Y c)
    rw [H.ev_mul, ev_pw Y c n]

theorem ev_EH (Y : H.A) (c : List G) : ∀ n, H.ev (EH K O H Y n) c = E K (H.ev Y c) n
  | 0 => H.ev_const _ _
  | n + 1 => by
    show H.ev (H.add (pwH K O H Y (n + 1)) (H.mul (H.const (cN K (n + 1))) (EH K O H Y n))) c
      = K.add (pwR K (H.ev Y c) (n + 1)) (K.mul (cN K (n + 1)) (E K (H.ev Y c) n))
    rw [H.ev_add, H.ev_mul, H.ev_const, ev_pw K O H Y c (n + 1), ev_EH Y c n]

/-- functions given by codes, and functions given by certificates -/
def Ad (f : List G → R) : Prop := ∃ F, ∀ c, H.ev F c = f c
def Ce (f : List G → R) : Prop := ∃ F, H.Cert F ∧ ∀ c, H.ev F c = f c

theorem cert_tangent (Y : H.A) (a : R) (m : Nat) : Ce K O H (fun x => K.add (E K (H.ev Y x) (2 * m + 2)) (K.neg (K.add (E K a (2 * m + 2))
    (K.mul (cN K (2 * m + 2)) (K.mul (K.add (H.ev Y x) (K.neg a)) (E K a (2 * m + 1))))))) :=
  tangent_E K (Ad K O H) (Ce K O H)
    (fun _ _ h ⟨F, hF⟩ => ⟨F, fun c => (hF c).trans (h c)⟩)
    (fun _ _ ⟨F, hF⟩ ⟨F', hF'⟩ => ⟨H.add F F', fun c => by rw [H.ev_add, hF, hF']⟩)
    (fun _ _ ⟨F, hF⟩ ⟨F', hF'⟩ => ⟨H.mul F F', fun c => by rw [H.ev_mul, hF, hF']⟩)
    (fun a => ⟨H.const a, fun c => H.ev_const a c⟩)
    (fun _ _ h ⟨F, cF, hF⟩ => ⟨F, cF, fun c => (hF c).trans (h c)⟩)
    (fun _ _ ⟨F, cF, hF⟩ ⟨F', cF', hF'⟩ => ⟨H.add F F', H.cert_add _ _ cF cF', fun c => by rw [H.ev_add, hF, hF']⟩)
    (fun _ ⟨F, hF⟩ => ⟨H.mul F F, H.cert_sq F, fun c => by rw [H.ev_mul, hF]⟩)
    (H.ev Y) (fun _ => a) ⟨Y, fun _ => rfl⟩ ⟨H.const a, fun c => H.ev_const a c⟩ m

/-- **Jensen's inequality with a free tangent point** -/
theorem jensen (q Y : H.A) (a : R) (m : Nat) :
    O.le (K.add (K.mul (E K a (2 * m + 2)) (H.I (H.mul q q))) (K.mul (K.mul (cN K (2 * m + 2)) (E K a (2 * m + 1)))
        (K.add (H.I (H.mul (H.mul q q) Y)) (K.neg (K.mul a (H.I (H.mul q q)))))))
      (H.I (H.mul (H.mul q q) (EH K O H Y (2 * m + 2)))) := by
  obtain ⟨F, cF, hF0⟩ := cert_tangent K O H Y a m
  have hF : ∀ c, H.ev F c = K.add (E K (H.ev Y c) (2 * m + 2)) (K.neg (K.add (E K a (2 * m + 2))
    (K.mul (cN K (2 * m + 2)) (K.mul (K.add (H.ev Y c) (K.neg a)) (E K a (2 * m + 1)))))) := hF0
  have p := H.I_pos _ (H.cert_mul _ _ (H.cert_sq q) cF)
  have e : H.I (H.mul (H.mul q q) F) = K.add (H.I (H.mul (H.mul q q) (EH K O H Y (2 * m + 2))))
      (K.neg (K.add (K.mul (E K a (2 * m + 2)) (H.I (H.mul q q))) (K.mul (K.mul (cN K (2 * m + 2)) (E K a (2 * m + 1)))
        (K.add (H.I (H.mul (H.mul q q) Y)) (K.neg (K.mul a (H.I (H.mul q q)))))))) := by
    rw [H.I_ext (H.mul (H.mul q q) F) (H.add (H.mul (H.mul q q) (EH K O H Y (2 * m + 2)))
      (H.neg (H.add (H.mul (H.const (E K a (2 * m + 2))) (H.mul q q)) (H.mul (H.const (K.mul (cN K (2 * m + 2)) (E K a (2 * m + 1))))
        (H.add (H.mul (H.mul q q) Y) (H.neg (H.mul (H.const a) (H.mul q q)))))))) (fun c => ?_)]
    · rw [H.I_add, HaarE.I_neg K O H, H.I_add, H.I_smul, H.I_smul, H.I_add, HaarE.I_neg K O H, H.I_smul]
    · rw [H.ev_mul (H.mul q q) F, hF c, H.ev_add, H.ev_neg, H.ev_add, H.ev_mul (H.mul q q) (EH K O H Y (2 * m + 2)), ev_EH K O H Y c,
        H.ev_mul (H.const (E K a (2 * m + 2))), H.ev_const, H.ev_mul (H.const (K.mul (cN K (2 * m + 2)) (E K a (2 * m + 1)))), H.ev_const,
        H.ev_add, H.ev_neg, H.ev_mul (H.mul q q) Y, H.ev_mul (H.const a), H.ev_const]
      generalize H.ev (H.mul q q) c = u
      generalize H.ev Y c = y
      generalize E K y (2 * m + 2) = z
      generalize E K a (2 * m + 2) = w
      generalize E K a (2 * m + 1) = v
      generalize cN K (2 * m + 2) = t
      lib_ring
  rw [e] at p
  exact VThetaLo.le_of_sub_nn K O _ _ p

/-- **Jensen's inequality at the mean** -/
theorem jensen_mean (q Y : H.A) (a : R) (m : Nat) (ha : K.mul a (H.I (H.mul q q)) = H.I (H.mul (H.mul q q) Y)) :
    O.le (K.mul (E K a (2 * m + 2)) (H.I (H.mul q q))) (H.I (H.mul (H.mul q q) (EH K O H Y (2 * m + 2)))) := by
  have h := jensen K O H q Y a m
  rw [ha] at h
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) h
  generalize K.mul (cN K (2 * m + 2)) (E K a (2 * m + 1)) = t
  lib_ring

end JensenHaar

#print axioms JensenHaar.ev_EH
#print axioms JensenHaar.cert_tangent
#print axioms JensenHaar.jensen
#print axioms JensenHaar.jensen_mean
