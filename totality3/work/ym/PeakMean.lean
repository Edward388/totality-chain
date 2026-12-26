/-
  ym/PeakMean — T45C, UV2 step (d): the mean of the exponent from a lower bound of the partition function, with truncated exponentials
  only: no logarithm, no limit and no convexity in β are used.
  The tangent inequality of the truncated exponential (ym/PolyJensen) is applied with the tangent point Y itself:
      E(Y/2 + s) ≥ E(Y) + N (s − Y/2) E_{N−1}(Y),    N = 2m+2,
  and |Y| ≤ b gives E(Y/2 + s) ≤ E(b/2 + s).
    bd_E         |x| ≤ A gives |E_n(x)| ≤ E_n(A)
    tan_self     the integrated tangent inequality at Y
    mean_low     **E_N(b/2 + s) ≤ I(E_N(Y)) implies 2 s I(E_{N−1}(Y)) ≤ I(Y E_{N−1}(Y))**
  With Y = β Σ_p w_p and b = β |plaquettes| this bounds the mean of the Wilson action β Σ_p (1 − w_p) by b − 2 s.
  Lean 4 core only, no axioms.
-/
import ym.PeakZ
import ym.BoundE

namespace PeakMean

open YMChain LinkIntegral SU2Char HaarE PolyJensen JensenHaar BoundE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE.HaarE K O G L)

theorem bd_const (a : R) (ha : O.le K.zero a) : Bd K O H a (H.const a) :=
  ⟨H.cert_ext (H.const K.zero) _ (fun c => by
    rw [H.ev_add, H.ev_neg, H.ev_const, H.ev_const]
    lib_ring) (H.cert_const _ (O.le_refl _)), H.cert_add _ _ (H.cert_const _ ha) (H.cert_const _ ha)⟩

theorem bd_pwH (h1 : O.le K.zero K.one) (A : R) (x : H.A) (hx : Bd K O H A x) : ∀ n, Bd K O H (pwR K A n) (pwH K O H x n)
  | 0 => bd_const K O H _ h1
  | n + 1 => bd_mul K O H _ _ _ _ (bd_pwH h1 A x hx n) hx

/-- **the truncated exponential of a bounded code** -/
theorem bd_E (h1 : O.le K.zero K.one) (A : R) (x : H.A) (hx : Bd K O H A x) : ∀ n, Bd K O H (E K A n) (EH K O H x n)
  | 0 => bd_const K O H _ h1
  | n + 1 => bd_add K O H _ _ _ _ (bd_pwH K O H h1 A x hx (n + 1)) (bd_scale K O H _ _ _ (B2Box.cN_nn K O h1 (n + 1)) (bd_E h1 A x hx n))

/-- the tangent inequality between two codes -/
theorem tan_two (X Y : H.A) (m : Nat) : Ce K O H (fun x => K.add (E K (H.ev X x) (2 * m + 2)) (K.neg (K.add (E K (H.ev Y x) (2 * m + 2))
    (K.mul (cN K (2 * m + 2)) (K.mul (K.add (H.ev X x) (K.neg (H.ev Y x))) (E K (H.ev Y x) (2 * m + 1))))))) :=
  tangent_E K (Ad K O H) (Ce K O H)
    (fun _ _ h ⟨F, hF⟩ => ⟨F, fun c => (hF c).trans (h c)⟩)
    (fun _ _ ⟨F, hF⟩ ⟨F', hF'⟩ => ⟨H.add F F', fun c => by rw [H.ev_add, hF, hF']⟩)
    (fun _ _ ⟨F, hF⟩ ⟨F', hF'⟩ => ⟨H.mul F F', fun c => by rw [H.ev_mul, hF, hF']⟩)
    (fun a => ⟨H.const a, fun c => H.ev_const a c⟩)
    (fun _ _ h ⟨F, cF, hF⟩ => ⟨F, cF, fun c => (hF c).trans (h c)⟩)
    (fun _ _ ⟨F, cF, hF⟩ ⟨F', cF', hF'⟩ => ⟨H.add F F', H.cert_add _ _ cF cF', fun c => by rw [H.ev_add, hF, hF']⟩)
    (fun _ ⟨F, hF⟩ => ⟨H.mul F F, H.cert_sq F, fun c => by rw [H.ev_mul, hF]⟩)
    (H.ev X) (H.ev Y) ⟨X, fun _ => rfl⟩ ⟨Y, fun _ => rfl⟩ m

/-- **the integrated tangent inequality at the point Y, for X = t Y + s** -/
theorem tan_self (Y : H.A) (t s : R) (m : Nat) :
    O.le (K.add (H.I (EH K O H Y (2 * m + 2))) (K.mul (cN K (2 * m + 2)) (K.add (K.mul s (H.I (EH K O H Y (2 * m + 1))))
        (K.neg (K.mul (K.add K.one (K.neg t)) (H.I (H.mul Y (EH K O H Y (2 * m + 1)))))))))
      (H.I (EH K O H (H.add (H.mul (H.const t) Y) (H.const s)) (2 * m + 2))) := by
  obtain ⟨F, cF, hF0⟩ := tan_two K O H (H.add (H.mul (H.const t) Y) (H.const s)) Y m
  have hF : ∀ c, H.ev F c = _ := hF0
  have p := H.I_pos _ cF
  rw [H.I_ext F (H.add (EH K O H (H.add (H.mul (H.const t) Y) (H.const s)) (2 * m + 2)) (H.neg (H.add (EH K O H Y (2 * m + 2))
      (H.mul (H.const (cN K (2 * m + 2))) (H.add (H.mul (H.const s) (EH K O H Y (2 * m + 1)))
        (H.neg (H.mul (H.const (K.add K.one (K.neg t))) (H.mul Y (EH K O H Y (2 * m + 1)))))))))) (fun c => by
    rw [hF c, H.ev_add (EH K O H (H.add (H.mul (H.const t) Y) (H.const s)) (2 * m + 2)), H.ev_neg, H.ev_add (EH K O H Y (2 * m + 2)),
      H.ev_mul (H.const (cN K (2 * m + 2))), H.ev_const, H.ev_add (H.mul (H.const s) (EH K O H Y (2 * m + 1))), H.ev_mul (H.const s), H.ev_const,
      H.ev_neg, H.ev_mul (H.const (K.add K.one (K.neg t))), H.ev_const, H.ev_mul Y, ev_EH, ev_EH, ev_EH, H.ev_add, H.ev_mul, H.ev_const, H.ev_const]
    generalize H.ev Y c = y
    generalize E K (K.add (K.mul t y) s) (2 * m + 2) = e1
    generalize E K y (2 * m + 2) = e2
    generalize E K y (2 * m + 1) = e3
    generalize cN K (2 * m + 2) = n
    lib_ring), H.I_add, HaarE.I_neg K O H, H.I_add, H.I_smul, H.I_add, H.I_smul, HaarE.I_neg K O H, H.I_smul] at p
  exact VThetaLo.le_of_sub_nn K O _ _ p

/-- **the mean of the exponent from a lower bound of the partition function** (t = 1/2) -/
theorem mean_low (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : K.add t t = K.one) (ht0 : O.le K.zero t) (b s : R) (hs : O.le K.zero s)
    (Y : H.A) (hY : Bd K O H b Y) (m : Nat) (hz : O.le (E K (K.add (K.mul t b) s) (2 * m + 2)) (H.I (EH K O H Y (2 * m + 2)))) :
    O.le (K.mul (K.add s s) (H.I (EH K O H Y (2 * m + 1)))) (H.I (H.mul Y (EH K O H Y (2 * m + 1)))) := by
  have bx := bd_add K O H _ _ _ _ (bd_scale K O H t b Y ht0 hY) (bd_const K O H s hs)
  have up := (bd_I K O H _ _ (bd_E K O H h1 _ _ bx (2 * m + 2))).2
  have a := UVRec.to_sub K O _ _ (O.le_trans _ _ _ (tan_self K O H Y t s m) (O.le_trans _ _ _ up hz))
  have pn : YMChain.Pos K O (cN K (2 * m + 2)) := SU2CharExp.pos_of_ge_one K O h1 h10 _ (Nat.succ_le_succ (Nat.zero_le _))
  have d : O.le K.zero (K.add (K.mul t (H.I (H.mul Y (EH K O H Y (2 * m + 1))))) (K.neg (K.mul s (H.I (EH K O H Y (2 * m + 1)))))) := by
    apply B2Box.nn_cancel K O _ _ pn
    refine O.le_trans _ _ _ a (R2aAbs.leq K O _ _ ?_)
    rw [← ht]
    generalize H.I (EH K O H Y (2 * m + 2)) = e2
    generalize H.I (EH K O H Y (2 * m + 1)) = e1
    generalize H.I (H.mul Y (EH K O H Y (2 * m + 1))) = e3
    generalize cN K (2 * m + 2) = n
    lib_ring
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ d d) (R2aAbs.leq K O _ _ ?_)
  generalize H.I (EH K O H Y (2 * m + 1)) = e1
  generalize H.I (H.mul Y (EH K O H Y (2 * m + 1))) = e3
  refine Eq.trans (b := K.add (K.mul (K.add t t) e3) (K.neg (K.mul (K.add s s) e1))) (by lib_ring) ?_
  rw [ht]
  lib_ring

end PeakMean

#print axioms PeakMean.bd_E
#print axioms PeakMean.tan_two
#print axioms PeakMean.tan_self
#print axioms PeakMean.mean_low
