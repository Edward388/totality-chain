/-
  ym/PeakZ — T45, UV2 step (b): a lower bound of the partition function from a peaked weight, for every certified Haar integral
  (ym/HaarE).
    E_nn        E_n(a) ≥ 0 for a ≥ 0
    cert_E      the truncated exponential of even order of a code is a sum of squares
    cert_Pq     1 − (q_0 … q_{n−1})² is certified when every 1 − q_i² is
    z_low       **E_{2m+2}(b − s) I(Q²) ≤ I(E_{2m+2}(b − S)) when 1 − Q² is certified, I(Q² S) ≤ s I(Q²) and s ≤ b**
    z_peak      **the same for the product weight over all links: E_{2m+2}(b − |ls| a c) M^L ≤ I(E_{2m+2}(b − S))**
  With b = β |plaquettes| and S = β Σ_p (1 − w_p) the right side is the truncated Wilson partition function.
  Lean 4 core only, no axioms.
-/
import ym.PeakProd
import ym.JensenHaar
import ym.ExpProdTail

namespace PeakZ

open YMChain LinkIntegral SU2Char HaarE PolyJensen PeakProd JensenHaar

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE.HaarE K O G L)

theorem E_nn (h1 : O.le K.zero K.one) (a : R) (ha : O.le K.zero a) : ∀ n, O.le K.zero (E K a n)
  | 0 => h1
  | n + 1 => UVRec.nn_add K O _ _ (ExpProdTail.pw_nn K O a ha h1 (n + 1)) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (n + 1)) (E_nn h1 a ha n))

/-- **the truncated exponential of even order is a sum of squares** -/
theorem cert_E (Y : H.A) (m : Nat) : H.Cert (EH K O H Y (2 * m + 2)) := by
  have ad : ∀ k, Ad K O H (fun x => itr K (H.ev Y x) (m + 1) (e0 K) k) :=
    ad_itr K (Ad K O H)
      (fun _ _ h ⟨F, hF⟩ => ⟨F, fun c => (hF c).trans (h c)⟩)
      (fun _ _ ⟨F, hF⟩ ⟨F', hF'⟩ => ⟨H.add F F', fun c => by rw [H.ev_add, hF, hF']⟩)
      (fun _ _ ⟨F, hF⟩ ⟨F', hF'⟩ => ⟨H.mul F F', fun c => by rw [H.ev_mul, hF, hF']⟩)
      (fun a => ⟨H.const a, fun c => H.ev_const a c⟩)
      (H.ev Y) ⟨Y, fun _ => rfl⟩ (m + 1) (fun _ => e0 K) (fun k => ⟨H.const (e0 K k), fun c => H.ev_const _ c⟩)
  have s : Ce K O H (fun x => ip K (2 * m + 2 + 1) (itr K (H.ev Y x) (m + 1) (e0 K)) (itr K (H.ev Y x) (m + 1) (e0 K))) :=
    c_ip K (Ad K O H) (Ce K O H)
      (fun _ _ h ⟨F, cF, hF⟩ => ⟨F, cF, fun c => (hF c).trans (h c)⟩)
      (fun _ _ ⟨F, cF, hF⟩ ⟨F', cF', hF'⟩ => ⟨H.add F F', H.cert_add _ _ cF cF', fun c => by rw [H.ev_add, hF, hF']⟩)
      (fun _ ⟨F, hF⟩ => ⟨H.mul F F, H.cert_sq F, fun c => by rw [H.ev_mul, hF]⟩)
      (fun x => itr K (H.ev Y x) (m + 1) (e0 K)) ad (2 * m + 2)
  obtain ⟨F, cF, hF⟩ := s
  refine H.cert_ext F _ (fun c => (hF c).trans ?_) cF
  have q := ip_corner K (H.ev Y c) (2 * m + 2) (m + 1) (m + 1) (Nat.le_of_eq (by lib_nat))
  rw [show m + 1 + (m + 1) = 2 * m + 2 by lib_nat] at q
  exact q.trans (ev_EH K O H Y c (2 * m + 2)).symm

/-- **the squared product weight is at most 1** -/
theorem cert_Pq (q : Nat → H.A) (hq : ∀ i, i < L → H.Cert (cm K O H (H.mul (q i) (q i)))) : ∀ n, n ≤ L →
    H.Cert (cm K O H (H.mul (Pq K O H q n) (Pq K O H q n)))
  | 0, _ => H.cert_ext (H.const K.zero) _ (fun c => by
      rw [H.ev_const, ev_cm, H.ev_mul]
      show K.zero = K.add K.one (K.neg (K.mul (H.ev (H.const K.one) c) (H.ev (H.const K.one) c)))
      rw [H.ev_const]
      lib_ring) (H.cert_const _ (O.le_refl _))
  | n + 1, h => H.cert_ext (H.add (cm K O H (H.mul (Pq K O H q n) (Pq K O H q n)))
        (H.mul (H.mul (Pq K O H q n) (Pq K O H q n)) (cm K O H (H.mul (q n) (q n))))) _ (fun c => by
      show _ = H.ev (cm K O H (H.mul (H.mul (Pq K O H q n) (q n)) (H.mul (Pq K O H q n) (q n)))) c
      rw [H.ev_add, H.ev_mul (H.mul (Pq K O H q n) (Pq K O H q n)), ev_cm, ev_cm, ev_cm, H.ev_mul, H.ev_mul, H.ev_mul, H.ev_mul]
      generalize H.ev (Pq K O H q n) c = x
      generalize H.ev (q n) c = y
      lib_ring)
      (H.cert_add _ _ (cert_Pq q hq n (Nat.le_of_succ_le h)) (H.cert_mul _ _ (H.cert_sq _) (hq n h)))

/-- **the partition function from below** -/
theorem z_low (h1 : O.le K.zero K.one) (Q S Y : H.A) (b s : R) (hQ : H.Cert (cm K O H (H.mul Q Q)))
    (hY : ∀ c, H.ev Y c = K.add b (K.neg (H.ev S c))) (hs : O.le (H.I (H.mul (H.mul Q Q) S)) (K.mul s (H.I (H.mul Q Q))))
    (hb : O.le s b) (m : Nat) :
    O.le (K.mul (E K (K.add b (K.neg s)) (2 * m + 2)) (H.I (H.mul Q Q))) (H.I (EH K O H Y (2 * m + 2))) := by
  have a0 := UVRec.to_sub K O _ _ hb
  have j := jensen K O H Q Y (K.add b (K.neg s)) m
  have eY : H.I (H.mul (H.mul Q Q) Y) = K.add (K.mul b (H.I (H.mul Q Q))) (K.neg (H.I (H.mul (H.mul Q Q) S))) := by
    rw [H.I_ext _ (H.add (H.mul (H.const b) (H.mul Q Q)) (H.neg (H.mul (H.mul Q Q) S))) (fun c => by
      rw [H.ev_mul (H.mul Q Q) Y, hY, H.ev_add, H.ev_neg, H.ev_mul (H.const b), H.ev_const, H.ev_mul (H.mul Q Q) S]
      generalize H.ev (H.mul Q Q) c = u
      generalize H.ev S c = v
      lib_ring), H.I_add, H.I_smul, HaarE.I_neg K O H]
  have c0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (2 * m + 2)) (E_nn K O h1 _ a0 (2 * m + 1))) (UVRec.to_sub K O _ _ hs)
  have p := H.I_pos _ (H.cert_mul _ _ hQ (cert_E K O H Y m))
  rw [H.I_ext _ (H.add (EH K O H Y (2 * m + 2)) (H.neg (H.mul (H.mul Q Q) (EH K O H Y (2 * m + 2))))) (fun c => by
      rw [H.ev_mul (cm K O H (H.mul Q Q)), ev_cm, H.ev_add, H.ev_neg, H.ev_mul (H.mul Q Q) (EH K O H Y (2 * m + 2))]
      generalize H.ev (H.mul Q Q) c = u
      generalize H.ev (EH K O H Y (2 * m + 2)) c = v
      lib_ring), H.I_add, HaarE.I_neg K O H] at p
  refine O.le_trans _ _ _ ?_ (O.le_trans _ _ _ j (VThetaLo.le_of_sub_nn K O _ _ p))
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ c0 (R2aAbs.leq K O _ _ ?_)
  rw [eY]
  generalize H.I (H.mul (H.mul Q Q) S) = u
  generalize H.I (H.mul Q Q) = v
  generalize E K (K.add b (K.neg s)) (2 * m + 2) = z
  generalize E K (K.add b (K.neg s)) (2 * m + 1) = z'
  generalize cN K (2 * m + 2) = t
  lib_ring

/-- **the partition function from below, with the peaked weight on every link** -/
theorem z_peak (h1 : O.le K.zero K.one) (q w : Nat → H.A) (hq : ∀ i, At i (H.ev (q i))) (hw : ∀ i, At i (H.ev (w i))) (M c a : R)
    (hM : ∀ i, i < L → H.I (H.mul (q i) (q i)) = M) (hc : ∀ i, i < L → H.I (H.mul (H.mul (q i) (q i)) (cm K O H (w i))) = K.mul c M)
    (h1q : ∀ i, i < L → H.Cert (cm K O H (H.mul (q i) (q i))))
    (ls : List Nat) (hl : ∀ l, l ∈ ls → l < L) (S : H.A) (hS : H.Cert (H.add (sumW K O H w a ls) (H.neg S)))
    (Y : H.A) (b : R) (hY : ∀ c, H.ev Y c = K.add b (K.neg (H.ev S c))) (hb : O.le (K.mul (cN K ls.length) (K.mul a c)) b) (m : Nat) :
    O.le (K.mul (E K (K.add b (K.neg (K.mul (cN K ls.length) (K.mul a c)))) (2 * m + 2)) (pwR K M L)) (H.I (EH K O H Y (2 * m + 2))) := by
  have z := z_low K O H h1 (Pq K O H q L) S Y b _ (cert_Pq K O H q h1q L (Nat.le_refl _)) hY
    (peak_sum K O H q w hq hw M c a hM hc ls hl S hS) hb m
  rw [peak_one K O H q hq M hM L (Nat.le_refl _)] at z
  exact z

end PeakZ

#print axioms PeakZ.E_nn
#print axioms PeakZ.cert_E
#print axioms PeakZ.cert_Pq
#print axioms PeakZ.z_low
#print axioms PeakZ.z_peak
