/-
  lib/QuotEval.lean — T46 shared library (G1601): the universal property of R[x]/(G) (LibMonicQuot.qR).
  A ring map φ : R → S and z ∈ S with G^φ(z) = 0 give the ring map A ↦ Σ_k φ(a_k) z^k.

    evS f n        Σ_{i<n} φ(f i) z^i
    evS_cv         deg f < a, deg g < b ⇒ evS (f ∗ g) (a + b) = evS f a · evS g b
    evS_gm         G^φ(z) = 0 ⇒ evS (G ∗ w) = 0
    cong_ev        u ≡ v (mod G) ⇒ evS u = evS v
    evq_hom        A ↦ evS (coeff A) (N + 1) is a ring homomorphism qR → S
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MonicQuot
import lib.EsymApp
import lib.HeckeHom

namespace LibQuotEval
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibMonicQuot

variable {R S : Type} (K : CRing R) (L : CRing S) (φ : R → S) (hφ : LibHeckeHom.IsHom K L φ) (z : S)

/-- Σ_{i<n} φ(f i) z^i -/
def evS (f : Nat → R) : Nat → S
  | 0 => L.zero
  | n + 1 => L.add (evS f n) (L.mul (φ (f n)) (pw L z n))

theorem evS_ext (f f' : Nat → R) (h : ∀ i, f i = f' i) : ∀ n, evS L φ z f n = evS L φ z f' n
  | 0 => rfl
  | n + 1 => by
    show L.add (evS L φ z f n) (L.mul (φ (f n)) (pw L z n)) = L.add (evS L φ z f' n) (L.mul (φ (f' n)) (pw L z n))
    rw [evS_ext f f' h n, h n]

include hφ in
theorem evS_add (f f' : Nat → R) : ∀ n, evS L φ z (fun i => K.add (f i) (f' i)) n = L.add (evS L φ z f n) (evS L φ z f' n)
  | 0 => by show L.zero = L.add L.zero L.zero; lib_ring
  | n + 1 => by
    show L.add (evS L φ z (fun i => K.add (f i) (f' i)) n) (L.mul (φ (K.add (f n) (f' n))) (pw L z n))
      = L.add (L.add (evS L φ z f n) (L.mul (φ (f n)) (pw L z n))) (L.add (evS L φ z f' n) (L.mul (φ (f' n)) (pw L z n)))
    rw [evS_add f f' n, hφ.2.2.1]
    generalize evS L φ z f n = a; generalize evS L φ z f' n = b; generalize φ (f n) = c; generalize φ (f' n) = d
    generalize pw L z n = w; lib_ring

include hφ in
theorem evS_smul (c : R) (f : Nat → R) : ∀ n, evS L φ z (fun i => K.mul c (f i)) n = L.mul (φ c) (evS L φ z f n)
  | 0 => by show L.zero = L.mul (φ c) L.zero; lib_ring
  | n + 1 => by
    show L.add (evS L φ z (fun i => K.mul c (f i)) n) (L.mul (φ (K.mul c (f n))) (pw L z n))
      = L.mul (φ c) (L.add (evS L φ z f n) (L.mul (φ (f n)) (pw L z n)))
    rw [evS_smul c f n, hφ.2.2.2]
    generalize evS L φ z f n = a; generalize φ c = b; generalize φ (f n) = d; generalize pw L z n = w; lib_ring

include hφ in
theorem evS_zero (f : Nat → R) (hf : ∀ i, f i = K.zero) : ∀ n, evS L φ z f n = L.zero
  | 0 => rfl
  | n + 1 => by
    show L.add (evS L φ z f n) (L.mul (φ (f n)) (pw L z n)) = L.zero
    rw [evS_zero f hf n, hf n, hφ.1]; generalize pw L z n = w; lib_ring

include hφ in
theorem evS_supp (f : Nat → R) (a : Nat) (hf : Supp K f a) : ∀ d, evS L φ z f (a + d) = evS L φ z f a
  | 0 => rfl
  | d + 1 => by
    show L.add (evS L φ z f (a + d)) (L.mul (φ (f (a + d))) (pw L z (a + d))) = _
    rw [evS_supp f a hf d, hf (a + d) (Nat.le_add_right a d), hφ.1]
    generalize evS L φ z f a = u; generalize pw L z (a + d) = w; lib_ring

include hφ in
theorem evS_supp' (f : Nat → R) {a n : Nat} (hf : Supp K f a) (h : a ≤ n) : evS L φ z f n = evS L φ z f a := by
  obtain ⟨d, hd⟩ := le_split a n h
  rw [hd, Nat.add_comm d a]; exact evS_supp K L φ hφ z f a hf d

include hφ in
theorem evS_sh (f : Nat → R) : ∀ n, evS L φ z (sh K f) (n + 1) = L.mul z (evS L φ z f n)
  | 0 => by
    show L.add L.zero (L.mul (φ K.zero) (pw L z 0)) = L.mul z L.zero
    rw [hφ.1]; generalize pw L z 0 = w; lib_ring
  | n + 1 => by
    show L.add (evS L φ z (sh K f) (n + 1)) (L.mul (φ (f n)) (L.mul (pw L z n) z))
      = L.mul z (L.add (evS L φ z f n) (L.mul (φ (f n)) (pw L z n)))
    rw [evS_sh f n]
    generalize evS L φ z f n = a; generalize φ (f n) = b; generalize pw L z n = w; lib_ring

include hφ in
theorem evS_dl (c : R) : ∀ n, evS L φ z (dl K c) (n + 1) = φ c
  | 0 => by
    show L.add L.zero (L.mul (φ c) L.one) = φ c
    generalize φ c = b; lib_ring
  | n + 1 => by
    show L.add (evS L φ z (dl K c) (n + 1)) (L.mul (φ K.zero) (pw L z (n + 1))) = φ c
    rw [evS_dl c n, hφ.1]; generalize φ c = b; generalize pw L z (n + 1) = w; lib_ring

include hφ in
/-- f = f₀ + x·f′ evaluated -/
theorem evS_split (f : Nat → R) (n : Nat) :
    evS L φ z f (n + 1) = L.add (φ (f 0)) (L.mul z (evS L φ z (fun i => f (i + 1)) n)) := by
  rw [evS_ext L φ z f _ (split_g K f) (n + 1), evS_add K L φ hφ z, evS_dl K L φ hφ z, evS_sh K L φ hφ z]

include hφ in
/-- **Evaluation of a product.** -/
theorem evS_cv : ∀ (a b : Nat) (f g : Nat → R), Supp K f a → Supp K g b →
    evS L φ z (cv K f g) (a + b) = L.mul (evS L φ z f a) (evS L φ z g b)
  | 0, b, f, g, hf, _ => by
    rw [evS_zero K L φ hφ z _ (fun k => cv_zero_f K f g (fun i => hf i (Nat.zero_le i)) k)]
    show L.zero = L.mul L.zero _; generalize evS L φ z g b = u; lib_ring
  | a + 1, b, f, g, hf, hg => by
    have hf' : Supp K (fun i => f (i + 1)) a := fun i hi => hf (i + 1) (Nat.succ_le_succ hi)
    have ecv : ∀ k, cv K f g k = K.add (K.mul (f 0) (g k)) (sh K (cv K (fun i => f (i + 1)) g) k) := fun k => by
      rw [cv_ext K k f (fun j => K.add (dl K (f 0) j) (sh K (fun i => f (i + 1)) j)) g g (split_g K f) (fun _ => rfl),
        cv_add_l, cv_comm K k (dl K (f 0)), cv_dl_r, LibEsymApp.cv_sh_l']
      generalize g k = u; generalize f 0 = v; generalize sh K (cv K (fun i => f (i + 1)) g) k = w; lib_ring
    rw [show a + 1 + b = (a + b) + 1 by lib_nat, evS_ext L φ z _ _ ecv, evS_add K L φ hφ z, evS_smul K L φ hφ z,
      evS_sh K L φ hφ z, evS_cv a b _ g hf' hg, evS_split K L φ hφ z f a,
      evS_supp' K L φ hφ z g hg (show b ≤ a + b + 1 from Nat.le_trans (Nat.le_add_left b a) (Nat.le_succ _))]
    generalize evS L φ z (fun i => f (i + 1)) a = u; generalize evS L φ z g b = v; generalize φ (f 0) = w; lib_ring

include hφ in
theorem evS_shN : ∀ (r D : Nat) (w : Nat → R), evS L φ z (shN K r w) (r + D) = L.mul (pw L z r) (evS L φ z w D)
  | 0, D, w => by
    rw [Nat.zero_add]; show evS L φ z w D = L.mul L.one (evS L φ z w D); generalize evS L φ z w D = u; lib_ring
  | r + 1, D, w => by
    rw [show r + 1 + D = (r + D) + 1 by lib_nat]
    show evS L φ z (sh K (shN K r w)) (r + D + 1) = L.mul (L.mul (pw L z r) z) (evS L φ z w D)
    rw [evS_sh K L φ hφ z, evS_shN r D w]
    generalize pw L z r = a; generalize evS L φ z w D = u; lib_ring

theorem le_of_add_r {D j : Nat} : ∀ r, D + r ≤ j + r → D ≤ j
  | 0, h => h
  | r + 1, h => le_of_add_r r (Nat.le_of_succ_le_succ h)

theorem supp_gm (g : Nat → R) (r D : Nat) (hg : Supp K g r) (w : Nat → R) (hw : Supp K w D) : Supp K (gm K g r w) (r + D) :=
  fun i hi => by
    show K.add (cv K g w i) (shN K r w i) = K.zero
    obtain ⟨j, hj⟩ := le_split r i (Nat.le_trans (Nat.le_add_right r D) hi)
    rw [supp_cv K hg hw i hi, hj, shN_hi, hw j (by
      rw [hj] at hi; exact le_of_add_r r (show D + r ≤ j + r by rw [Nat.add_comm D r]; exact hi))]
    lib_ring

include hφ in
/-- **G ∗ w evaluates to 0 at a root of G.** -/
theorem evS_gm (g : Nat → R) (r D : Nat) (hg : Supp K g r) (hz : L.add (evS L φ z g r) (pw L z r) = L.zero)
    (w : Nat → R) (hw : Supp K w D) : evS L φ z (gm K g r w) (r + D) = L.zero := by
  rw [evS_ext L φ z (gm K g r w) (fun i => K.add (cv K g w i) (shN K r w i)) (fun _ => rfl), evS_add K L φ hφ z,
    evS_cv K L φ hφ z r D g w hg hw, evS_shN K L φ hφ z r D w]
  rw [show L.add (L.mul (evS L φ z g r) (evS L φ z w D)) (L.mul (pw L z r) (evS L φ z w D))
      = L.mul (L.add (evS L φ z g r) (pw L z r)) (evS L φ z w D) by
        generalize evS L φ z g r = a; generalize pw L z r = b; generalize evS L φ z w D = c; lib_ring, hz]
  generalize evS L φ z w D = c; lib_ring

include hφ in
/-- **Congruent sequences have the same value.** -/
theorem cong_ev (g : Nat → R) (r : Nat) (hg : Supp K g r) (hz : L.add (evS L φ z g r) (pw L z r) = L.zero)
    {u v : Nat → R} (h : Cong K g r u v) (n : Nat) (hu : Supp K u n) (hv : Supp K v n) :
    evS L φ z u n = evS L φ z v n :=
  match h with
  | ⟨w, D, hw, e⟩ => by
    have big := evS_supp K L φ hφ z u n hu (r + D)
    have big' := evS_supp K L φ hφ z v n hv (r + D)
    rw [← big, ← big', evS_ext L φ z u _ e, evS_add K L φ hφ z,
      evS_supp' K L φ hφ z _ (supp_gm K g r D hg w hw) (Nat.le_add_left (r + D) n), evS_gm K L φ hφ z g r D hg hz w hw]
    generalize evS L φ z v (n + (r + D)) = a; lib_ring

/-- the evaluation map on R[x]/(G) -/
def evq (N : Nat) (A : TP R N) : S := evS L φ z (coeff K N A) (N + 1)

include hφ in
/-- **Universal property of R[x]/(G).** -/
theorem evq_hom (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1))
    (hz : L.add (evS L φ z g (N + 1)) (pw L z (N + 1)) = L.zero) :
    LibHeckeHom.IsHom (qR K N g hg) L (evq K L φ z N) := by
  refine ⟨?_, ?_, fun A B => ?_, fun A B => ?_⟩
  · exact evS_zero K L φ hφ z _ (fun i => coeff_build_s K N (f := fun _ => K.zero) (fun _ _ => rfl) i) (N + 1)
  · have s1 : Supp K (dl K K.one) (N + 1) := fun i hi => by
      cases i with
      | zero => exact absurd hi (Nat.not_succ_le_zero N)
      | succ i => rfl
    show evS L φ z (coeff K N (build N (dl K K.one))) (N + 1) = L.one
    rw [evS_ext L φ z _ _ (coeff_build_s K N s1), evS_dl K L φ hφ z, hφ.2.1]
  · show evS L φ z (coeff K N (build N (fun k => K.add (coeff K N A k) (coeff K N B k)))) (N + 1)
      = L.add (evS L φ z (coeff K N A) (N + 1)) (evS L φ z (coeff K N B) (N + 1))
    rw [evS_ext L φ z _ _ (coeff_build_s K N (fun i hi => by
        show K.add _ _ = K.zero; rw [supp_coeff K N A i hi, supp_coeff K N B i hi]; lib_ring)), evS_add K L φ hφ z]
  · have sA := supp_coeff K N A
    have sB := supp_coeff K N B
    have sP := supp_cv2 K N sA sB
    have sX := fred_supp K g N hg N _ sP
    show evS L φ z (coeff K N ((qR K N g hg).mul A B)) (N + 1) = L.mul (evS L φ z (coeff K N A) (N + 1)) (evS L φ z (coeff K N B) (N + 1))
    rw [evS_ext L φ z _ _ (coeff_qmul K N g hg A B), ← evS_cv K L φ hφ z (N + 1) (N + 1) _ _ sA sB,
      ← evS_supp' K L φ hφ z _ sX (Nat.le_add_right (N + 1) N),
      evS_supp' K L φ hφ z _ sP (show N + 1 + N ≤ N + 1 + (N + 1) from Nat.add_le_add_left (Nat.le_succ N) _)]
    exact cong_ev K L φ hφ z g (N + 1) hg hz (cong_symm K g (N + 1) (fred_cong K g N hg N _ _ sP)) _
      (supp_mono K sX (Nat.le_add_right (N + 1) N)) sP

end LibQuotEval

#print axioms LibQuotEval.evS_cv
#print axioms LibQuotEval.evS_gm
#print axioms LibQuotEval.cong_ev
#print axioms LibQuotEval.evq_hom

#print axioms LibQuotEval.evS_ext
#print axioms LibQuotEval.evS_add
#print axioms LibQuotEval.evS_smul
#print axioms LibQuotEval.evS_zero
#print axioms LibQuotEval.evS_supp
#print axioms LibQuotEval.evS_supp'
#print axioms LibQuotEval.evS_sh
#print axioms LibQuotEval.evS_dl
#print axioms LibQuotEval.evS_split
#print axioms LibQuotEval.evS_shN
#print axioms LibQuotEval.le_of_add_r
#print axioms LibQuotEval.supp_gm
