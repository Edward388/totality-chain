/-
  lib/EtaQuotL.lean — T46 shared library (G2056, for agent1 T51): eta quotients — products of factors 1 + c qⁿ and
  1/(1 − qⁿ) — with a list implementation the kernel evaluates and its soundness.

    geoT m r j       countdown sequence; geoT m 0 is the indicator of multiples of m+1 (no %, no subtraction)
    geoT_shift       geoT m r = sRn r (geoT m 0)  (r ≤ m)
    geo_fe           geoT m 0 = 1 + q^{m+1}·geoT m 0     (so geoT m 0 = 1/(1 − q^{m+1}); ConvProd.geo_hi/lo apply)
    Fac              bin n c (factor 1 + c qⁿ) | geo m (factor 1/(1 − q^{m+1}))
    prodG / prodGL   abstract product over ℤ and its truncated list version
    prodGL_sound     t < T ⇒ nthD (prodGL T a l) t = prodG (nthD a) l t
    prodG_stable     factors whose exponent exceeds T leave the coefficients t ≤ T unchanged
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvAssoc
import lib.ConvEuler

namespace LibEtaQuotL
open DetChain LibRing LibConvAnti LibConvTrunc LibConvProd LibConvList LibConvEuler LibConvAssoc

section
variable {R : Type} (K : CRing R)

def geoT (m : Nat) : Nat → Nat → R
  | 0, 0 => K.one
  | _ + 1, 0 => K.zero
  | 0, j + 1 => geoT m m j
  | r + 1, j + 1 => geoT m r j

theorem geoT_shift (m : Nat) : ∀ r, r ≤ m → ∀ i, geoT K m r i = sRn K r (geoT K m 0) i
  | 0, _, _ => rfl
  | _ + 1, _, 0 => rfl
  | r + 1, h, i + 1 => geoT_shift m r (Nat.le_of_succ_le h) i

/-- **Functional equation of the geometric factor.** -/
theorem geo_fe (m : Nat) : ∀ j, geoT K m 0 j = K.add (spike K K.one 0 j) (sRn K (m + 1) (geoT K m 0) j)
  | 0 => by show K.one = K.add K.one K.zero; lib_ring
  | j + 1 => by
    show geoT K m m j = K.add K.zero (sRn K m (geoT K m 0) j)
    rw [geoT_shift K m m (Nat.le_refl m) j]
    generalize sRn K m (geoT K m 0) j = x; lib_ring

end

inductive Fac where
  | bin : Nat → Int → Fac
  | geo : Nat → Fac

def facS : Fac → Nat → Int
  | .bin n c => binom1 LibInt.intR c n
  | .geo m => geoT LibInt.intR m 0

def facL (T : Nat) : Fac → List Int
  | .bin n c => bL c n
  | .geo m => rm (geoT LibInt.intR m 0) T

theorem facL_nth (T : Nat) : ∀ (f : Fac) k, k < T → nthD (facL T f) k = facS f k
  | .bin n c, k, _ => nth_bL c n k
  | .geo _, k, hk => nth_rm T _ k hk

def prodG : (Nat → Int) → List Fac → Nat → Int
  | a, [] => a
  | a, f :: l => prodG (conv LibInt.intR a (facS f)) l

def prodGL (T : Nat) : List Int → List Fac → List Int
  | a, [] => a
  | a, f :: l => prodGL T (mulT T a (facL T f)) l

theorem conv_low_ext_r (a b b' : Nat → Int) (t : Nat) (h : ∀ k, k ≤ t → b k = b' k) :
    conv LibInt.intR a b t = conv LibInt.intR a b' t := by
  rw [conv_comm LibInt.intR a b, conv_comm LibInt.intR a b']
  exact conv_low_ext LibInt.intR a t b b' h

theorem prodGL_step (T : Nat) (f : Fac) (a : List Int) (g : Nat → Int) (h : ∀ j, j < T → nthD a j = g j)
    (j : Nat) (hj : j < T) : nthD (mulT T a (facL T f)) j = conv LibInt.intR g (facS f) j := by
  rw [mulT_sound T a _ j hj, conv_low_ext_r _ _ _ j (fun k hk => facL_nth T f k (Nat.lt_of_le_of_lt hk hj))]
  exact conv_low_ext LibInt.intR _ j _ _ (fun i hi => h i (Nat.lt_of_le_of_lt hi hj))

/-- **Soundness of the list product.** -/
theorem prodGL_sound (T : Nat) (l : List Fac) : ∀ (a : List Int) (g : Nat → Int),
    (∀ j, j < T → nthD a j = g j) → ∀ t, t < T → nthD (prodGL T a l) t = prodG g l t := by
  induction l with
  | nil => intro a g h t ht; exact h t ht
  | cons f l ih =>
    intro a g h t ht
    exact ih (mulT T a (facL T f)) (conv LibInt.intR g (facS f)) (prodGL_step T f a g h) t ht

/-- exponent of a factor -/
def facE : Fac → Nat
  | .bin n _ => n
  | .geo m => m + 1

def AllGtF (T : Nat) : List Fac → Prop
  | [] => True
  | f :: l => T < facE f ∧ AllGtF T l

theorem fac_lo (a : Nat → Int) (f : Fac) (t : Nat) (ht : t < facE f) : conv LibInt.intR a (facS f) t = a t := by
  cases f with
  | bin n c => exact conv_binom_lo LibInt.intR a c n t ht
  | geo m => exact geo_lo LibInt.intR a (geoT LibInt.intR m 0) (m + 1) (geo_fe LibInt.intR m) t ht

/-- **Stability.** -/
theorem prodG_stable (T : Nat) (l : List Fac) : ∀ (a : Nat → Int), AllGtF T l → ∀ t, t ≤ T → prodG a l t = a t := by
  induction l with
  | nil => intro a _ t _; rfl
  | cons f l ih =>
    intro a h t ht
    show prodG (conv LibInt.intR a (facS f)) l t = a t
    rw [ih _ h.2 t ht]
    exact fac_lo a f t (Nat.lt_of_le_of_lt ht h.1)

theorem prodG_append : ∀ (l1 l2 : List Fac) (a : Nat → Int), prodG a (l1 ++ l2) = prodG (prodG a l1) l2
  | [], _, _ => rfl
  | f :: l1, l2, a => prodG_append l1 l2 (conv LibInt.intR a (facS f))

/-- Demo: (1 − q)/(1 − q) ≡ 1 up to q⁹, and the partition numbers 1/Π_{n≤9}(1 − qⁿ) up to q⁹. -/
def parts9 : List Fac := [.geo 0, .geo 1, .geo 2, .geo 3, .geo 4, .geo 5, .geo 6, .geo 7, .geo 8]

theorem parts9_coefs : prodGL 10 [1] parts9 = [1, 1, 2, 3, 5, 7, 11, 15, 22, 30] := by decide +kernel

theorem partitions (extra : List Fac) (hx : AllGtF 9 extra) (t : Nat) (ht : t < 10) :
    prodG (nthD [1]) (parts9 ++ extra) t = nthD [1, 1, 2, 3, 5, 7, 11, 15, 22, 30] t := by
  rw [prodG_append, prodG_stable 9 extra _ hx t (Nat.le_of_lt_succ ht),
    ← prodGL_sound 10 parts9 [1] (nthD [1]) (fun _ _ => rfl) t ht, parts9_coefs]

end LibEtaQuotL

#print axioms LibEtaQuotL.geoT_shift
#print axioms LibEtaQuotL.geo_fe
#print axioms LibEtaQuotL.prodGL_sound
#print axioms LibEtaQuotL.prodG_stable
#print axioms LibEtaQuotL.parts9_coefs
#print axioms LibEtaQuotL.partitions

#print axioms LibEtaQuotL.facL_nth
#print axioms LibEtaQuotL.conv_low_ext_r
#print axioms LibEtaQuotL.prodGL_step
#print axioms LibEtaQuotL.fac_lo
#print axioms LibEtaQuotL.prodG_append
