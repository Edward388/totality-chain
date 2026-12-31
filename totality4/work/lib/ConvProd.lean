/-
  lib/ConvProd.lean — T46 shared library (G2035–G2036, for agent1 T51): truncated products and geometric factors.

    prodF_append     prodF a (l₁ ++ l₂) = prodF (prodF a l₁) l₂
    prefix_stable    every factor of l₂ has n > T ⇒ coefficients t ≤ T of prodF a (l₁ ++ l₂) and prodF a l₁ agree
    conv_ext_r       b = b' pointwise ⇒ conv a b = conv a b'
    sR, sRn          shift right by 1 and by n (multiplication by q, qⁿ)
    conv_sR          conv a (sR b) (T+1) = conv a b T,  conv a (sR b) 0 = 0
    conv_sRn_hi/lo   conv a (sRn n b) (n + t) = conv a b t,  t < n ⇒ conv a (sRn n b) t = 0
    geo_hi / geo_lo  b = 1 + qⁿ·b (b = 1/(1 − qⁿ)) ⇒ conv a b (n + t) = a (n+t) + conv a b t,  t < n ⇒ conv a b t = a t
    geo1_eq          the all-ones sequence satisfies b = 1 + q·b
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvTrunc

namespace LibConvProd
open DetChain LibRing YMChain LibAntiTri LibAntiSym LibConvAnti LibConvTrunc

variable {R : Type} (K : CRing R)

theorem prodF_append : ∀ (l1 l2 : List (Nat × R)) (a : Nat → R), prodF K a (l1 ++ l2) = prodF K (prodF K a l1) l2
  | [], _, _ => rfl
  | p :: l1, l2, a => prodF_append l1 l2 (conv K a (binom1 K p.2 p.1))

/-- **Prefix stability.** -/
theorem prefix_stable (T : Nat) (l1 l2 : List (Nat × R)) (a : Nat → R) (h2 : AllGt T l2) (t : Nat) (ht : t ≤ T) :
    prodF K a (l1 ++ l2) t = prodF K a l1 t := by
  rw [prodF_append K l1 l2 a]; exact prodF_stable K T l2 _ h2 t ht

theorem conv_ext_r (a b b' : Nat → R) (h : ∀ k, b k = b' k) : ∀ T, conv K a b T = conv K a b' T
  | T => by rw [conv_anti K T a b, conv_anti K T a b']; exact anti_ext' T _ _ (fun j k => by rw [h k])
where
  anti_ext' : ∀ T (F G : Nat → Nat → R), (∀ j k, F j k = G j k) → anti K F T = anti K G T
    | 0, _, _, h => h 0 0
    | T + 1, F, G, h => by
      show K.add (F 0 (T + 1)) (anti K (fun j k => F (j + 1) k) T) = K.add (G 0 (T + 1)) (anti K (fun j k => G (j + 1) k) T)
      rw [h 0 (T + 1), anti_ext' T (fun j k => F (j + 1) k) (fun j k => G (j + 1) k) (fun j k => h (j + 1) k)]

def sR (h : Nat → R) : Nat → R
  | 0 => K.zero
  | k + 1 => h k

def sRn : Nat → (Nat → R) → Nat → R
  | 0, f => f
  | n + 1, f => sR K (sRn n f)

theorem conv_sR (a b : Nat → R) (T : Nat) : conv K a (sR K b) (T + 1) = conv K a b T := by
  rw [swap_form K a (sR K b) (T + 1), swap_form K a b T]
  show K.add (K.mul (a (T + 1)) K.zero) (anti K (fun j k => K.mul (a k) (b j)) T) = anti K (fun j k => K.mul (a k) (b j)) T
  generalize anti K (fun j k => K.mul (a k) (b j)) T = A; generalize a (T + 1) = x; lib_ring

theorem conv_sR_zero (a b : Nat → R) : conv K a (sR K b) 0 = K.zero := by
  show K.mul (a 0) K.zero = K.zero; generalize a 0 = x; lib_ring

theorem conv_sRn_hi (a : Nat → R) : ∀ n (b : Nat → R) t, conv K a (sRn K n b) (n + t) = conv K a b t
  | 0, b, t => by rw [Nat.zero_add]; rfl
  | n + 1, b, t => by
    rw [Nat.succ_add]
    show conv K a (sR K (sRn K n b)) (n + t + 1) = conv K a b t
    rw [conv_sR K a (sRn K n b) (n + t), conv_sRn_hi a n b t]

theorem conv_sRn_lo (a : Nat → R) : ∀ n (b : Nat → R) t, t < n → conv K a (sRn K n b) t = K.zero
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, b, 0, _ => conv_sR_zero K a (sRn K n b)
  | n + 1, b, t + 1, h => by
    show conv K a (sR K (sRn K n b)) (t + 1) = K.zero
    rw [conv_sR K a (sRn K n b) t]
    exact conv_sRn_lo a n b t (Nat.lt_of_succ_lt_succ h)

theorem conv_one (a : Nat → R) (t : Nat) : conv K a (spike K K.one 0) t = a t := by
  have h1 := conv_spike_hi K a 0 (spike K K.one 0) (spike_or K K.one 0) t
  rw [Nat.zero_add, spike_at] at h1
  rw [h1]; generalize a t = x; lib_ring

/-- **Geometric factor, high coefficients.** -/
theorem geo_hi (a b : Nat → R) (n : Nat) (hb : ∀ j, b j = K.add (spike K K.one 0 j) (sRn K n b j)) (t : Nat) :
    conv K a b (n + t) = K.add (a (n + t)) (conv K a b t) := by
  rw [conv_ext_r K a b _ hb (n + t), conv_add_r K (n + t) a, conv_one K a (n + t), conv_sRn_hi K a n b t]

/-- **Geometric factor, low coefficients.** -/
theorem geo_lo (a b : Nat → R) (n : Nat) (hb : ∀ j, b j = K.add (spike K K.one 0 j) (sRn K n b j)) (t : Nat) (ht : t < n) :
    conv K a b t = a t := by
  rw [conv_ext_r K a b _ hb t, conv_add_r K t a, conv_one K a t, conv_sRn_lo K a n b t ht]
  generalize a t = x; lib_ring

theorem geo1_eq : ∀ j, (fun _ => K.one) j = K.add (spike K K.one 0 j) (sRn K 1 (fun _ => K.one) j)
  | 0 => by show K.one = K.add K.one K.zero; lib_ring
  | _ + 1 => by show K.one = K.add K.zero K.one; lib_ring

end LibConvProd

#print axioms LibConvProd.prodF_append
#print axioms LibConvProd.prefix_stable
#print axioms LibConvProd.conv_ext_r
#print axioms LibConvProd.conv_sRn_hi
#print axioms LibConvProd.conv_sRn_lo
#print axioms LibConvProd.geo_hi
#print axioms LibConvProd.geo_lo
#print axioms LibConvProd.geo1_eq

#print axioms LibConvProd.conv_sR
#print axioms LibConvProd.conv_sR_zero
#print axioms LibConvProd.conv_one
