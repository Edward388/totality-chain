/-
  ym/WilsonGram — T45, cycle 97 (node L3', Lad5 input): the Wilson crossing kernel is a nonnegative sum of Gram kernels.

  For link variables written in real coordinates (SU(2) = unit quaternions, g·h = Re tr(g h†)/… = Σ_a g_a h_a), the
  crossing weight of a reflection-crossing plaquette is e^{β g·h}. Here, in any commutative ring with a positivity
  predicate:
    dot_gram        g·h = Σ_a g_a h_a is a Gram kernel with coefficients 1
    pow_gram        (ker L)^k is a Gram kernel (Gram lists multiply, YMChain.gram_mul), coefficients stay ≥ 0
    series_gram     Σ_{k<N} c_k (g·h)^k with c_k ≥ 0 is a Gram kernel with nonnegative coefficients
    wilson_rp       hence Σ_x Σ_y F(x) F(y) Σ_{k<N} c_k (x·y)^k ≥ 0  (reflection positivity, every truncation)
  With c_k = β^k/k! the truncations converge to e^{β g·h}; positivity passes to the limit (closedness of ≥ 0 in ℝ,
  the only cited step). This replaces the citation L3' (Osterwalder–Seiler) by a proof up to that limit.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Flow2D

namespace WilsonGram

open YMChain LinkIntegral

variable {R : Type} (K : DetChain.CRing R) {X : Type}

def oneG : List (R × (X → R)) := [(K.one, fun _ => K.one)]

def scaleG (c : R) (L : List (R × (X → R))) : List (R × (X → R)) := L.map (fun p => (K.mul c p.1, p.2))

def powG (L : List (R × (X → R))) : Nat → List (R × (X → R))
  | 0 => oneG K
  | k + 1 => prodG K (powG L k) L

def dotG {α : Type} (A : List α) (v : X → α → R) : List (R × (X → R)) := A.map (fun a => (K.one, fun x => v x a))

def seriesG (c : Nat → R) (L : List (R × (X → R))) : Nat → List (R × (X → R))
  | 0 => []
  | N + 1 => seriesG c L N ++ scaleG K (c N) (powG K L N)

def series (c : Nat → R) (t : R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (series c t N) (K.mul (c N) (pwR K t N))

theorem ker_app (L1 L2 : List (R × (X → R))) (x y : X) : ker K (L1 ++ L2) x y = K.add (ker K L1 x y) (ker K L2 x y) :=
  sumK_append K _ L1 L2

theorem ker_scale (c : R) (L : List (R × (X → R))) (x y : X) : ker K (scaleG K c L) x y = K.mul c (ker K L x y) := by
  show sumK K _ (L.map _) = _
  rw [sumK_map]
  show _ = K.mul c (sumK K _ L)
  rw [mul_sumK]
  exact sumK_ext K _ _ (fun p => by
    show K.mul (K.mul (K.mul c p.1) (p.2 x)) (p.2 y) = K.mul c (K.mul (K.mul p.1 (p.2 x)) (p.2 y))
    rw [K.mul_assoc c p.1, K.mul_assoc c]) L

theorem ker_one (x y : X) : ker K (oneG K) x y = K.one := by
  show K.add (K.mul (K.mul K.one K.one) K.one) K.zero = K.one
  rw [DetChain.add_zero', K.one_mul, K.one_mul]

theorem ker_pow (L : List (R × (X → R))) (x y : X) : ∀ k, ker K (powG K L k) x y = pwR K (ker K L x y) k
  | 0 => ker_one K x y
  | k + 1 => by
    show ker K (prodG K (powG K L k) L) x y = K.mul (pwR K (ker K L x y) k) (ker K L x y)
    rw [gram_mul, ker_pow L x y k]

theorem ker_dot {α : Type} (A : List α) (v : X → α → R) (x y : X) :
    ker K (dotG K A v) x y = sumK K (fun a => K.mul (v x a) (v y a)) A := by
  show sumK K _ (A.map _) = _
  rw [sumK_map]
  exact sumK_ext K _ _ (fun a => by show K.mul (K.mul K.one (v x a)) (v y a) = _; rw [K.one_mul]) A

theorem ker_series (c : Nat → R) (L : List (R × (X → R))) (x y : X) :
    ∀ N, ker K (seriesG K c L N) x y = series K c (ker K L x y) N
  | 0 => rfl
  | N + 1 => by
    show ker K (seriesG K c L N ++ scaleG K (c N) (powG K L N)) x y = _
    rw [ker_app, ker_scale, ker_pow, ker_series c L x y N]
    rfl

theorem allNN_app (P : Positivity K) : ∀ L1 L2 : List (R × (X → R)), AllNN K P L1 → AllNN K P L2 → AllNN K P (L1 ++ L2)
  | [], _, _, h2 => h2
  | _ :: L1, L2, h1, h2 => ⟨h1.1, allNN_app P L1 L2 h1.2 h2⟩

theorem allNN_scale (P : Positivity K) (c : R) (hc : P.nn c) : ∀ L : List (R × (X → R)), AllNN K P L →
    AllNN K P (scaleG K c L)
  | [], _ => trivial
  | _ :: L, h => ⟨P.nn_mul _ _ hc h.1, allNN_scale P c hc L h.2⟩

theorem allNN_one (P : Positivity K) : AllNN K P (oneG K (X := X)) := by
  refine ⟨?_, trivial⟩
  have := P.nn_sq K.one
  rw [K.one_mul] at this
  exact this

theorem allNN_pow (P : Positivity K) (L : List (R × (X → R))) (hL : AllNN K P L) : ∀ k, AllNN K P (powG K L k)
  | 0 => allNN_one K P
  | k + 1 => gram_mul_nn K P _ _ (allNN_pow P L hL k) hL

theorem allNN_dot {α : Type} (P : Positivity K) (A : List α) (v : X → α → R) : AllNN K P (dotG K A v) := by
  have h1 : P.nn K.one := by have := P.nn_sq K.one; rw [K.one_mul] at this; exact this
  show AllNN K P (A.map _)
  induction A with
  | nil => trivial
  | cons a A ih => exact ⟨h1, ih⟩

theorem allNN_series (P : Positivity K) (c : Nat → R) (hc : ∀ k, P.nn (c k)) (L : List (R × (X → R)))
    (hL : AllNN K P L) : ∀ N, AllNN K P (seriesG K c L N)
  | 0 => trivial
  | N + 1 => allNN_app K P _ _ (allNN_series P c hc L hL N) (allNN_scale K P _ (hc N) _ (allNN_pow K P L hL N))

/-- **Reflection positivity of every truncation of the Wilson crossing kernel.** -/
theorem wilson_rp {α : Type} (P : Positivity K) (A : List α) (v : X → α → R) (c : Nat → R) (hc : ∀ k, P.nn (c k))
    (F : X → R) (xs : List X) (N : Nat) :
    P.nn (sumK K (fun x => sumK K (fun y => K.mul (K.mul (F x) (F y))
      (series K c (sumK K (fun a => K.mul (v x a) (v y a)) A) N)) xs) xs) := by
  have h := rp_nonneg K P F xs (seriesG K c (dotG K A v) N) (allNN_series K P c hc _ (allNN_dot K P A v) N)
  have e : ∀ x y, ker K (seriesG K c (dotG K A v) N) x y = series K c (sumK K (fun a => K.mul (v x a) (v y a)) A) N :=
    fun x y => by rw [ker_series, ker_dot]
  rw [sumK_ext K _ _ (fun x => sumK_ext K _ _ (fun y => by rw [e x y]) xs)] at h
  exact h

end WilsonGram

#print axioms WilsonGram.ker_series
#print axioms WilsonGram.allNN_series
#print axioms WilsonGram.wilson_rp
