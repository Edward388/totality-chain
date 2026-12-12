/-
  ym/Strip2D — T45, cycle 62 (Lad3 step 6, any compact group): the 2D exact solution of a strip of A plaquettes with
  independent plaquette variables (axial gauge), from Schur averages.

  μ : (G → R) → R a linear one-link integral (Haar on G: finite sums for finite G, the cited Haar integral for SU(2)).
  The A-link integral is iterated: I 0 F = F [], I (A+1) F = μ (g ↦ I A (c ↦ F (g :: c)))  (Fubini by construction).
  ρ : G → ι → ι → R a matrix representation on idx (dimension d = |idx|), w a plaquette weight. Schur hypothesis:
  μ(w ρ_{ik}) = λ δ_{ik}, μ(w) = z.
    I_sum, I_smul_fn         linearity of the iterated integral
    strip                    I_A(Π_k w(c_k) · (ρ(c_0)⋯ρ(c_{A−1}))_{ij}) = λ^A δ_ij
    wilson_strip             I_A(Π w · tr ρ(c_0⋯c_{A−1})) = d λ^A,      I_A(Π w) = z^A
  i.e. ⟨tr ρ(U_1⋯U_A)⟩ = d (λ/z)^A — the exact 2D area law.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.VanishH

namespace Strip2D

open YMChain LinkIntegral

variable {R : Type} (K : DetChain.CRing R) {G : Type} {ι : Type} [DecidableEq ι]

def delta (i j : ι) : R := if i = j then K.one else K.zero

def mprod (ρ : G → ι → ι → R) (idx : List ι) : List G → ι → ι → R
  | [], i, j => delta K i j
  | g :: c, i, j => sumK K (fun k => K.mul (ρ g i k) (mprod ρ idx c k j)) idx

def wprod (w : G → R) : List G → R
  | [] => K.one
  | g :: c => K.mul (w g) (wprod w c)

/-- A linear one-link integral. -/
structure Lin (μ : (G → R) → R) : Prop where
  add : ∀ f h : G → R, μ (fun g => K.add (f g) (h g)) = K.add (μ f) (μ h)
  smul : ∀ (a : R) (f : G → R), μ (fun g => K.mul a (f g)) = K.mul a (μ f)
  ext : ∀ f h : G → R, (∀ g, f g = h g) → μ f = μ h
  zero : μ (fun _ => K.zero) = K.zero

def It (μ : (G → R) → R) : Nat → (List G → R) → R
  | 0, F => F []
  | A + 1, F => μ (fun g => It μ A (fun c => F (g :: c)))

theorem It_ext (μ : (G → R) → R) (hμ : Lin K μ) : ∀ (A : Nat) (F F' : List G → R), (∀ c, F c = F' c) → It μ A F = It μ A F'
  | 0, F, F', h => h []
  | A + 1, F, F', h => hμ.ext _ _ (fun g => It_ext μ hμ A _ _ (fun c => h (g :: c)))

theorem It_smul (μ : (G → R) → R) (hμ : Lin K μ) : ∀ (A : Nat) (a : R) (F : List G → R), It μ A (fun c => K.mul a (F c)) = K.mul a (It μ A F)
  | 0, _, _ => rfl
  | A + 1, a, F => by
    show μ (fun g => It μ A (fun c => K.mul a (F (g :: c)))) = K.mul a (μ (fun g => It μ A (fun c => F (g :: c))))
    rw [← hμ.smul]
    exact hμ.ext _ _ (fun g => It_smul μ hμ A a _)

theorem It_add (μ : (G → R) → R) (hμ : Lin K μ) : ∀ (A : Nat) (F H : List G → R),
    It μ A (fun c => K.add (F c) (H c)) = K.add (It μ A F) (It μ A H)
  | 0, _, _ => rfl
  | A + 1, F, H => by
    show μ (fun g => It μ A (fun c => K.add (F (g :: c)) (H (g :: c)))) = K.add (μ _) (μ _)
    rw [← hμ.add]
    exact hμ.ext _ _ (fun g => It_add μ hμ A _ _)

theorem It_zero (μ : (G → R) → R) (hμ : Lin K μ) : ∀ A : Nat, It μ A (fun _ => K.zero) = K.zero
  | 0 => rfl
  | A + 1 => by
    show μ (fun g => It μ A (fun _ => K.zero)) = K.zero
    rw [hμ.ext _ (fun _ => K.zero) (fun g => It_zero μ hμ A), hμ.zero]

theorem It_sum {β : Type} (μ : (G → R) → R) (hμ : Lin K μ) (A : Nat) (F : β → List G → R) : ∀ l : List β,
    It μ A (fun c => sumK K (fun b => F b c) l) = sumK K (fun b => It μ A (F b)) l
  | [] => It_zero K μ hμ A
  | b :: l => by
    show It μ A (fun c => K.add (F b c) (sumK K (fun b => F b c) l)) = K.add _ _
    rw [It_add K μ hμ, It_sum μ hμ A F l]

theorem mu_sum {β : Type} (μ : (G → R) → R) (hμ : Lin K μ) (f : β → G → R) : ∀ l : List β,
    μ (fun g => sumK K (fun b => f b g) l) = sumK K (fun b => μ (f b)) l
  | [] => hμ.zero
  | b :: l => by
    show μ (fun g => K.add (f b g) (sumK K (fun b => f b g) l)) = K.add _ _
    rw [hμ.add, mu_sum μ hμ f l]

/-- **2D strip.** -/
theorem strip (μ : (G → R) → R) (hμ : Lin K μ) (ρ : G → ι → ι → R) (idx : List ι) (w : G → R) (lam : R)
    (hschur : ∀ i k, μ (fun g => K.mul (w g) (ρ g i k)) = K.mul lam (delta K i k))
    (hsel : ∀ (i j : ι), sumK K (fun k => K.mul (delta K i k) (delta K k j)) idx = delta K i j) :
    ∀ (A : Nat) (i j : ι), It μ A (fun c => K.mul (wprod K w c) (mprod K ρ idx c i j)) = K.mul (pwR K lam A) (delta K i j)
  | 0, i, j => by show K.mul K.one (delta K i j) = K.mul K.one (delta K i j); rfl
  | A + 1, i, j => by
    show μ (fun g => It μ A (fun c => K.mul (K.mul (w g) (wprod K w c))
      (sumK K (fun k => K.mul (ρ g i k) (mprod K ρ idx c k j)) idx))) = _
    have e1 : ∀ g, It μ A (fun c => K.mul (K.mul (w g) (wprod K w c)) (sumK K (fun k => K.mul (ρ g i k) (mprod K ρ idx c k j)) idx))
        = sumK K (fun k => K.mul (K.mul (w g) (ρ g i k)) (K.mul (pwR K lam A) (delta K k j))) idx := by
      intro g
      rw [It_ext K μ hμ A _ (fun c => sumK K (fun k => K.mul (K.mul (w g) (ρ g i k)) (K.mul (wprod K w c) (mprod K ρ idx c k j))) idx)
        (fun c => by
          rw [mul_sumK]
          exact sumK_ext K _ _ (fun k => by
            rw [K.mul_assoc, ← K.mul_assoc (wprod K w c), K.mul_comm (wprod K w c) (ρ g i k), K.mul_assoc (ρ g i k),
              ← K.mul_assoc (w g)]) idx),
        It_sum K μ hμ A _ idx]
      exact sumK_ext K _ _ (fun k => by rw [It_smul K μ hμ, strip μ hμ ρ idx w lam hschur hsel A k j]) idx
    rw [hμ.ext _ _ e1, mu_sum K μ hμ _ idx]
    rw [sumK_ext K _ _ (fun k => by
      rw [hμ.ext _ (fun g => K.mul (K.mul (pwR K lam A) (delta K k j)) (K.mul (w g) (ρ g i k))) (fun g => K.mul_comm _ _),
        hμ.smul, hschur])]
    -- Σ_k (λ^A δ_kj)(λ δ_ik) = λ^{A+1} δ_ij
    have e2 : ∀ k, K.mul (K.mul (pwR K lam A) (delta K k j)) (K.mul lam (delta K i k))
        = K.mul (K.mul (pwR K lam A) lam) (K.mul (delta K i k) (delta K k j)) := fun k => by
      rw [K.mul_assoc, K.mul_comm (delta K k j), K.mul_assoc lam, ← K.mul_assoc (pwR K lam A), K.mul_comm (delta K i k)]
    rw [sumK_ext K _ _ e2, ← mul_sumK, hsel]
    rfl

/-- **The Wilson loop of a strip and the partition function.** -/
theorem wilson_strip (μ : (G → R) → R) (hμ : Lin K μ) (ρ : G → ι → ι → R) (idx : List ι) (w : G → R) (lam z : R)
    (hschur : ∀ i k, μ (fun g => K.mul (w g) (ρ g i k)) = K.mul lam (delta K i k))
    (hsel : ∀ (i j : ι), sumK K (fun k => K.mul (delta K i k) (delta K k j)) idx = delta K i j)
    (hz : μ w = z) (A : Nat) :
    It μ A (fun c => K.mul (wprod K w c) (sumK K (fun i => mprod K ρ idx c i i) idx))
        = K.mul (sumK K (fun _ => K.one) idx) (pwR K lam A) ∧
      It μ A (wprod K w) = pwR K z A := by
  constructor
  · rw [It_ext K μ hμ A _ (fun c => sumK K (fun i => K.mul (wprod K w c) (mprod K ρ idx c i i)) idx) (fun c => mul_sumK K _ _ _),
      It_sum K μ hμ A _ idx, sumK_ext K _ _ (fun i => strip K μ hμ ρ idx w lam hschur hsel A i i), sumK_mul]
    refine sumK_ext K _ _ (fun i => ?_) idx
    show K.mul (pwR K lam A) (if i = i then K.one else K.zero) = K.mul K.one (pwR K lam A)
    rw [MaskSum.ip rfl, K.mul_comm]
  · induction A with
    | zero => rfl
    | succ A ih =>
      show μ (fun g => It μ A (fun c => K.mul (w g) (wprod K w c))) = K.mul (pwR K z A) z
      rw [hμ.ext _ (fun g => K.mul (w g) (It μ A (wprod K w))) (fun g => It_smul K μ hμ A (w g) _), ih]
      rw [hμ.ext _ (fun g => K.mul (pwR K z A) (w g)) (fun g => K.mul_comm _ _), hμ.smul, hz]

end Strip2D

#print axioms Strip2D.It_sum
#print axioms Strip2D.strip
#print axioms Strip2D.wilson_strip
