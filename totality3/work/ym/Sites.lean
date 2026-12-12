/-
  ym/Sites — T45, cycle 71 (Lad3 step 12): iterated integrals over named links.

  A gauge field is a function f : S → G on link names S (DecidableEq). For a list of sites ss,
    IntS ss Φ f = μ(g₁ ↦ μ(g₂ ↦ ⋯ Φ(f[s₁ := g₁, s₂ := g₂, …]) ⋯)),
  i.e. the integral over the links in ss with the others fixed at f.
    IntS_app        IntS (l₁ ++ l₂) Φ f = IntS l₁ (IntS l₂ Φ) f
    IntS_const      if Φ ignores the links of ss, IntS ss Φ f = Φ f          (μ normalised)
    IntS_ext        pointwise equal integrands (on all fields) give equal integrals
    IntS_smul       constants (functions of links outside ss) factor out
    IntS_row        integrating a row of distinct sites s_0…s_{n−1} is the list integral It_n of Strip2D

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Peel

namespace Sites

open YMChain LinkIntegral Strip2D MaskSum

variable {R : Type} (K : DetChain.CRing R) {G : Type} {S : Type} [DecidableEq S]

def upd (f : S → G) (s : S) (g : G) : S → G := fun s' => if s' = s then g else f s'

def IntS (μ : (G → R) → R) : List S → ((S → G) → R) → (S → G) → R
  | [], Φ, f => Φ f
  | s :: ss, Φ, f => μ (fun g => IntS μ ss Φ (upd f s g))

variable (μ : (G → R) → R)

theorem IntS_app (hμ : Lin K μ) : ∀ (l₁ l₂ : List S) (Φ : (S → G) → R) (f : S → G),
    IntS μ (l₁ ++ l₂) Φ f = IntS μ l₁ (IntS μ l₂ Φ) f
  | [], _, _, _ => rfl
  | s :: l₁, l₂, Φ, f => by
    show μ (fun g => IntS μ (l₁ ++ l₂) Φ (upd f s g)) = μ (fun g => IntS μ l₁ (IntS μ l₂ Φ) (upd f s g))
    rw [hμ.ext _ _ (fun g => IntS_app hμ l₁ l₂ Φ (upd f s g))]

theorem IntS_ext (hμ : Lin K μ) : ∀ (ss : List S) (Φ Ψ : (S → G) → R), (∀ f, Φ f = Ψ f) → ∀ f, IntS μ ss Φ f = IntS μ ss Ψ f
  | [], _, _, h, f => h f
  | s :: ss, Φ, Ψ, h, f => hμ.ext _ _ (fun g => IntS_ext hμ ss Φ Ψ h (upd f s g))

theorem mu_const (hμ : Lin K μ) (hμ1 : μ (fun _ => K.one) = K.one) (c : R) : μ (fun _ => c) = c := by
  have := hμ.smul c (fun _ => K.one)
  rw [hμ1, K.mul_comm c K.one, K.one_mul] at this
  exact this

/-- Φ does not depend on the links in ss. -/
def Indep (ss : List S) (Φ : (S → G) → R) : Prop := ∀ s, memL s ss → ∀ f g, Φ (upd f s g) = Φ f

theorem IntS_const (hμ : Lin K μ) (hμ1 : μ (fun _ => K.one) = K.one) : ∀ (ss : List S) (Φ : (S → G) → R), Indep ss Φ →
    ∀ f, IntS μ ss Φ f = Φ f
  | [], _, _, _ => rfl
  | s :: ss, Φ, h, f => by
    show μ (fun g => IntS μ ss Φ (upd f s g)) = Φ f
    rw [hμ.ext _ (fun _ => Φ f) (fun g => by
      rw [IntS_const hμ hμ1 ss Φ (fun s' hs' => h s' (Or.inr hs')) (upd f s g), h s (Or.inl rfl) f g])]
    exact mu_const K μ hμ hμ1 _

theorem IntS_smul (hμ : Lin K μ) : ∀ (ss : List S) (a : (S → G) → R) (Φ : (S → G) → R), Indep ss a →
    ∀ f, IntS μ ss (fun f' => K.mul (a f') (Φ f')) f = K.mul (a f) (IntS μ ss Φ f)
  | [], _, _, _, _ => rfl
  | s :: ss, a, Φ, h, f => by
    show μ (fun g => IntS μ ss (fun f' => K.mul (a f') (Φ f')) (upd f s g)) = K.mul (a f) (μ (fun g => IntS μ ss Φ (upd f s g)))
    rw [hμ.ext _ (fun g => K.mul (a f) (IntS μ ss Φ (upd f s g))) (fun g => by
      rw [IntS_smul hμ ss a Φ (fun s' hs' => h s' (Or.inr hs')) (upd f s g), h s (Or.inl rfl) f g]), hμ.smul]

/-- The values of a field along a list of sites. -/
def vals (f : S → G) : List S → List G
  | [] => []
  | s :: ss => f s :: vals f ss

/-- Distinct sites. -/
def nodupS : List S → Prop
  | [] => True
  | s :: ss => ¬ memL s ss ∧ nodupS ss

theorem vals_upd_notin (f : S → G) (s : S) (g : G) : ∀ ss : List S, ¬ memL s ss → vals (upd f s g) ss = vals f ss
  | [], _ => rfl
  | s' :: ss, h => by
    show (if s' = s then g else f s') :: vals (upd f s g) ss = f s' :: vals f ss
    rw [ineg (fun e => h (Or.inl e.symm)), vals_upd_notin f s g ss (fun h' => h (Or.inr h'))]

/-- **A row of distinct sites is a list integral** (the integrand may also depend on links outside the row). -/
theorem IntS_row (hμ : Lin K μ) : ∀ (ss : List S) (F : (S → G) → List G → R), nodupS ss →
    (∀ s, memL s ss → ∀ f' g c, F (upd f' s g) c = F f' c) →
    ∀ f, IntS μ ss (fun f' => F f' (vals f' ss)) f = It μ ss.length (F f)
  | [], _, _, _, _ => rfl
  | s :: ss, F, hnd, hF, f => by
    show μ (fun g => IntS μ ss (fun f' => F f' (f' s :: vals f' ss)) (upd f s g))
      = μ (fun g => It μ ss.length (fun c => F f (g :: c)))
    refine hμ.ext _ _ (fun g => ?_)
    have ih := IntS_row hμ ss (fun f' c => F f' (f' s :: c)) hnd.2 (fun s' hs' f' g' c => by
      show F (upd f' s' g') ((upd f' s' g') s :: c) = F f' (f' s :: c)
      have hne : s ≠ s' := fun e => hnd.1 (e ▸ hs')
      rw [show (upd f' s' g') s = f' s from ineg hne, hF s' (Or.inr hs') f' g' _]) (upd f s g)
    rw [ih]
    refine It_ext K μ hμ _ _ _ (fun c => ?_)
    show F (upd f s g) ((upd f s g) s :: c) = F f (g :: c)
    rw [show (upd f s g) s = g from ip rfl, hF s (Or.inl rfl) f g]

end Sites

#print axioms Sites.IntS_app
#print axioms Sites.IntS_const
#print axioms Sites.IntS_smul
#print axioms Sites.IntS_row
