/-
  lang/SphereCap0 — SC_MAP step S4d (Poincaré duality for the Betti Weil cohomology), degree 0 of a sphere: the cap
  product with the fundamental cycle ∂Δ is an isomorphism H^0(∂Δ) → H_d(∂Δ). For Δ = x :: t (x not among t,
  |t| = d + 1, d ≥ 1), every 0-cocycle ψ on ∂Δ and every d-cochain χ,
      ⟨χ, ∂Δ ∩_0 ψ⟩ = ψ(x) · ⟨χ, ∂Δ⟩,                                                           (sphere_cap0)
  i.e. ∂Δ ∩ ψ = ψ(x) ∂Δ as a functional on d-cochains. A 0-cocycle is the constant ψ(x) on the vertices of Δ
  (lang/SphereCap.const0), so H^0(∂Δ) = R; the d-cycles of ∂Δ are the multiples of ∂Δ (lang/SphereHom). So
  [∂Δ] ∩ − : H^0 → H_d is ψ ↦ ψ(x)[∂Δ], an isomorphism; with lang/SphereCap this is Poincaré duality of the
  sphere in degrees 0 and d.
    sub_take1, take1, sphere_cap0
  Lean 4 core plus lang/SphereCap; proofs by hand (lib_ring), no axioms.
-/
import lang.SphereCap

namespace SphereCap0

open DetChain LibSum SimpCup SimpCob SphereTop SphereLow LibSimpCap LibSphereFund SphereCap

theorem sub_take1 (b : Nat) (s : List Nat) : ∀ l : List Nat, Sub (b :: s) l → Sub [b] l
  | [], h => False.elim h
  | c :: l, h => by
    have h' : (b = c ∧ Sub s l) ∨ Sub (b :: s) l := h
    cases h' with
    | inl h1 => exact Or.inl (And.intro h1.1 (sub_nil l))
    | inr h2 => exact Or.inr (sub_take1 b s l h2)

/-- the first vertex of a simplex of ∂Δ is a vertex of Δ. -/
theorem take1 (l : List Nat) (d : Nat) : ∀ σ : List Nat, σ.length = d + 1 → Sub σ l →
    Sub (σ.take (0 + 1)) l ∧ (σ.take (0 + 1)).length = 1
  | [], h, _ => Nat.noConfusion h
  | b :: s, _, h => And.intro (sub_take1 b s l h) rfl

section
variable {R : Type} (K : CRing R)

/-- **cap with the fundamental cycle in degree 0**: ⟨χ, ∂Δ ∩_0 ψ⟩ = ψ(x) ⟨χ, ∂Δ⟩ for 0-cocycles ψ. -/
theorem sphere_cap0 (x : Nat) (t : List Nat) (hx : memB x t = false) (d : Nat) (hd : t.length = d + 1) (hd1 : 1 < t.length)
    (χ ψ : List Nat → R)
    (hψ : ∀ τ, Sub τ (x :: t) → τ.length = 0 + 1 + 1 → τ.length ≤ t.length → cob K (0 + 1) ψ τ = K.zero) :
    ev K χ (capc K 0 ψ (bdD K d (x :: t))) = K.mul (ψ [x]) (ev K χ (bdD K d (x :: t))) := by
  rw [ev_cap, ← ev_mul]
  apply SphereHom.ev_ext_on K
  intro e he
  obtain ⟨i, hi, ei⟩ := supp_bd K d (x :: t) e he
  have hlen : e.1.length = d + 1 := by
    have h1 := len_del (x :: t) i (by
      show i < t.length + 1
      rw [hd]
      exact hi)
    rw [← ei] at h1
    exact Nat.succ.inj (h1.trans (congrArg Nat.succ hd))
  have hs : Sub e.1 (x :: t) := by
    rw [ei]
    exact sub_del (x :: t) i
  obtain ⟨hsub, hl1⟩ := take1 (x :: t) d e.1 hlen hs
  show K.mul (ψ (e.1.take (0 + 1))) (χ (e.1.drop 0)) = K.mul (ψ [x]) (χ e.1)
  rw [const0 K x t hx hd1 ψ hψ (e.1.take (0 + 1)) hsub hl1]
  rfl

end

end SphereCap0

#print axioms SphereCap0.sub_take1
#print axioms SphereCap0.take1
#print axioms SphereCap0.sphere_cap0
