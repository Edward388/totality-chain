/-
  lib/SimpCap.lean — T46 shared library: the simplicial cap product and its boundary formula (agent1 SC S4d,
  Poincaré duality, built on agent1's lang/SimpCup (Alexander–Whitney cup) and lang/SimpCob (Leibniz rule)).
  A chain is a list of (ordered simplex, coefficient); ⟨φ, γ⟩ = Σ c φ(σ).
      ∂_n γ   = Σ (−1)^i c · (σ without vertex i)        (i < n + 1)
      γ ∩_p φ = Σ c φ(front p-face of σ) · (back face of σ from vertex p)
    ev_app, ev_bd        ⟨φ, γ ++ γ'⟩ = ⟨φ, γ⟩ + ⟨φ, γ'⟩;  ⟨φ, ∂_n γ⟩ = ⟨δ_n φ, γ⟩
    ev_cap               ⟨ψ, γ ∩_p φ⟩ = ⟨φ ∪_p ψ, γ⟩            (cap–cup adjunction)
    ev_add, ev_mul       linearity in the cochain
    cap_bd               (−1)^p ⟨ψ, ∂(γ ∩_p φ)⟩ = ⟨ψ, (∂γ) ∩_p φ⟩ − ⟨ψ, γ ∩_(p+1) δφ⟩   (boundary formula, paired with
                         every cochain ψ, which determines the chain)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.SimpCob

namespace LibSimpCap
open DetChain LibRing LibSum SimpCup SimpCob

variable {R : Type} (K : CRing R)

/-- Chains: lists of (simplex, coefficient). -/
abbrev Chn (R : Type) := List (List Nat × R)

/-- The pairing ⟨φ, γ⟩. -/
def ev (φ : List Nat → R) (γ : Chn R) : R := sum (toSemi K) (fun e => K.mul e.2 (φ e.1)) γ

/-- The faces of one simplex with signs. -/
def faces (n : Nat) (s : List Nat) (c : R) : Chn R := (rng (n + 1)).map (fun i => (del s i, K.mul (sg K i) c))

/-- Boundary of a chain of (n + 1)-vertex simplices. -/
def bdc (n : Nat) : Chn R → Chn R
  | [] => []
  | e :: γ => faces K n e.1 e.2 ++ bdc n γ

/-- Cap product with a p-cochain. -/
def capc (p : Nat) (φ : List Nat → R) (γ : Chn R) : Chn R :=
  γ.map (fun e => (e.1.drop p, K.mul e.2 (φ (e.1.take (p + 1)))))

theorem ev_nil (φ : List Nat → R) : ev K φ [] = K.zero := rfl

theorem ev_cons (φ : List Nat → R) (e : List Nat × R) (γ : Chn R) :
    ev K φ (e :: γ) = K.add (K.mul e.2 (φ e.1)) (ev K φ γ) := rfl

theorem ev_app (φ : List Nat → R) (γ γ' : Chn R) : ev K φ (γ ++ γ') = K.add (ev K φ γ) (ev K φ γ') :=
  sum_append (toSemi K) _ γ γ'

theorem ev_faces (φ : List Nat → R) (n : Nat) (s : List Nat) (c : R) :
    ev K φ (faces K n s c) = K.mul c (cob K n φ s) := by
  show sum (toSemi K) (fun e => K.mul e.2 (φ e.1)) ((rng (n + 1)).map (fun i => (del s i, K.mul (sg K i) c)))
    = K.mul c (sum (toSemi K) (fun i => K.mul (sg K i) (φ (del s i))) (rng (n + 1)))
  rw [sum_map]
  refine Eq.trans ?_ (mul_sum (toSemi K) c (fun i => K.mul (sg K i) (φ (del s i))) (rng (n + 1))).symm
  exact sum_ext_lt K _ _ (n + 1) (fun i _ => by
    show K.mul (K.mul (sg K i) c) (φ (del s i)) = K.mul c (K.mul (sg K i) (φ (del s i))); lib_ring)

theorem ev_bd (φ : List Nat → R) (n : Nat) : ∀ γ : Chn R, ev K φ (bdc K n γ) = ev K (cob K n φ) γ
  | [] => rfl
  | e :: γ => by
    show ev K φ (faces K n e.1 e.2 ++ bdc K n γ) = K.add (K.mul e.2 (cob K n φ e.1)) (ev K (cob K n φ) γ)
    rw [ev_app, ev_faces, ev_bd φ n γ]

theorem ev_cap (p : Nat) (φ ψ : List Nat → R) : ∀ γ : Chn R, ev K ψ (capc K p φ γ) = ev K (cup K p φ ψ) γ
  | [] => rfl
  | e :: γ => by
    show K.add (K.mul (K.mul e.2 (φ (e.1.take (p + 1)))) (ψ (e.1.drop p))) (ev K ψ (capc K p φ γ))
      = K.add (K.mul e.2 (K.mul (φ (e.1.take (p + 1))) (ψ (e.1.drop p)))) (ev K (cup K p φ ψ) γ)
    rw [ev_cap p φ ψ γ]; lib_ring

theorem ev_ext {φ ψ : List Nat → R} (h : ∀ σ, φ σ = ψ σ) : ∀ γ : Chn R, ev K φ γ = ev K ψ γ
  | [] => rfl
  | e :: γ => by rw [ev_cons, ev_cons, h e.1, ev_ext h γ]

theorem ev_add (φ ψ : List Nat → R) : ∀ γ : Chn R, ev K (fun σ => K.add (φ σ) (ψ σ)) γ = K.add (ev K φ γ) (ev K ψ γ)
  | [] => by show K.zero = K.add K.zero K.zero; lib_ring
  | e :: γ => by
    rw [ev_cons, ev_cons, ev_cons, ev_add φ ψ γ]
    show K.add (K.mul e.2 (K.add (φ e.1) (ψ e.1))) (K.add (ev K φ γ) (ev K ψ γ))
      = K.add (K.add (K.mul e.2 (φ e.1)) (ev K φ γ)) (K.add (K.mul e.2 (ψ e.1)) (ev K ψ γ))
    lib_ring

theorem ev_mul (a : R) (φ : List Nat → R) : ∀ γ : Chn R, ev K (fun σ => K.mul a (φ σ)) γ = K.mul a (ev K φ γ)
  | [] => by show K.zero = K.mul a K.zero; lib_ring
  | e :: γ => by
    rw [ev_cons, ev_cons, ev_mul a φ γ]
    show K.add (K.mul e.2 (K.mul a (φ e.1))) (K.mul a (ev K φ γ)) = K.mul a (K.add (K.mul e.2 (φ e.1)) (ev K φ γ))
    lib_ring

/-- **Boundary formula for the cap product** (paired with an arbitrary q-cochain ψ). -/
theorem cap_bd (p q : Nat) (φ ψ : List Nat → R) (γ : Chn R) :
    K.mul (sg K p) (ev K ψ (bdc K (q + 1) (capc K p φ γ)))
      = sub K (ev K ψ (capc K p φ (bdc K (p + 1 + q) γ))) (ev K ψ (capc K (p + 1) (cob K (p + 1) φ) γ)) := by
  rw [ev_bd, ev_cap, ev_cap, ev_bd, ev_cap, ← ev_mul]
  have e1 : ∀ σ, K.mul (sg K p) (cup K p φ (cob K (q + 1) ψ) σ)
      = K.add (cob K (p + 1 + q) (cup K p φ ψ) σ) (K.mul (K.neg K.one) (cup K (p + 1) (cob K (p + 1) φ) ψ σ)) := by
    intro σ
    rw [leibniz K p q φ ψ σ]; lib_ring
  rw [ev_ext K e1, ev_add, ev_mul]; unfold sub; lib_ring

end LibSimpCap

#print axioms LibSimpCap.ev_app
#print axioms LibSimpCap.ev_bd
#print axioms LibSimpCap.ev_cap
#print axioms LibSimpCap.ev_add
#print axioms LibSimpCap.ev_mul
#print axioms LibSimpCap.cap_bd
