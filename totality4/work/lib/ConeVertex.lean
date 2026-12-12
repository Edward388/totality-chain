/-
  lib/ConeVertex.lean — T46 shared library: the cone on a vertex v is a contracting homotopy for ordered simplicial
  cochains (agent1 SC S4: a simplex is acyclic; local acyclicity for Poincaré duality). (H_v φ)(σ) = φ(v :: σ).
    cone_htpy       δ_(n+1) φ (v :: σ) + δ_n (H_v φ) σ = φ σ          (H δ + δ H = id)
    cocycle_cobd    δ_(n+1) φ = 0 ⇒ φ = δ_n (H_v φ)                     (every cocycle is a coboundary)
    ev_cone         paired form: ⟨δφ, v ∗ γ⟩ + ⟨H_v φ, ∂γ⟩ = ⟨φ, γ⟩   (v ∗ γ = Σ c (v :: σ))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SimpCap

namespace LibConeVertex
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap

variable {R : Type} (K : CRing R)

def hc (v : Nat) (φ : List Nat → R) : List Nat → R := fun σ => φ (v :: σ)

def conec (v : Nat) (γ : Chn R) : Chn R := γ.map (fun e => (v :: e.1, e.2))

/-- **The cone homotopy.** -/
theorem cone_htpy (v n : Nat) (φ : List Nat → R) (σ : List Nat) :
    K.add (cob K (n + 1) φ (v :: σ)) (cob K n (hc v φ) σ) = φ σ := by
  have e : cob K (n + 1) φ (v :: σ)
      = K.add (K.mul (sg K 0) (φ σ)) (sum (toSemi K) (fun j => K.mul (sg K (j + 1)) (φ (v :: del σ j))) (rng (n + 1))) :=
    sum_shift K (fun i => K.mul (sg K i) (φ (del (v :: σ) i))) (n + 1)
  have e2 : sum (toSemi K) (fun j => K.mul (sg K (j + 1)) (φ (v :: del σ j))) (rng (n + 1))
      = K.neg (cob K n (hc v φ) σ) := by
    show _ = K.neg (sum (toSemi K) (fun j => K.mul (sg K j) (φ (v :: del σ j))) (rng (n + 1)))
    rw [← sum_neg]
    exact sum_ext (toSemi K) _ _ (fun j => by
      show K.mul (K.neg (sg K j)) (φ (v :: del σ j)) = K.neg (K.mul (sg K j) (φ (v :: del σ j))); lib_ring) _
  rw [e, e2]; show K.add (K.add (K.mul K.one (φ σ)) (K.neg (cob K n (hc v φ) σ))) (cob K n (hc v φ) σ) = φ σ
  lib_ring

/-- **Every cocycle is a coboundary** (on all ordered simplices, cone on v). -/
theorem cocycle_cobd (v n : Nat) (φ : List Nat → R) (hφ : ∀ σ, cob K (n + 1) φ σ = K.zero) (σ : List Nat) :
    φ σ = cob K n (hc v φ) σ := by
  rw [← cone_htpy K v n φ σ, hφ]; lib_ring

theorem ev_conec (v : Nat) (φ : List Nat → R) : ∀ γ : Chn R, ev K φ (conec v γ) = ev K (hc v φ) γ
  | [] => rfl
  | e :: γ => by
    show K.add (K.mul e.2 (φ (v :: e.1))) (ev K φ (conec v γ)) = K.add (K.mul e.2 (φ (v :: e.1))) (ev K (hc v φ) γ)
    rw [ev_conec v φ γ]

/-- **Paired form of the cone homotopy.** -/
theorem ev_cone (v n : Nat) (φ : List Nat → R) (γ : Chn R) :
    K.add (ev K (cob K (n + 1) φ) (conec v γ)) (ev K (hc v φ) (bdc K n γ)) = ev K φ γ := by
  rw [ev_conec, ev_bd, ← ev_add]
  exact ev_ext K (fun σ => cone_htpy K v n φ σ) γ

end LibConeVertex

#print axioms LibConeVertex.cone_htpy
#print axioms LibConeVertex.cocycle_cobd
#print axioms LibConeVertex.ev_conec
#print axioms LibConeVertex.ev_cone
