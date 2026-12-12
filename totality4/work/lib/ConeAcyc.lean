/-
  lib/ConeAcyc.lean — T46 shared library: the full simplex is acyclic (agent1 SC S4d, base case of duality and of the
  acyclic-model arguments). Δ = v :: Δ'; faces are the sublists of Δ.
    simplex_acyc   a normalized i-cochain θ with δθ = 0 on the faces of Δ with i + 2 vertices is δ(θ_v) on every
                   i-face of Δ (all i ≥ 0)
    edge_const     a 0-cochain with δθ = 0 on the edge [x, y] has θ[x] = θ[y]
    simplex_h0     a 0-cocycle on the faces of Δ is constant on the vertices: θ[x] = θ[v] for every x in Δ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GridCarrier
import lib.NormCochain

namespace LibConeAcyc
open DetChain LibRing LibSum SimpCup SimpCob LibConeVertex LibNormCochain LibGridCarrier

variable {R : Type} (K : CRing R)

/-- **the simplex is acyclic.** -/
theorem simplex_acyc (v : Nat) (Δ' : List Nat) (i : Nat) (θ : List Nat → R) (hn : Normal K θ)
    (hθ : ∀ ρ, Sub ρ (v :: Δ') → ρ.length = i + 2 → cob K (i + 1) θ ρ = K.zero)
    (σ : List Nat) (hσ : Sub σ (v :: Δ')) (hl : σ.length = i + 1) :
    θ σ = cob K i (hc v θ) σ := by
  have e := cone_htpy K v i θ σ
  have z : cob K (i + 1) θ (v :: σ) = K.zero := by
    cases hσ with
    | nil => exact nomatch hl
    | cons _ h' =>
      rename_i σ''
      exact cob_deg K (i + 1) θ hn (Deg.here v σ'') (Nat.le_of_eq (congrArg Nat.succ hl))
    | skip _ h' => exact hθ (v :: σ) (Sub.cons v h') (congrArg Nat.succ hl)
  rw [z] at e
  rw [← e]; lib_ring

theorem edge_const (θ : List Nat → R) (x y : Nat) (h : cob K 1 θ [x, y] = K.zero) : θ [x] = θ [y] := by
  have e : cob K 1 θ [x, y] = K.add (θ [y]) (K.neg (θ [x])) := by
    show K.add (K.mul K.one (θ [y])) (K.add (K.mul (K.neg K.one) (θ [x])) K.zero) = _
    lib_ring
  rw [e] at h
  have : θ [y] = θ [x] := by
    have h2 : K.add (K.add (θ [y]) (K.neg (θ [x]))) (θ [x]) = θ [x] := by rw [h]; lib_ring
    rw [← h2]; lib_ring
  exact this.symm

theorem sub_pair : ∀ (v x : Nat) (Δ' : List Nat), List.Mem x Δ' → Sub [v, x] (v :: Δ')
  | v, x, _ :: Δ', List.Mem.head _ => Sub.cons v (Sub.cons x (Sub.nil Δ'))
  | v, x, y :: Δ', List.Mem.tail _ h => by
    have h' := sub_pair v x Δ' h
    cases h' with
    | cons _ h'' => exact Sub.cons v (Sub.skip y h'')
    | skip _ h'' => exact Sub.skip v (Sub.skip y h'')

/-- **H^0 of a simplex**: a 0-cocycle is constant on the vertices. -/
theorem simplex_h0 (v : Nat) (Δ' : List Nat) (θ : List Nat → R)
    (hθ : ∀ ρ, Sub ρ (v :: Δ') → ρ.length = 2 → cob K 1 θ ρ = K.zero) (x : Nat) (hx : List.Mem x (v :: Δ')) :
    θ [x] = θ [v] := by
  cases hx with
  | head => rfl
  | tail _ h => exact (edge_const K θ v x (hθ [v, x] (sub_pair v x Δ' h) rfl)).symm

end LibConeAcyc

#print axioms LibConeAcyc.simplex_acyc
#print axioms LibConeAcyc.edge_const
#print axioms LibConeAcyc.sub_pair
#print axioms LibConeAcyc.simplex_h0
