/-
  lib/KunDim.lean — T46 shared library: independence of all cross classes of total degree N (agent1 SC S4e/S4h:
  ⊕_(P+Q=N) H^P(X) ⊗ H^Q(Y) → H^N(X × Y) is injective on dual bases). For each P ≤ N take dual bases
  ⟨φ_(P,k), γ_(P,i)⟩ = δ_ki, ⟨ψ_(P,l), γ'_(P,j)⟩ = δ_lj of normalized cochains and cycles in degrees P and q P = N − P.
    ns_ext_lt      finite sums agree when the terms agree below the bound
    pair_diag      the pairing of the whole relation with γ_(P,i) ×_EZ γ'_(P,j) picks out c_(P,i,j)
    kun_dim        Σ_(P ≤ N) Σ_(k,l) c_(P,k,l) φ_(P,k) × ψ_(P,l) = δχ  ⇒  every c_(P,i,j) = 0   (N ≥ 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KunDiag
import lib.KunMatrix

namespace LibKunDim
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibCrossProd LibNormCochain LibEZChain LibEZChainBd
  LibKunMatrix LibKunDiag

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat) (p1 p2 : Nat → Nat)
  (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y)

theorem ns_ext_lt (f g : Nat → R) : ∀ m, (∀ k, k < m → f k = g k) → ns K f m = ns K g m
  | 0, _ => rfl
  | m + 1, h => by
    show K.add (ns K f m) (f m) = K.add (ns K g m) (g m)
    rw [ns_ext_lt f g m (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem ns_zero : ∀ m, ns K (fun _ => K.zero) m = K.zero
  | 0 => rfl
  | m + 1 => by
    show K.add (ns K (fun _ => K.zero) m) K.zero = K.zero
    rw [ns_zero m]; lib_ring

theorem sum_delta_lt (f : Nat → R) (i : Nat) (m : Nat) (hi : i < m) (g : Nat → R) (hg : ∀ k, k < m → g k = K.mul (f k) (kd K k i)) :
    ns K g m = f i :=
  (ns_ext_lt K g _ m hg).trans (sumN_delta K f i m hi)

include hp1 hp2 in
/-- the pairing of the whole relation with one EZ product of dual cycles. -/
theorem pair_diag (N : Nat) (q : Nat → Nat) (hq : ∀ P, P ≤ N → P + q P = N)
    (m n : Nat → Nat) (φ ψ : Nat → Nat → List Nat → R) (γ γ' : Nat → Nat → Chn R)
    (hφn : ∀ P k, Normal K (φ P k)) (hψn : ∀ P l, Normal K (ψ P l))
    (hn : ∀ P i, AllN P (γ P i)) (hn' : ∀ P j, AllN (q P) (γ' P j))
    (hd : ∀ P k i, ev K (φ P k) (γ P i) = kd K k i) (hd' : ∀ P l j, ev K (ψ P l) (γ' P j) = kd K l j)
    (c : Nat → Nat → Nat → R) (P i j : Nat) (hP : P ≤ N) (hi : i < m P) (hj : j < n P) :
    ev K (fun σ => ns K (fun P' => ns K (fun k => ns K (fun l =>
        K.mul (c P' k l) (cross K p1 p2 P' (φ P' k) (ψ P' l) σ)) (n P')) (m P')) (N + 1))
      (ezc K pr P (q P) (γ P i) (γ' P j)) = c P i j := by
  rw [ev_sumN]
  refine sum_delta_lt K (fun P' => c P' i j) P (N + 1) (Nat.lt_succ_of_le hP) _ (fun P' hP' => ?_)
  rw [ev_sumN]
  cases hb : Nat.beq P' P with
  | false =>
    rw [kd_ne K P' P hb]
    have hne : P' ≠ P := fun h => by rw [h, LibKunRing.beq_self] at hb; exact Bool.noConfusion hb
    have hle : P' ≤ P + q P := by rw [hq P hP]; exact Nat.le_of_lt_succ hP'
    refine Eq.trans (ns_ext K _ (fun _ => K.zero) (fun k => ?_) (m P')) ?_
    · rw [ev_sumN]
      refine Eq.trans (ns_ext K _ (fun _ => K.zero) (fun l => ?_) (n P')) ?_
      · rw [ev_mul, kun_pair_off K pr p1 p2 hp1 hp2 P (q P) P' hne hle (φ P' k) (ψ P' l) (hφn P' k) (hψn P' l)
          (γ' P j) (hn' P j) (γ P i) (hn P i)]
        lib_ring
      · exact (ns_ext K _ _ (fun _ => rfl) (n P')).trans (ns_zero K (n P'))
    · refine (ns_zero K (m P')).trans ?_; lib_ring
  | true =>
    have he : P' = P := Nat.eq_of_beq_eq_true hb
    subst he
    rw [kd_self]
    have e2 : ∀ k, ev K (fun σ => ns K (fun l => K.mul (c P' k l) (cross K p1 p2 P' (φ P' k) (ψ P' l) σ)) (n P'))
        (ezc K pr P' (q P') (γ P' i) (γ' P' j)) = K.mul (K.mul (c P' k j) K.one) (kd K k i) := by
      intro k
      rw [ev_sumN]
      have e3 : ∀ l, ev K (fun σ => K.mul (c P' k l) (cross K p1 p2 P' (φ P' k) (ψ P' l) σ))
          (ezc K pr P' (q P') (γ P' i) (γ' P' j)) = K.mul (K.mul (c P' k l) (kd K k i)) (kd K l j) := by
        intro l
        rw [ev_mul, kun_matrix K pr p1 p2 hp1 hp2 P' (q P') (φ P') (ψ P') (γ P') (γ' P') (hφn P') (hn P') (hn' P')
          (hd P') (hd' P') k l i j]
        lib_ring
      rw [ns_ext K _ _ (fun l => e3 l) (n P'), sumN_delta K (fun l => K.mul (c P' k l) (kd K k i)) j (n P') hj]
      lib_ring
    rw [ns_ext K _ _ (fun k => e2 k) (m P'), sumN_delta K (fun k => K.mul (c P' k j) K.one) i (m P') hi]

include hp1 hp2 in
/-- **all cross classes of total degree N are independent.** -/
theorem kun_dim (N : Nat) (hN : 1 ≤ N) (q : Nat → Nat) (hq : ∀ P, P ≤ N → P + q P = N)
    (m n : Nat → Nat) (φ ψ : Nat → Nat → List Nat → R) (γ γ' : Nat → Nat → Chn R)
    (hφn : ∀ P k, Normal K (φ P k)) (hψn : ∀ P l, Normal K (ψ P l))
    (hn : ∀ P i, AllN P (γ P i)) (hn' : ∀ P j, AllN (q P) (γ' P j))
    (hc : ∀ P i f, ev K f (bdc K P (γ P i)) = K.zero) (hc' : ∀ P j f, ev K f (bdc K (q P) (γ' P j)) = K.zero)
    (hd : ∀ P k i, ev K (φ P k) (γ P i) = kd K k i) (hd' : ∀ P l j, ev K (ψ P l) (γ' P j) = kd K l j)
    (c : Nat → Nat → Nat → R) (χ : List Nat → R)
    (hrel : ∀ σ, ns K (fun P' => ns K (fun k => ns K (fun l =>
        K.mul (c P' k l) (cross K p1 p2 P' (φ P' k) (ψ P' l) σ)) (n P')) (m P')) (N + 1) = cob K N χ σ)
    (P i j : Nat) (hP : P ≤ N) (hi : i < m P) (hj : j < n P) : c P i j = K.zero := by
  have hPQ : 1 ≤ P + q P := by rw [hq P hP]; exact hN
  have h0 := prod_cycle K pr P (q P) hPQ χ (γ P i) (γ' P j) (hn P i) (hn' P j) (hc P i) (hc' P j)
  rw [hq P hP, ev_congr K _ _ (fun σ => (hrel σ).symm),
    pair_diag K pr p1 p2 hp1 hp2 N q hq m n φ ψ γ γ' hφn hψn hn hn' hd hd' c P i j hP hi hj] at h0
  exact h0

end LibKunDim

#print axioms LibKunDim.ns_ext_lt
#print axioms LibKunDim.ns_zero
#print axioms LibKunDim.sum_delta_lt
#print axioms LibKunDim.pair_diag
#print axioms LibKunDim.kun_dim
