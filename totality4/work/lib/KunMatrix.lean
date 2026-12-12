/-
  lib/KunMatrix.lean — T46 shared library: the Künneth matrix of cross products against EZ products of cycles
  (agent1 SC S4e/S4h). If ⟨φ_k, γ_i⟩ = δ_ki and ⟨ψ_l, γ'_j⟩ = δ_lj, then ⟨φ_k × ψ_l, γ_i ×_EZ γ'_j⟩ = δ_ki δ_lj;
  hence a linear relation Σ c_kl [φ_k × ψ_l] = 0 in cohomology (a coboundary δχ) forces every c_kl = 0 when the
  γ_i ×_EZ γ'_j are cycles.
    kun_matrix     the pairing matrix is the Kronecker product of the two duality matrices
    kd             Kronecker delta in R; ns finite sums; ev_congr pointwise congruence (no funext)
    cross_indep    Σ_(k,l) c_kl (φ_k × ψ_l) = δχ  ⇒  c_ij = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EZChainBd
import lib.KunRing

namespace LibKunMatrix
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibCrossProd LibNormCochain LibEZChain LibEZChainBd

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat) (p1 p2 : Nat → Nat)
  (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y)

/-- Kronecker delta. -/
def kd (i j : Nat) : R := cond (Nat.beq i j) K.one K.zero

include hp1 hp2 in
/-- **the Künneth matrix.** -/
theorem kun_matrix (P Q : Nat) (φ ψ : Nat → List Nat → R) (γ γ' : Nat → Chn R)
    (hφn : ∀ k, Normal K (φ k)) (hn : ∀ i, AllN P (γ i)) (hn' : ∀ j, AllN Q (γ' j))
    (hd : ∀ k i, ev K (φ k) (γ i) = kd K k i) (hd' : ∀ l j, ev K (ψ l) (γ' j) = kd K l j) (k l i j : Nat) :
    ev K (cross K p1 p2 P (φ k) (ψ l)) (ezc K pr P Q (γ i) (γ' j)) = K.mul (kd K k i) (kd K l j) := by
  rw [kun_pair K pr p1 p2 hp1 hp2 P Q (φ k) (ψ l) (hφn k) (γ' j) (hn' j) (γ i) (hn i), hd, hd']

theorem kd_self (i : Nat) : kd K i i = K.one := by
  show cond (Nat.beq i i) K.one K.zero = K.one
  rw [LibKunRing.beq_self]; rfl

theorem kd_ne (i j : Nat) (h : Nat.beq i j = false) : kd K i j = K.zero := by
  show cond (Nat.beq i j) K.one K.zero = K.zero
  rw [h]; rfl

/-- finite sum Σ_(k<m) f k. -/
def ns (f : Nat → R) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (ns f m) (f m)

theorem ns_ext (f g : Nat → R) (h : ∀ k, f k = g k) : ∀ m, ns K f m = ns K g m
  | 0 => rfl
  | m + 1 => by
    show K.add (ns K f m) (f m) = K.add (ns K g m) (g m)
    rw [ns_ext f g h m, h m]

theorem ev_congr (f g : List Nat → R) (h : ∀ σ, f σ = g σ) : ∀ γ : Chn R, ev K f γ = ev K g γ
  | [] => rfl
  | e :: γ => by
    show K.add (K.mul e.2 (f e.1)) (ev K f γ) = K.add (K.mul e.2 (g e.1)) (ev K g γ)
    rw [h e.1, ev_congr f g h γ]

theorem ev_sumN (γ : Chn R) (g : Nat → List Nat → R) : ∀ m : Nat,
    ev K (fun σ => ns K (fun k => g k σ) m) γ = ns K (fun k => ev K (g k) γ) m
  | 0 => by
    show ev K (fun _ => K.zero) γ = K.zero
    induction γ with
    | nil => rfl
    | cons e γ ih => show K.add (K.mul e.2 K.zero) (ev K (fun _ => K.zero) γ) = K.zero; rw [ih]; lib_ring
  | m + 1 => by
    show ev K (fun σ => K.add (ns K (fun k => g k σ) m) (g m σ)) γ
      = K.add (ns K (fun k => ev K (g k) γ) m) (ev K (g m) γ)
    rw [ev_add, ev_sumN γ g m]

theorem sumN_delta (f : Nat → R) (i : Nat) : ∀ m : Nat, i < m →
    ns K (fun k => K.mul (f k) (kd K k i)) m = f i
  | 0, h => absurd h (Nat.not_lt_zero i)
  | m + 1, h => by
    show K.add (ns K (fun k => K.mul (f k) (kd K k i)) m) (K.mul (f m) (kd K m i)) = f i
    cases hb : Nat.beq m i with
    | true =>
      have hmi : m = i := Nat.eq_of_beq_eq_true hb
      have z : ns K (fun k => K.mul (f k) (kd K k i)) m = K.zero := by
        have g : ∀ m', m' ≤ m → ns K (fun k => K.mul (f k) (kd K k i)) m' = K.zero := by
          intro m' hm'
          induction m' with
          | zero => rfl
          | succ m' ih =>
            show K.add (ns K (fun k => K.mul (f k) (kd K k i)) m') (K.mul (f m') (kd K m' i)) = K.zero
            have hne : Nat.beq m' i = false := by
              cases hq : Nat.beq m' i with
              | false => rfl
              | true =>
                have := Nat.eq_of_beq_eq_true hq
                rw [this, ← hmi] at hm'
                exact absurd hm' (Nat.not_succ_le_self m)
            rw [ih (Nat.le_of_succ_le hm'), kd_ne K m' i hne]; lib_ring
        exact g m (Nat.le_refl m)
      rw [z, hmi, kd_self]; lib_ring
    | false =>
      have hlt : i < m := by
        cases Nat.lt_or_ge i m with
        | inl h' => exact h'
        | inr h' =>
          have him : i = m := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
          rw [him, LibKunRing.beq_self] at hb; exact Bool.noConfusion hb
      rw [sumN_delta f i m hlt, kd_ne K m i hb]; lib_ring

include hp1 hp2 in
/-- **cross products of dual bases are independent in cohomology.** -/
theorem cross_indep (P Q : Nat) (hPQ : 1 ≤ P + Q) (φ ψ : Nat → List Nat → R) (γ γ' : Nat → Chn R)
    (hφn : ∀ k, Normal K (φ k)) (hn : ∀ i, AllN P (γ i)) (hn' : ∀ j, AllN Q (γ' j))
    (hc : ∀ i, ∀ f, ev K f (bdc K P (γ i)) = K.zero) (hc' : ∀ j, ∀ f, ev K f (bdc K Q (γ' j)) = K.zero)
    (hd : ∀ k i, ev K (φ k) (γ i) = kd K k i) (hd' : ∀ l j, ev K (ψ l) (γ' j) = kd K l j)
    (m n : Nat) (c : Nat → Nat → R) (χ : List Nat → R)
    (hrel : ∀ σ, ns K (fun k => ns K (fun l => K.mul (c k l) (cross K p1 p2 P (φ k) (ψ l) σ)) n) m
      = cob K (P + Q) χ σ)
    (i j : Nat) (hi : i < m) (hj : j < n) : c i j = K.zero := by
  have h0 := prod_cycle K pr P Q hPQ χ (γ i) (γ' j) (hn i) (hn' j) (hc i) (hc' j)
  have e : ev K (cob K (P + Q) χ) (ezc K pr P Q (γ i) (γ' j))
      = ev K (fun σ => ns K (fun k => ns K
          (fun l => K.mul (c k l) (cross K p1 p2 P (φ k) (ψ l) σ)) n) m) (ezc K pr P Q (γ i) (γ' j)) :=
    ev_congr K _ _ (fun σ => (hrel σ).symm) _
  rw [e, ev_sumN] at h0
  have e2 : ∀ k, ev K (fun σ => ns K (fun l => K.mul (c k l) (cross K p1 p2 P (φ k) (ψ l) σ)) n)
      (ezc K pr P Q (γ i) (γ' j)) = K.mul (kd K k i) (K.mul (c k j) K.one) := by
    intro k
    rw [ev_sumN]
    have e3 : ∀ l, ev K (fun σ => K.mul (c k l) (cross K p1 p2 P (φ k) (ψ l) σ)) (ezc K pr P Q (γ i) (γ' j))
        = K.mul (K.mul (c k l) (kd K k i)) (kd K l j) := by
      intro l
      rw [ev_mul, kun_matrix K pr p1 p2 hp1 hp2 P Q φ ψ γ γ' hφn hn hn' hd hd' k l i j]; lib_ring
    rw [ns_ext K _ _ (fun l => e3 l) n, sumN_delta K (fun l => K.mul (c k l) (kd K k i)) j n hj]
    lib_ring
  rw [ns_ext K _ _ (fun k => e2 k) m] at h0
  have e5 : ns K (fun k => K.mul (kd K k i) (K.mul (c k j) K.one)) m
      = ns K (fun k => K.mul (K.mul (c k j) K.one) (kd K k i)) m :=
    ns_ext K _ _ (fun k => by lib_ring) m
  rw [e5, sumN_delta K (fun k => K.mul (c k j) K.one) i m hi] at h0
  rw [← h0]; lib_ring

end LibKunMatrix

#print axioms LibKunMatrix.kun_matrix
#print axioms LibKunMatrix.kd_self
#print axioms LibKunMatrix.kd_ne
#print axioms LibKunMatrix.ns_ext
#print axioms LibKunMatrix.ev_congr
#print axioms LibKunMatrix.ev_sumN
#print axioms LibKunMatrix.sumN_delta
#print axioms LibKunMatrix.cross_indep
