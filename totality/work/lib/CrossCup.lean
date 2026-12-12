/-
  lib/CrossCup.lean — T46 shared library: the interchange law for cross products of cocycles (agent1 SC S4e,
  the ring structure of the Künneth isomorphism). For cocycles φ, ψ, φ', ψ' of degrees p, q, p', q' and q + p' = n + 1,
      (φ × ψ) ∪ (φ' × ψ') = (−1)^(q p') (φ ∪ φ') × (ψ ∪ ψ') + (−1)^(q+p'+1) (−1)^p δ(p1^*φ ∪ ((p2^*ψ ∪₁ p1^*φ') ∪ p2^*ψ')),
  so the two sides agree in cohomology. The middle swap p2^*ψ ∪ p1^*φ' is the graded commutativity of lang/SimpCup1G
  (cup-one product, agent1); the case q = p' = 0 needs no correction term (cross_cup0).
    take_len, drop_len     lengths of fronts and backs
    cup_ext                cup products of pointwise equal cochains
    mid_swap               b ∪ (c ∪ d) = (−1)^(q p') c ∪ (b ∪ d) + (−1)^(q+p'+1) (δe) ∪ d  on long enough τ
    cross_cup, cross_cup0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.SimpCup1G
import lib.CupCohom
import lib.PullCohom
import lib.CrossProd

namespace LibCrossCup
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCochainMap LibCrossProd LibCupCohom LibPullCohom SimpCup1 SimpCup1G

theorem take_len : ∀ (k : Nat) (l : List Nat), k ≤ l.length → (l.take k).length = k
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, _ :: l, h => congrArg Nat.succ (take_len k l (Nat.le_of_succ_le_succ h))

theorem drop_len : ∀ (p k : Nat) (l : List Nat), p + k ≤ l.length → k ≤ (l.drop p).length
  | 0, k, l, h => by rw [Nat.zero_add] at h; exact h
  | _ + 1, k, [], h => absurd (Nat.le_trans (Nat.le_add_right _ k) h) (Nat.not_succ_le_zero _)
  | p + 1, k, _ :: l, h => by
    have h' : p + k + 1 ≤ l.length + 1 := (succ_add' p k).symm ▸ h
    exact drop_len p k l (Nat.le_of_succ_le_succ h')

variable {R : Type} (K : CRing R)

theorem cup_ext (k : Nat) {f f' g g' : List Nat → R} (hf : ∀ ρ, f ρ = f' ρ) (hg : ∀ ρ, g ρ = g' ρ) (σ : List Nat) :
    cup K k f g σ = cup K k f' g' σ := by
  show K.mul (f (σ.take (k + 1))) (g (σ.drop k)) = K.mul (f' (σ.take (k + 1))) (g' (σ.drop k))
  rw [hf, hg]

/-- the middle swap. -/
theorem mid_swap (q p' : Nat) (b c d : List Nat → R)
    (hb : ∀ τ : List Nat, τ.length = q + 2 → cob K (q + 1) b τ = K.zero)
    (hc : ∀ τ : List Nat, τ.length = p' + 2 → cob K (p' + 1) c τ = K.zero)
    (τ : List Nat) (hτ : q + p' + 1 ≤ τ.length) :
    cup K q b (cup K p' c d) τ
      = K.add (K.mul (sg K (q * p')) (cup K p' c (cup K q b d) τ))
          (K.mul (sg K (q + p' + 1)) (cup K (q + p') (cob K (q + p') (cup1 K q p' b c)) d τ)) := by
  have e1 : cup K q b (cup K p' c d) τ = cup K (p' + q) (cup K q b c) d τ := (cup_assoc K q p' b c d τ).symm
  have hcomm : p' + q = q + p' := Nat.add_comm p' q
  rw [e1, hcomm]
  have hρ : (τ.take (q + p' + 1)).length = q + p' + 1 := take_len _ τ hτ
  have g := graded_comm K q p' b c hb hc (τ.take (q + p' + 1)) hρ
  have e2 : cup K p' c (cup K q b d) τ = cup K (q + p') (cup K p' c b) d τ := (cup_assoc K p' q c b d τ).symm
  rw [e2]
  show K.mul (cup K q b c (τ.take (q + p' + 1))) (d (τ.drop (q + p')))
    = K.add (K.mul (sg K (q * p')) (K.mul (cup K p' c b (τ.take (q + p' + 1))) (d (τ.drop (q + p')))))
        (K.mul (sg K (q + p' + 1)) (K.mul (cob K (q + p') (cup1 K q p' b c) (τ.take (q + p' + 1))) (d (τ.drop (q + p')))))
  rw [g]
  lib_ring

variable (p1 p2 : Nat → Nat)

/-- **interchange law** for cross products of cocycles (q + p' = n + 1). -/
theorem cross_cup (p q p' q' n : Nat) (hn : q + p' = n + 1) (φ ψ φ' ψ' : List Nat → R)
    (hφ : ∀ σ, cob K (p + 1) φ σ = K.zero) (hψ : ∀ σ, cob K (q + 1) ψ σ = K.zero)
    (hφ' : ∀ σ, cob K (p' + 1) φ' σ = K.zero) (hψ' : ∀ σ, cob K (q' + 1) ψ' σ = K.zero)
    (σ : List Nat) (hσ : p + (q + p' + 1) ≤ σ.length) :
    cup K (q + p) (cross K p1 p2 p φ ψ) (cross K p1 p2 p' φ' ψ') σ
      = K.add (K.mul (sg K (q * p')) (cross K p1 p2 (p' + p) (cup K p φ φ') (cup K q ψ ψ') σ))
          (K.mul (sg K (q + p' + 1)) (K.mul (sg K p) (cob K (p + 1 + (n + q'))
            (cup K p (pull p1 φ) (cup K n (cup1 K q p' (pull p2 ψ) (pull p1 φ')) (pull p2 ψ'))) σ))) := by
  -- names
  have hb : ∀ τ : List Nat, τ.length = q + 2 → cob K (q + 1) (pull p2 ψ) τ = K.zero :=
    fun τ _ => pull_cocycle K p2 (q + 1) ψ hψ τ
  have hc : ∀ τ : List Nat, τ.length = p' + 2 → cob K (p' + 1) (pull p1 φ') τ = K.zero :=
    fun τ _ => pull_cocycle K p1 (p' + 1) φ' hφ' τ
  have hd : ∀ τ, cob K (q' + 1) (pull p2 ψ') τ = K.zero := fun τ => pull_cocycle K p2 (q' + 1) ψ' hψ' τ
  have ha : ∀ τ, cob K (p + 1) (pull p1 φ) τ = K.zero := fun τ => pull_cocycle K p1 (p + 1) φ hφ τ
  -- associate
  have e1 : cup K (q + p) (cross K p1 p2 p φ ψ) (cross K p1 p2 p' φ' ψ') σ
      = cup K p (pull p1 φ) (cup K q (pull p2 ψ) (cup K p' (pull p1 φ') (pull p2 ψ'))) σ :=
    cup_assoc K p q (pull p1 φ) (pull p2 ψ) (cross K p1 p2 p' φ' ψ') σ
  -- swap in the middle, on σ.drop p
  have hτ : q + p' + 1 ≤ (σ.drop p).length := drop_len p _ σ hσ
  have e2 := mid_swap K q p' (pull p2 ψ) (pull p1 φ') (pull p2 ψ') hb hc (σ.drop p) hτ
  -- the main term
  have e3 : cup K p (pull p1 φ) (cup K p' (pull p1 φ') (cup K q (pull p2 ψ) (pull p2 ψ'))) σ
      = cross K p1 p2 (p' + p) (cup K p φ φ') (cup K q ψ ψ') σ := by
    rw [← cup_assoc K p p' (pull p1 φ) (pull p1 φ') (cup K q (pull p2 ψ) (pull p2 ψ')) σ]
    exact cup_ext K (p' + p) (fun ρ => (pull_cup K p1 p φ φ' ρ).symm) (fun ρ => (pull_cup K p2 q ψ ψ' ρ).symm) σ
  -- the correction term
  have e4 : cup K p (pull p1 φ) (cup K (q + p') (cob K (q + p') (cup1 K q p' (pull p2 ψ) (pull p1 φ'))) (pull p2 ψ')) σ
      = K.mul (sg K p) (cob K (p + 1 + (n + q'))
          (cup K p (pull p1 φ) (cup K n (cup1 K q p' (pull p2 ψ) (pull p1 φ')) (pull p2 ψ'))) σ) := by
    rw [hn]
    have e5 : ∀ ρ, cup K (n + 1) (cob K (n + 1) (cup1 K q p' (pull p2 ψ) (pull p1 φ'))) (pull p2 ψ') ρ
        = cob K (n + q' + 1) (cup K n (cup1 K q p' (pull p2 ψ) (pull p1 φ')) (pull p2 ψ')) ρ := fun ρ => by
      rw [cup_cobd_l K n q' _ _ hd ρ, succ_add' n q']
    rw [cup_ext K p (fun ρ => rfl) e5 σ]
    exact cup_cobd_r K p (n + q') (pull p1 φ) _ ha σ
  rw [e1]
  show K.mul (pull p1 φ (σ.take (p + 1))) (cup K q (pull p2 ψ) (cup K p' (pull p1 φ') (pull p2 ψ')) (σ.drop p)) = _
  rw [e2, ← e3, ← e4]
  show _ = K.add (K.mul (sg K (q * p')) (K.mul (pull p1 φ (σ.take (p + 1)))
      (cup K p' (pull p1 φ') (cup K q (pull p2 ψ) (pull p2 ψ')) (σ.drop p))))
    (K.mul (sg K (q + p' + 1)) (K.mul (pull p1 φ (σ.take (p + 1)))
      (cup K (q + p') (cob K (q + p') (cup1 K q p' (pull p2 ψ) (pull p1 φ'))) (pull p2 ψ') (σ.drop p))))
  lib_ring

/-- the interchange law when q = p' = 0: no correction term. -/
theorem cross_cup0 (p : Nat) (φ ψ φ' ψ' : List Nat → R) (σ : List Nat) :
    cup K (0 + p) (cross K p1 p2 p φ ψ) (cross K p1 p2 0 φ' ψ') σ
      = cross K p1 p2 (0 + p) (cup K p φ φ') (cup K 0 ψ ψ') σ := by
  have e1 : cup K (0 + p) (cross K p1 p2 p φ ψ) (cross K p1 p2 0 φ' ψ') σ
      = cup K p (pull p1 φ) (cup K 0 (pull p2 ψ) (cup K 0 (pull p1 φ') (pull p2 ψ'))) σ :=
    cup_assoc K p 0 (pull p1 φ) (pull p2 ψ) (cross K p1 p2 0 φ' ψ') σ
  have e2 : ∀ τ, cup K 0 (pull p2 ψ) (cup K 0 (pull p1 φ') (pull p2 ψ')) τ
      = cup K 0 (pull p1 φ') (cup K 0 (pull p2 ψ) (pull p2 ψ')) τ := fun τ => by
    show K.mul (pull p2 ψ (τ.take 1)) (K.mul (pull p1 φ' (τ.take 1)) (pull p2 ψ' τ))
      = K.mul (pull p1 φ' (τ.take 1)) (K.mul (pull p2 ψ (τ.take 1)) (pull p2 ψ' τ))
    lib_ring
  rw [e1, cup_ext K p (fun ρ => rfl) e2 σ, ← cup_assoc K p 0 (pull p1 φ) (pull p1 φ') _ σ]
  exact cup_ext K (0 + p) (fun ρ => (pull_cup K p1 p φ φ' ρ).symm) (fun ρ => (pull_cup K p2 0 ψ ψ' ρ).symm) σ

end LibCrossCup

#print axioms LibCrossCup.take_len
#print axioms LibCrossCup.drop_len
#print axioms LibCrossCup.cup_ext
#print axioms LibCrossCup.mid_swap
#print axioms LibCrossCup.cross_cup
#print axioms LibCrossCup.cross_cup0
