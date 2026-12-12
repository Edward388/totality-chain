/-
  ym/Lad5E — T45C-g2 step 1: the volume step of ym/Lad5 over a code-indexed certified Haar structure (ym/HaarE),
  so that the infinite-volume Cauchy estimate applies to every gauge group G with a Haar integral (T45C).
  Z_X(M) = H.I(X · Π_{i ∈ M} w_i) (ym/DupAlgHE.ZxE), E(z, z₁) = z / z₁ (ym/OField.E).
    vol_addE      Z_X(M ∪ {y}) = Z_{X·w_y}(M)                                  (y ∉ M)
    one_wE        Z_{1·w_y}(M) = Z_{w_y}(M)
    vol_stepE     if ⟨w_y⟩_M ≥ m (κ m = 1) and |⟨O w_y⟩_M − ⟨O⟩_M ⟨w_y⟩_M| ≤ c, then |⟨O⟩_{M ∪ {y}} − ⟨O⟩_M| ≤ c κ
  The telescoping estimate ym/Lad5.cauchy is stated for an arbitrary sequence and applies unchanged.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Lad5
import ym.DupAlgHE

namespace Lad5E

open YMChain HaarE OField

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OF K O) {G : Type} {L : Nat} (H : HaarE K O G L)

/-- **Adding a plaquette multiplies the integrand code by its weight.** -/
theorem vol_addE (w : Nat → H.A) (M : List Bool) (y : Nat) (hy : y < M.length) (hMy : Seeds.nthB M y = false)
    (X : H.A) :
    DupAlgHE.ZxE K O H w (Seeds.upd M y true) X = DupAlgHE.ZxE K O H w M (H.mul X (w y)) := by
  unfold DupAlgHE.ZxE
  refine H.I_ext _ _ (fun c => ?_)
  rw [H.ev_mul, H.ev_mul, H.ev_mul, HaarPolyE.ev_prodC K O H w 0 (Seeds.upd M y true) c,
    HaarPolyE.ev_prodC K O H w 0 M c]
  have p := Vanish.prodW_pick K (fun i => H.ev (w i)) c 0 (Seeds.upd M y true) y
    (by rw [Seeds.len_upd]; exact hy) (Volume.nth_upd_self M y true hy)
  rw [Volume.upd_upd M y hMy, Nat.zero_add] at p
  rw [p, K.mul_assoc]

theorem one_wE (w : Nat → H.A) (M : List Bool) (y : Nat) :
    DupAlgHE.ZxE K O H w M (H.mul (H.const K.one) (w y)) = DupAlgHE.ZxE K O H w M (w y) := by
  unfold DupAlgHE.ZxE
  refine H.I_ext _ _ (fun c => ?_)
  rw [H.ev_mul, H.ev_mul, H.ev_mul, H.ev_const, K.one_mul]

/-- **One volume step over a code-indexed Haar structure.** -/
theorem vol_stepE (h10 : K.one ≠ K.zero) (w : Nat → H.A) (M : List Bool) (y : Nat)
    (hy : y < M.length) (hMy : Seeds.nthB M y = false) (Ob : H.A)
    (m κ c : R) (hm : O.le K.zero m) (hmne : m ≠ K.zero) (hκm : K.mul κ m = K.one) (hκ : O.le K.zero κ)
    (hc0 : O.le K.zero c)
    (hZ : DupAlgHE.ZxE K O H w M (H.const K.one) ≠ K.zero)
    (hEw : O.le m (E K O F (DupAlgHE.ZxE K O H w M (w y)) (DupAlgHE.ZxE K O H w M (H.const K.one))))
    (hcov : let Z := DupAlgHE.ZxE K O H w M (H.const K.one)
      O.le (K.neg c) (K.add (E K O F (DupAlgHE.ZxE K O H w M (H.mul Ob (w y))) Z)
        (K.neg (K.mul (E K O F (DupAlgHE.ZxE K O H w M Ob) Z) (E K O F (DupAlgHE.ZxE K O H w M (w y)) Z)))) ∧
      O.le (K.add (E K O F (DupAlgHE.ZxE K O H w M (H.mul Ob (w y))) Z)
        (K.neg (K.mul (E K O F (DupAlgHE.ZxE K O H w M Ob) Z) (E K O F (DupAlgHE.ZxE K O H w M (w y)) Z)))) c) :
    let Z := DupAlgHE.ZxE K O H w M (H.const K.one)
    let Z' := DupAlgHE.ZxE K O H w (Seeds.upd M y true) (H.const K.one)
    O.le (K.neg (K.mul c κ))
        (K.add (E K O F (DupAlgHE.ZxE K O H w (Seeds.upd M y true) Ob) Z') (K.neg (E K O F (DupAlgHE.ZxE K O H w M Ob) Z))) ∧
      O.le (K.add (E K O F (DupAlgHE.ZxE K O H w (Seeds.upd M y true) Ob) Z') (K.neg (E K O F (DupAlgHE.ZxE K O H w M Ob) Z)))
        (K.mul c κ) := by
  intro Z Z'
  have sb := step_bound K O F _ _ _ c m κ h10 hm hmne hκm hκ hEw hcov hc0
  have eO := vol_addE K O H w M y hy hMy Ob
  have e1 : Z' = DupAlgHE.ZxE K O H w M (w y) := by
    show DupAlgHE.ZxE K O H w (Seeds.upd M y true) (H.const K.one) = _
    rw [vol_addE K O H w M y hy hMy, one_wE K O H w M y]
  have hZwne : DupAlgHE.ZxE K O H w M (w y) ≠ K.zero := fun h => by
    have this : E K O F (DupAlgHE.ZxE K O H w M (w y)) Z = K.zero := by unfold E; rw [h, DetChain.zero_mul']
    rw [this] at hEw; exact hmne (O.le_antisymm _ _ hEw hm)
  show O.le _ (K.add (K.mul (DupAlgHE.ZxE K O H w (Seeds.upd M y true) Ob) (F.inv Z')) _) ∧
    O.le (K.add (K.mul (DupAlgHE.ZxE K O H w (Seeds.upd M y true) Ob) (F.inv Z')) _) _
  rw [eO, e1, ← Lad5.div_div K O F _ Z _ hZ hZwne]
  exact sb

end Lad5E

#print axioms Lad5E.vol_addE
#print axioms Lad5E.one_wE
#print axioms Lad5E.vol_stepE
