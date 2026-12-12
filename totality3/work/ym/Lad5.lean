/-
  ym/Lad5 — T45, cycle 84 (Lad5 step 3): the infinite-volume Cauchy estimate at strong coupling.

  Over a Haar structure and an ordered field. E_M(X) = Z_X(M)/Z_1(M).
    inv_mul', inv_inv'          inverse algebra
    vol_step      if ⟨w_y⟩_M ≥ m (κm = 1) and |⟨O w_y⟩_M − ⟨O⟩_M ⟨w_y⟩_M| ≤ c, then |⟨O⟩_{M∪{y}} − ⟨O⟩_M| ≤ c κ
    cauchy        for volumes M_0 ⊂ M_1 ⊂ ⋯ ⊂ M_n, each adding one plaquette y_k with the covariance of (O, w_{y_k}) in M_k
                  bounded by c:  |⟨O⟩_{M_n} − ⟨O⟩_{M_0}| ≤ n c κ
  With GapZd.gap_Zd, c = B/2 · u^R for plaquettes at distance > R + 1 from O; for boxes the number of added plaquettes
  grows polynomially while u^R decays exponentially, so ⟨O⟩_Λ is Cauchy as Λ ↑ Z^d — the infinite-volume limit
  exists in any complete ordered field (ℝ; completeness is the cited input), uniformly in the boundary condition.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Volume

namespace Lad5

open YMChain LinkIntegral Seeds PosRatio HaarStr DupAlgH OField Volume Signed

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OF K O)

theorem inv_unique' (a b : R) (ha : a ≠ K.zero) (h : K.mul a b = K.one) : F.inv a = b := by
  calc F.inv a = K.mul (F.inv a) K.one := (show K.mul (F.inv a) K.one = F.inv a by rw [K.mul_comm]; exact K.one_mul _).symm
    _ = K.mul (F.inv a) (K.mul a b) := by rw [h]
    _ = K.mul (K.mul a (F.inv a)) b := by rw [← K.mul_assoc, K.mul_comm (F.inv a) a]
    _ = b := by rw [F.mul_inv a ha, K.one_mul]

/-- `(a / b) / (c / b) = a / c`. -/
theorem div_div (a b c : R) (hb : b ≠ K.zero) (hc : c ≠ K.zero) :
    K.mul (K.mul a (F.inv b)) (F.inv (K.mul c (F.inv b))) = K.mul a (F.inv c) := by
  have e : F.inv (K.mul c (F.inv b)) = K.mul b (F.inv c) := inv_unique' K O F _ _ (fun h => by
      have this : K.mul (K.mul c (F.inv b)) b = K.mul K.zero b := congrArg (fun t => K.mul t b) h
      rw [K.mul_assoc, K.mul_comm (F.inv b) b, F.mul_inv b hb, K.mul_comm c K.one, K.one_mul, DetChain.zero_mul'] at this
      exact hc this)
    (by rw [K.mul_assoc, ← K.mul_assoc (F.inv b) b, K.mul_comm (F.inv b) b, F.mul_inv b hb, K.one_mul, F.mul_inv c hc])
  rw [e, K.mul_assoc, ← K.mul_assoc (F.inv b) b, K.mul_comm (F.inv b) b, F.mul_inv b hb, K.one_mul]

variable {G : Type} {L : Nat} (H : Haar K O G L)

/-- **One volume step.** -/
theorem vol_step (h10 : K.one ≠ K.zero) (w : Nat → List G → R) (M : List Bool) (y : Nat)
    (hy : y < M.length) (hMy : nthB M y = false) (Ob : List G → R)
    (m κ c : R) (hm : O.le K.zero m) (hmne : m ≠ K.zero) (hκm : K.mul κ m = K.one) (hκ : O.le K.zero κ)
    (hc0 : O.le K.zero c)
    (hZ0 : O.le K.zero (ZxH K O H w M (fun _ => K.one))) (hZ : ZxH K O H w M (fun _ => K.one) ≠ K.zero)
    (hEw : O.le m (E K O F (ZxH K O H w M (w y)) (ZxH K O H w M (fun _ => K.one))))
    (hcov : let Z := ZxH K O H w M (fun _ => K.one)
      O.le (K.neg c) (K.add (E K O F (ZxH K O H w M (fun x => K.mul (Ob x) (w y x))) Z)
        (K.neg (K.mul (E K O F (ZxH K O H w M Ob) Z) (E K O F (ZxH K O H w M (w y)) Z)))) ∧
      O.le (K.add (E K O F (ZxH K O H w M (fun x => K.mul (Ob x) (w y x))) Z)
        (K.neg (K.mul (E K O F (ZxH K O H w M Ob) Z) (E K O F (ZxH K O H w M (w y)) Z)))) c) :
    let Z := ZxH K O H w M (fun _ => K.one)
    let Z' := ZxH K O H w (upd M y true) (fun _ => K.one)
    O.le (K.neg (K.mul c κ)) (K.add (E K O F (ZxH K O H w (upd M y true) Ob) Z') (K.neg (E K O F (ZxH K O H w M Ob) Z))) ∧
      O.le (K.add (E K O F (ZxH K O H w (upd M y true) Ob) Z') (K.neg (E K O F (ZxH K O H w M Ob) Z))) (K.mul c κ) := by
  intro Z Z'
  have sb := step_bound K O F _ _ _ c m κ h10 hm hmne hκm hκ hEw hcov hc0
  -- rewrite the new-volume expectation
  have eO : ZxH K O H w (upd M y true) Ob = ZxH K O H w M (fun x => K.mul (Ob x) (w y x)) := vol_add K O H w M y hy hMy Ob
  have e1 : Z' = ZxH K O H w M (w y) := by
    show ZxH K O H w (upd M y true) (fun _ => K.one) = _
    rw [vol_add K O H w M y hy hMy]
    exact H.I_ext _ _ (fun x => by show K.mul (K.mul K.one (w y x)) _ = _; rw [K.one_mul])
  have hEw0 : O.le K.zero (E K O F (ZxH K O H w M (w y)) Z) := O.le_trans _ _ _ hm hEw
  have hZwne : ZxH K O H w M (w y) ≠ K.zero := fun h => by
    have : E K O F (ZxH K O H w M (w y)) Z = K.zero := by unfold E; rw [h, DetChain.zero_mul']
    rw [this] at hEw; exact hmne (O.le_antisymm _ _ hEw hm)
  show O.le _ (K.add (K.mul (ZxH K O H w (upd M y true) Ob) (F.inv Z')) _) ∧ O.le (K.add (K.mul (ZxH K O H w (upd M y true) Ob) (F.inv Z')) _) _
  rw [eO, e1, ← div_div K O F _ Z _ hZ hZwne]
  exact sb

/-- **Cauchy estimate along a growing sequence of volumes.** -/
theorem cauchy (a : Nat → R) (δ : R) (hδ : O.le K.zero δ) (n : Nat)
    (hstep : ∀ k, k < n → O.le (K.neg δ) (K.add (a (k + 1)) (K.neg (a k))) ∧ O.le (K.add (a (k + 1)) (K.neg (a k))) δ) :
    O.le (K.neg (K.mul (Indep.natR K n) δ)) (K.add (a n) (K.neg (a 0))) ∧
      O.le (K.add (a n) (K.neg (a 0))) (K.mul (Indep.natR K n) δ) :=
  tele K O a δ hδ n hstep

end Lad5

#print axioms Lad5.div_div
#print axioms Lad5.vol_step
#print axioms Lad5.cauchy
