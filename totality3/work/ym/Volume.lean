/-
  ym/Volume — T45, cycle 83 (Lad5 step 2): adding plaquettes to the volume.

    upd_upd         (M[y := true])[y := false] = M  when y ∉ M
    vol_add         Z_X(M ∪ {y}) = Z_{X·w_y}(M)                         (Haar structure, masks)
    tele            |a_{k+1} − a_k| ≤ δ for all k < n  ⇒  |a_n − a_0| ≤ n δ
  With OField.step_bound and the clustering bound (GapZd.gap_Zd) for O and w_y: as the volume grows by plaquettes at
  distance > R + 1 from O, every expectation ⟨O⟩ moves by at most (number of added plaquettes) · κ · B/2 · u^R —
  the uniform Cauchy estimate behind the infinite-volume limit.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.OField

namespace Volume

open YMChain LinkIntegral Seeds PosRatio HaarStr DupAlgH Vanish Signed

variable {R : Type} (K : DetChain.CRing R)

theorem upd_upd : ∀ (M : List Bool) (y : Nat), nthB M y = false → upd (upd M y true) y false = M
  | [], _, _ => rfl
  | false :: _, 0, _ => rfl
  | true :: _, 0, h => absurd h Bool.noConfusion
  | b :: M, y + 1, h => by show b :: upd (upd M y true) y false = b :: M; rw [upd_upd M y h]

theorem nth_upd_self : ∀ (M : List Bool) (y : Nat) (b : Bool), y < M.length → nthB (upd M y b) y = b
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: M, y + 1, b, h => nth_upd_self M y b (Nat.lt_of_succ_lt_succ h)

/-- **Adding a plaquette multiplies the integrand by its weight.** -/
theorem vol_add {G : Type} (O : ORing K) {L : Nat} (H : Haar K O G L) (w : Nat → List G → R) (M : List Bool) (y : Nat)
    (hy : y < M.length) (hMy : nthB M y = false) (X : List G → R) :
    ZxH K O H w (upd M y true) X = ZxH K O H w M (fun x => K.mul (X x) (w y x)) := by
  unfold ZxH
  refine H.I_ext _ _ (fun x => ?_)
  rw [prodW_pick K w x 0 (upd M y true) y (by rw [len_upd]; exact hy) (nth_upd_self M y true hy), Nat.zero_add,
    upd_upd M y hMy, K.mul_assoc]

variable (O : ORing K)

/-- **Telescoping.** -/
theorem tele (a : Nat → R) (δ : R) (hδ : O.le K.zero δ) :
    ∀ n, (∀ k, k < n → O.le (K.neg δ) (K.add (a (k + 1)) (K.neg (a k))) ∧ O.le (K.add (a (k + 1)) (K.neg (a k))) δ) →
      O.le (K.neg (K.mul (Indep.natR K n) δ)) (K.add (a n) (K.neg (a 0))) ∧
        O.le (K.add (a n) (K.neg (a 0))) (K.mul (Indep.natR K n) δ)
  | 0, _ => by
    show O.le (K.neg (K.mul K.zero δ)) (K.add (a 0) (K.neg (a 0))) ∧ O.le (K.add (a 0) (K.neg (a 0))) (K.mul K.zero δ)
    rw [DetChain.zero_mul', K.add_neg]
    have e : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
    rw [e]; exact ⟨O.le_refl _, O.le_refl _⟩
  | n + 1, h => by
    have ih := tele a δ hδ n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have st := h n (Nat.lt_succ_self n)
    -- a(n+1) − a 0 = (a(n+1) − a n) + (a n − a 0)
    have e : K.add (a (n + 1)) (K.neg (a 0)) = K.add (K.add (a (n + 1)) (K.neg (a n))) (K.add (a n) (K.neg (a 0))) := by
      rw [K.add_assoc, ← K.add_assoc (K.neg (a n)), K.add_comm (K.neg (a n)) (a n), K.add_neg, K.zero_add]
    have eN : K.mul (Indep.natR K (n + 1)) δ = K.add δ (K.mul (Indep.natR K n) δ) := by
      show K.mul (K.add (Indep.natR K n) K.one) δ = _
      rw [DetChain.right_distrib, K.one_mul, K.add_comm]
    rw [e, eN]
    have b := GapG.bnd_add K O _ _ _ _ st ih
    exact b

end Volume

#print axioms Volume.vol_add
#print axioms Volume.tele
