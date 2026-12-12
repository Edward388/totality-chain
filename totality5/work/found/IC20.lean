/-
  T153 ((infinity,1)-categories), part 20. found/IC20 — filling inner horns
  of a coslice X_p/, II (mirror of IC17/IC18 liftGen).  Over an
  (m'+1)-simplex τ of K with admissible values b_j under its faces, the
  front faces (the b_j) and back faces (from the horn H) form an inner horn
  of X (Lambda^(m'+1+1+n+2)_(k+m'+2)); its filler is an admissible value
  with the prescribed faces.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC19

namespace Found

namespace IC

open Simp

universe w

variable {K X : SSet.{w}} {p : PNat K X} {n k : Nat} {H : Horn (Coslice p) n k} {σ : (X.obj (n + 2 : Nat)).car}
  (hk0 : 0 < k) (hk : k < n + 2) (hQ : Quasi X)

def cvB (m' n : Nat) : DHom (m' + 1 + 1 + n + 1) (m' + 1 + (n + 2)) :=
  cv _ _ (congrArg Nat.succ (succ_add' (m' + 1) n))
def cvR (m' n : Nat) : DHom (m' + 1 + (n + 2)) (m' + 1 + 1 + n + 1) :=
  cv _ _ (congrArg Nat.succ (succ_add' (m' + 1) n)).symm

variable (H σ)

def hornC (m' : Nat) (τ : (K.obj (m' + 1 : Nat)).car) (b : Nat → EWc H σ m') :
    Nat → (X.obj (m' + 1 + 1 + n + 1 : Nat)).car :=
  pick (fun j => mp X (cvB m' n) (b j).w) (fun i => (H.x i).ψ (m' + 1) τ) (m' + 2)

variable {H σ}

def cvD (m' n : Nat) : DHom (m' + 1 + 1 + n) (m' + 1 + (n + 1)) := cv _ _ (succ_add' (m' + 1) n)

/-- the horn of X under τ -/
def hornCH (m' : Nat) (τ : (K.obj (m' + 1 : Nat)).car) (b : Nat → EWc H σ m')
    (hb : ∀ j, j ≤ m' + 1 → (K.obj (m' : Nat)).eqv (b j).τ (dd K j τ))
    (BB : ∀ q q'', q ≤ q'' → q'' ≤ m' →
      (X.obj (m' + 1 + 1 + n : Nat)).eqv (dd X q (mp X (cvB m' n) (b (q'' + 1)).w))
        (dd X q'' (mp X (cvB m' n) (b q).w))) : Horn X (m' + 1 + 1 + n) (k + (m' + 2)) where
  x := hornC H σ m' τ b
  compat i j hij hj hi hj1 :=
    match split_ic (m' + 2) (j + 1), split_ic (m' + 2) i with
    | .inl h, _ => by
      have hj' : j ≤ m' := Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h)
      show (X.obj _).eqv (dd X i (pick _ _ (m' + 2) (j + 1))) (dd X j (pick _ _ (m' + 2) i))
      rw [pick_front _ _ _ _ h, pick_front _ _ _ _ (Nat.lt_of_le_of_lt hij (Nat.lt_of_succ_lt h))]
      exact BB i j hij hj'
    | .inr ⟨i'', e⟩, .inl hi2 => by
      have ej : j = i'' + (m' + 1) := succ_cancel e
      have hq : i ≤ m' + 1 := Nat.le_of_lt_succ hi2
      have hi'' : i'' ≤ n + 2 := le_cancel_r (m' + 2) (Nat.le_trans (Nat.le_of_eq e.symm)
        (Nat.le_trans (Nat.succ_le_succ hj) (Nat.le_of_eq (Nat.add_comm (m' + 2) (n + 2)))))
      have hik : i'' ≠ k := fun h => hj1 (e.trans (congrArg (· + (m' + 2)) h))
      show (X.obj _).eqv (dd X i (pick _ _ (m' + 2) (j + 1))) (dd X j (pick _ _ (m' + 2) i))
      rw [e, pick_back _ _ _ i'', pick_front _ _ _ _ hi2]
      refine (X.obj _).trans (mp_resp X (g := dComp (cvD m' n) (J (face m' i) (dId (n + 1))))
          (fun r _ => (J_face_front (n + 1) hq r).symm) _)
        ((X.obj _).trans ((X.obj _).symm (mp_comp X _ _ _))
        ((X.obj _).trans (mp_eqv X _ ((X.obj _).symm ((H.x i'').ψ_nat (face m' i) τ)))
        ((X.obj _).trans (mp_eqv X _ ((H.x i'').ψ_eqv m' ((K.obj _).symm (hb i hq))))
        ((X.obj _).trans (mp_eqv X _ ((X.obj _).symm ((b i).front i'' hi'' hik)))
        ((X.obj _).trans (mp_comp X _ _ _) ?_)))))
      rw [ej]
      exact (X.obj _).trans (mp_resp X (g := dComp (face (m' + 1 + 1 + n) (i'' + (m' + 1))) (cvB m' n))
          (fun r _ => J_face_back m' r) _) ((X.obj _).symm (mp_comp X _ _ _))
    | .inr ⟨j0, e⟩, .inr ⟨i0, ei⟩ =>
      match j0, e with
      | 0, e => absurd (Nat.le_trans (Nat.le_of_eq ei.symm) hij)
          (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.le_of_eq e)) (Nat.add_le_add_right (Nat.zero_le i0) _)))
      | j0' + 1, e => by
        have ej : j = j0' + (m' + 2) := succ_cancel (e.trans (Nat.succ_add j0' (m' + 2)))
        have hq : i0 ≤ j0' := le_cancel_r (m' + 2) (Nat.le_trans (Nat.le_of_eq ei.symm) (Nat.le_trans hij (Nat.le_of_eq ej)))
        have hj0 : j0' ≤ n + 1 := le_cancel_r (m' + 2) (Nat.le_trans (Nat.le_of_eq ej.symm)
          (Nat.le_trans hj (Nat.le_of_eq (Nat.add_comm (m' + 2) (n + 1)))))
        have hi0 : i0 ≠ k := fun h => hi (ei.trans (congrArg (· + (m' + 2)) h))
        have hj0k : j0' + 1 ≠ k := fun h => hj1 (e.trans (congrArg (· + (m' + 2)) h))
        have hb2 : hornC H σ m' τ b (j0' + (m' + 2) + 1) = (H.x (j0' + 1)).ψ (m' + 1) τ :=
          (congrArg (hornC H σ m' τ b) (Nat.succ_add j0' (m' + 2)).symm).trans (pick_back _ _ _ (j0' + 1))
        have hb3 : hornC H σ m' τ b (i0 + (m' + 2)) = (H.x i0).ψ (m' + 1) τ := pick_back _ _ _ i0
        show (X.obj _).eqv (dd X i (hornC H σ m' τ b (j + 1))) (dd X j (hornC H σ m' τ b i))
        rw [ej, ei, hb2, hb3]
        exact (X.obj _).trans (mp_resp X (g := J (dId (m' + 1)) (face n i0)) (fun r _ => (J_face_back (m' + 1) r).symm) _)
          ((X.obj _).trans ((H.compat i0 j0' hq hj0 hi0 hj0k).2 (m' + 1) τ)
            (mp_resp X (fun r _ => J_face_back (m' + 1) r) _))

end IC

end Found

#print axioms Found.IC.hornCH
