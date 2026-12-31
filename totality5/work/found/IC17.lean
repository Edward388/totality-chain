/-
  T153 ((infinity,1)-categories), part 17. found/IC17 — filling inner horns
  of a slice X_/p, II: the boundary lifts of EW -> K.  Over an
  (m'+1)-simplex τ of K with admissible values b_j over its faces, the
  front faces (from the horn H) and the back faces (the b_j) form an inner
  horn Lambda^(n+3+m')_k of X (the join Lambda^(n+2)_k * Delta^(m'+1) union
  Delta^(n+2) * ∂Delta^(m'+1)); its filler is an admissible value over τ
  with the given faces.  Index bookkeeping by identity maps castD.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC16

namespace Found

namespace IC

open Simp

universe w

variable {K X : SSet.{w}} {p : PNat K X} {n k : Nat} {H : Horn (Slice p) n k} {σ : (X.obj (n + 2 : Nat)).car}
  (hσ : ∀ i, i ≤ n + 2 → i ≠ k → (X.obj (n + 1 : Nat)).eqv (dd X i σ) ((H.x i).σ))
  (hk0 : 0 < k) (hk : k < n + 2) (hQ : Quasi X)

theorem succ_add' (a b : Nat) : a + 1 + b = a + b + 1 := Nat.succ_add a b

/-- X_(n+2+m'+1) -> X_(n+2+1+m') and back, and X_(n+2+1+(m'+1)) <- X_(n+2+m'+2) -/
def castB (n m' : Nat) : DHom (n + 2 + m' + 1) (n + 2 + 1 + m') :=
  castD _ _ (Nat.le_of_eq (succ_add' (n + 2) m').symm)
def castR (n m' : Nat) : DHom (n + 2 + 1 + m') (n + 2 + m' + 1) :=
  castD _ _ (Nat.le_of_eq (succ_add' (n + 2) m'))
def castT (n m' : Nat) : DHom (n + 2 + 1 + (m' + 1)) (n + 2 + m' + 2) :=
  castD _ _ (Nat.le_of_eq (congrArg Nat.succ (succ_add' (n + 2) m')))

variable (H σ)

/-- the horn over an (m'+1)-simplex with given back faces -/
def hornB (m' : Nat) (τ : (K.obj (m' + 1 : Nat)).car) (b : Nat → EW H σ m') :
    Nat → (X.obj (n + 2 + m' + 1 : Nat)).car :=
  pick (fun i => (H.x i).ψ (m' + 1) τ) (fun j => mp X (castB n m') (b j).w) (n + 3)

variable {H σ}

theorem front_eq (m' : Nat) (τ : (K.obj (m' + 1 : Nat)).car) (b : Nat → EW H σ m') {i : Nat} (hi : i < n + 3) :
    hornB H σ m' τ b i = (H.x i).ψ (m' + 1) τ := pick_front _ _ _ _ hi

theorem back_eq (m' : Nat) (τ : (K.obj (m' + 1 : Nat)).car) (b : Nat → EW H σ m') (q : Nat) :
    hornB H σ m' τ b (q + (n + 3)) = mp X (castB n m') (b q).w := pick_back _ _ _ _

theorem succ_cancel {a b : Nat} (h : a + 1 = b + 1) : a = b := Nat.noConfusion h id

def castX (n m' : Nat) : DHom (n + 2 + m') (n + 1 + (m' + 1)) :=
  castD _ _ (Nat.le_of_eq (succ_add' (n + 1) m'))

theorem idx_b {n m' j : Nat} (hj : j ≤ n + 2 + m' + 1) : j + 1 ≤ (m' + 1) + (n + 3) :=
  Nat.le_trans (Nat.succ_le_succ hj) (Nat.le_of_eq
    ((congrArg Nat.succ (succ_add' (n + 2) m')).symm.trans (Nat.add_comm (n + 3) (m' + 1))))

theorem idx_c {n m' j : Nat} (hj : j ≤ n + 2 + m' + 1) : j ≤ m' + (n + 3) :=
  Nat.le_trans hj (Nat.le_of_eq ((succ_add' (n + 2) m').symm.trans (Nat.add_comm (n + 3) m')))

/-- the horn of X over τ -/
def hornBH (m' : Nat) (τ : (K.obj (m' + 1 : Nat)).car) (b : Nat → EW H σ m')
    (hb : ∀ j, j ≤ m' + 1 → (K.obj (m' : Nat)).eqv (b j).τ (dd K j τ))
    (BB : ∀ q q'', q ≤ q'' → q'' ≤ m' →
      (X.obj (n + 2 + m' : Nat)).eqv (dd X (q + (n + 3)) (mp X (castB n m') (b (q'' + 1)).w))
        (dd X (q'' + (n + 3)) (mp X (castB n m') (b q).w))) : Horn X (n + 2 + m') k where
  x := hornB H σ m' τ b
  compat i j hij hj hi hj1 :=
    match split_ic (n + 3) (j + 1), split_ic (n + 3) i with
    | .inl h, _ => by
      have hj' : j ≤ n + 1 := Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h)
      rw [front_eq m' τ b h, front_eq m' τ b (Nat.lt_of_le_of_lt hij (Nat.lt_of_succ_lt h))]
      exact (X.obj _).trans
        ((X.obj _).trans (mp_resp X (g := dComp (castX n m') (J (face n i) (dId (m' + 1))))
          (fun r _ => (J_face_front (m' + 1) (Nat.le_trans hij hj') r).symm) _) ((X.obj _).symm (mp_comp X _ _ _)))
        ((X.obj _).trans (mp_eqv X (castX n m') ((H.compat i j hij hj' hi hj1).2 (m' + 1) τ))
          ((X.obj _).trans (mp_comp X _ _ _)
            (mp_resp X (g := face (n + 2 + m') j) (fun r _ => J_face_front (m' + 1) hj' r) _)))
    | .inr ⟨q, e⟩, .inl hi3 => by
      have ej : j = q + (n + 2) := succ_cancel e
      have hq : q ≤ m' + 1 := le_cancel_r (n + 3) (Nat.le_trans (Nat.le_of_eq e.symm) (idx_b (n := n) (m' := m') hj))
      rw [e, back_eq m' τ b q, front_eq m' τ b hi3]
      have hi2 : i ≤ n + 2 := Nat.le_of_lt_succ hi3
      refine (X.obj _).trans (mp_comp X _ _ _) ((X.obj _).trans
        (mp_resp X (g := J (face (n + 1) i) (dId m')) (fun r _ => (J_face_front m' hi2 r).symm) _)
        ((X.obj _).trans ((b q).front i hi2 hi) ((X.obj _).trans ((H.x i).ψ_eqv m' (hb q hq))
          ((X.obj _).trans ((H.x i).ψ_nat (face m' q) τ) ?_))))
      rw [ej]
      exact mp_resp X (fun r _ => J_face_back (n + 1) r) _
    | .inr ⟨q', e⟩, .inr ⟨q, ei⟩ =>
      match q', e with
      | 0, e => absurd (Nat.le_trans (Nat.le_of_eq ei.symm) hij)
          (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.le_of_eq e)) (Nat.add_le_add_right (Nat.zero_le q) _)))
      | q'' + 1, e => by
        have ej : j = q'' + (n + 3) := succ_cancel (e.trans (Nat.succ_add q'' (n + 3)))
        have hq : q ≤ q'' := le_cancel_r (n + 3) (Nat.le_trans (Nat.le_of_eq ei.symm) (Nat.le_trans hij (Nat.le_of_eq ej)))
        have hq'' : q'' ≤ m' := le_cancel_r (n + 3) (Nat.le_trans (Nat.le_of_eq ej.symm) (idx_c (n := n) (m' := m') hj))
        have hb2 : hornB H σ m' τ b (q'' + (n + 3) + 1) = mp X (castB n m') (b (q'' + 1)).w :=
          (congrArg (hornB H σ m' τ b) (Nat.succ_add q'' (n + 3)).symm).trans (back_eq m' τ b (q'' + 1))
        rw [ej, ei, hb2, back_eq m' τ b]
        exact BB q q'' hq hq''

end IC

end Found

#print axioms Found.IC.hornBH
#print axioms Found.IC.succ_add'
#print axioms Found.IC.front_eq
#print axioms Found.IC.back_eq
#print axioms Found.IC.succ_cancel
#print axioms Found.IC.idx_b
#print axioms Found.IC.idx_c
