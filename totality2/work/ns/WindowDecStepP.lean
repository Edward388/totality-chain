/-
  ns/WindowDecStepP.lean — T37 (goal G859c2-s5z): the step condition of WindowDecSuffP for the Galerkin scheme.
  EnstStep.enst_step (νZ' + hν²A' ≤ νZ + hΣ|N|²) is, for Q = νZ + hν²A of EnstGlobal,
    step_Q            Q(t + 1) + hν²A(t) ≤ Q(t) + hΣ_r|N_t,r|²,
  so with d_t = hν²A(t) (dissipation) and g_t = hΣ|N_t|² (nonlinear forcing)
    enst_window_dec   Σ_{window} hΣ|N|² ≤ Σ_{window} hν²A  ⇒  Q(n(k + 1)) ≤ Q(nk) and Q(nj) ≤ Q(0).
  The open part of OPEN_LEMMAS_NS.window_start_bound is thereby the window budget of the nonlinear term against the
  H² dissipation.
  Lean 4 core plus ns/WindowDecSuffP and ns/EnstGalerkin.
-/
import ns.WindowDecSuffP
import ns.EnstGalerkin

namespace WindowDecStepP
open DetChain NSChain LibRing DyadicSmallGlobal DyadicLarge FourierGalerkin ForceBound EnstStep EnstGalerkin

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem shift_le (x y c : R) (hxy : Le K O.toCone x y) : Le K O.toCone (K.add x c) (K.add y c) := by
  cases hxy with
  | intro e he =>
    refine ⟨e, he.1, ?_⟩
    calc K.add (K.add x c) e = K.add (K.add x e) c := by lib_ring
      _ = K.add y c := by rw [he.2]

theorem le_of_eq' (x y : R) (h : x = y) : Le K O.toCone x y :=
  ⟨K.zero, O.toCone.nn_zero, by rw [h]; lib_ring⟩

theorem add_right_comm' (a b c : R) : K.add (K.add a b) c = K.add (K.add a c) b := by lib_ring

/-- **One step**: Q(t + 1) + hν²A(t) ≤ Q(t) + hΣ|N_t|². -/
theorem step_Q (l : List I) (kz : I → Int × Int × Int) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (A : Nat → I → V3 R) (Nf : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nf t r)) (t : Nat) :
    Le K O.toCone
      (K.add (EnstGlobal.Q K ν h (Zs K l kz A) (As K l kz A) (t + 1)) (K.mul (K.mul h (K.mul ν ν)) (As K l kz A t)))
      (K.add (EnstGlobal.Q K ν h (Zs K l kz A) (As K l kz A) t) (K.mul h (lsum K (fun r => dot3 K (Nf t r) (Nf t r)) l))) :=
  le_trans' K O.toCone _ _ _
    (shift_le K O _ _ (K.mul (K.mul h (K.mul ν ν)) (As K l kz A t))
      (enst_step K O.toCone l h ν hh hν (wt K kz) (fun r => dot3_nn K O.toCone (kv K kz r)) (A (t + 1)) (A t) (Nf t)
        (fun r => hA t r)))
    (le_of_eq' K O _ _ (add_right_comm' K _ _ _))

/-- **Window decrease of Q from the window budget of the nonlinear term against the H² dissipation.** -/
theorem enst_window_dec (l : List I) (kz : I → Int × Int × Int) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (A : Nat → I → V3 R) (Nf : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nf t r)) (n : Nat)
    (hbud : ∀ k, Le K O.toCone
      (sumN K (fun i => K.mul h (lsum K (fun r => dot3 K (Nf (n * k + i) r) (Nf (n * k + i) r)) l)) n)
      (sumN K (fun i => K.mul (K.mul h (K.mul ν ν)) (As K l kz A (n * k + i))) n)) :
    (∀ k, Le K O.toCone (EnstGlobal.Q K ν h (Zs K l kz A) (As K l kz A) (n * (k + 1)))
      (EnstGlobal.Q K ν h (Zs K l kz A) (As K l kz A) (n * k))) ∧
    ∀ j, Le K O.toCone (EnstGlobal.Q K ν h (Zs K l kz A) (As K l kz A) (n * j))
      (EnstGlobal.Q K ν h (Zs K l kz A) (As K l kz A) 0) :=
  WindowDecSuffP.window_dec_Q K O ν h (Zs K l kz A) (As K l kz A)
    (fun t => K.mul (K.mul h (K.mul ν ν)) (As K l kz A t))
    (fun t => K.mul h (lsum K (fun r => dot3 K (Nf t r) (Nf t r)) l)) n
    (step_Q K O l kz h ν hh hν A Nf hA) hbud

end Gen
end WindowDecStepP

#print axioms WindowDecStepP.shift_le
#print axioms WindowDecStepP.le_of_eq'
#print axioms WindowDecStepP.add_right_comm'
#print axioms WindowDecStepP.step_Q
#print axioms WindowDecStepP.enst_window_dec
