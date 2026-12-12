/-
  ns/WindowDecSuffP.lean — T37 (goal G859c2-s5y): a sufficient condition for the per-window decrease of Q used by
  WindowInductP.global_dec_Q_P. If every step satisfies
    q(t + 1) + d(t) ≤ q(t) + g(t)          (d = dissipation, g = nonlinear growth in one step)
  and on every window [nk, n(k + 1)) the summed growth is at most the summed dissipation, then
    window_dec_suff   q(n(k + 1)) ≤ q(nk) for every k,
    window_dec_all    q(nj) ≤ q(0) for every j,
  and window_dec_Q is the same for q = EnstGlobal.Q. The open part of OPEN_LEMMAS_NS.window_start_bound is thereby
  the window budget Σ_{window} g ≤ Σ_{window} d (dissipation dominates growth on each window).
  Lean 4 core plus ns/WindowInductP.
-/
import ns.WindowInductP

namespace WindowDecSuffP
open DetChain NSChain LibRing DyadicSmallGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- Algebra of one accumulation step. -/
theorem acc_key (x y z D1 D2 G1 G2 e1 e2 : R)
    (h1 : K.add (K.add y D1) e1 = K.add z G1) (h2 : K.add (K.add x D2) e2 = K.add y G2) :
    K.add (K.add x (K.add D1 D2)) (K.add e1 e2) = K.add z (K.add G1 G2) := by
  calc K.add (K.add x (K.add D1 D2)) (K.add e1 e2)
        = K.add (K.add (K.add (K.add x D2) e2) (K.add (K.add y D1) e1)) (K.neg y) := by lib_ring
    _ = K.add (K.add (K.add y G2) (K.add z G1)) (K.neg y) := by rw [h1, h2]
    _ = K.add z (K.add G1 G2) := by lib_ring

/-- Accumulated step inequality over m steps from a. -/
theorem acc (q d g : Nat → R)
    (hstep : ∀ t, Le K O.toCone (K.add (q (t + 1)) (d t)) (K.add (q t) (g t))) (a : Nat) :
    ∀ m, Le K O.toCone (K.add (q (a + m)) (sumN K (fun i => d (a + i)) m))
      (K.add (q a) (sumN K (fun i => g (a + i)) m))
  | 0 => le_refl' K O.toCone _
  | m + 1 => by
    cases acc q d g hstep a m with
    | intro e1 h1 =>
      cases hstep (a + m) with
      | intro e2 h2 =>
        exact ⟨K.add e1 e2, O.toCone.nn_add _ _ h1.1 h2.1,
          acc_key K (q (a + m + 1)) (q (a + m)) (q a) (sumN K (fun i => d (a + i)) m) (d (a + m))
            (sumN K (fun i => g (a + i)) m) (g (a + m)) e1 e2 h1.2 h2.2⟩

/-- Cancel the window sums: x + S_d ≤ y + S_g and S_g ≤ S_d give x ≤ y. -/
theorem cancel_budget (x y Sd Sg : R) (h : Le K O.toCone (K.add x Sd) (K.add y Sg))
    (hb : Le K O.toCone Sg Sd) : Le K O.toCone x y := by
  cases h with
  | intro e he =>
    cases hb with
    | intro f hf =>
      refine ⟨K.add f e, O.toCone.nn_add _ _ hf.1 he.1, ?_⟩
      calc K.add x (K.add f e) = K.add (K.add (K.add x (K.add Sg f)) e) (K.neg Sg) := by lib_ring
        _ = K.add (K.add (K.add x Sd) e) (K.neg Sg) := by rw [hf.2]
        _ = K.add (K.add y Sg) (K.neg Sg) := by rw [he.2]
        _ = y := by lib_ring

/-- **Window decrease from the window budget.** -/
theorem window_dec_suff (q d g : Nat → R) (n : Nat)
    (hstep : ∀ t, Le K O.toCone (K.add (q (t + 1)) (d t)) (K.add (q t) (g t)))
    (hbud : ∀ k, Le K O.toCone (sumN K (fun i => g (n * k + i)) n) (sumN K (fun i => d (n * k + i)) n)) :
    ∀ k, Le K O.toCone (q (n * (k + 1))) (q (n * k)) := fun k =>
  cancel_budget K O (q (n * k + n)) (q (n * k)) _ _ (acc K O q d g hstep (n * k) n) (hbud k)

/-- Window starts stay below the initial value. -/
theorem window_dec_all (q d g : Nat → R) (n : Nat)
    (hstep : ∀ t, Le K O.toCone (K.add (q (t + 1)) (d t)) (K.add (q t) (g t)))
    (hbud : ∀ k, Le K O.toCone (sumN K (fun i => g (n * k + i)) n) (sumN K (fun i => d (n * k + i)) n)) :
    ∀ j, Le K O.toCone (q (n * j)) (q 0) :=
  WindowInductP.window_induct K O q n (window_dec_suff K O q d g n hstep hbud)

/-- The same for the enstrophy functional Q = νZ + hν²A of EnstGlobal. -/
theorem window_dec_Q (ν h : R) (Z A d g : Nat → R) (n : Nat)
    (hstep : ∀ t, Le K O.toCone (K.add (EnstGlobal.Q K ν h Z A (t + 1)) (d t)) (K.add (EnstGlobal.Q K ν h Z A t) (g t)))
    (hbud : ∀ k, Le K O.toCone (sumN K (fun i => g (n * k + i)) n) (sumN K (fun i => d (n * k + i)) n)) :
    (∀ k, Le K O.toCone (EnstGlobal.Q K ν h Z A (n * (k + 1))) (EnstGlobal.Q K ν h Z A (n * k))) ∧
    ∀ j, Le K O.toCone (EnstGlobal.Q K ν h Z A (n * j)) (EnstGlobal.Q K ν h Z A 0) :=
  ⟨window_dec_suff K O (EnstGlobal.Q K ν h Z A) d g n hstep hbud,
   window_dec_all K O (EnstGlobal.Q K ν h Z A) d g n hstep hbud⟩

end Gen
end WindowDecSuffP

#print axioms WindowDecSuffP.acc_key
#print axioms WindowDecSuffP.acc
#print axioms WindowDecSuffP.cancel_budget
#print axioms WindowDecSuffP.window_dec_suff
#print axioms WindowDecSuffP.window_dec_all
#print axioms WindowDecSuffP.window_dec_Q
