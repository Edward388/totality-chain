/-
  ns/WindowGrowP.lean — T37 (goal G859c2-s6b): a growth allowance in place of the per-window decrease of
  WindowDecSuffP (the decrease fails for Taylor–Green data, NS_LOG s5x). If every step satisfies
  q(t + 1) + d(t) ≤ q(t) + g(t) and on window k the summed growth exceeds the summed dissipation by at most s_k ≥ 0, then
    window_grow_one   q(n(k + 1)) ≤ q(nk) + s_k,
    window_grow_all   q(nj) ≤ q(0) + Σ_{k<j} s_k,
    window_grow_bound Σ_{k<j} s_k ≤ S for all j  ⇒  q(nj) ≤ q(0) + S.
  The open part of OPEN_LEMMAS_NS.window_start_bound becomes a summable bound on the window excess of production over
  dissipation.
  Lean 4 core plus ns/WindowDecSuffP.
-/
import ns.WindowDecSuffP

namespace WindowGrowP
open DetChain NSChain LibRing DyadicSmallGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- x + S_d ≤ y + S_g and S_g ≤ S_d + s give x ≤ y + s. -/
theorem cancel_grow (x y Sd Sg s : R) (h : Le K O.toCone (K.add x Sd) (K.add y Sg))
    (hb : Le K O.toCone Sg (K.add Sd s)) : Le K O.toCone x (K.add y s) := by
  cases h with
  | intro e he =>
    cases hb with
    | intro f hf =>
      refine ⟨K.add f e, O.toCone.nn_add _ _ hf.1 he.1, ?_⟩
      calc K.add x (K.add f e) = K.add (K.add (K.add (K.add x Sd) e) (K.add Sg f)) (K.neg (K.add Sd Sg)) := by lib_ring
        _ = K.add (K.add (K.add y Sg) (K.add Sd s)) (K.neg (K.add Sd Sg)) := by rw [he.2, hf.2]
        _ = K.add y s := by lib_ring

/-- **One window**: q(n(k + 1)) ≤ q(nk) + s_k. -/
theorem window_grow_one (q d g s : Nat → R) (n : Nat)
    (hstep : ∀ t, Le K O.toCone (K.add (q (t + 1)) (d t)) (K.add (q t) (g t)))
    (hgrow : ∀ k, Le K O.toCone (sumN K (fun i => g (n * k + i)) n)
      (K.add (sumN K (fun i => d (n * k + i)) n) (s k))) :
    ∀ k, Le K O.toCone (q (n * (k + 1))) (K.add (q (n * k)) (s k)) := fun k =>
  cancel_grow K O (q (n * k + n)) (q (n * k)) _ _ (s k) (WindowDecSuffP.acc K O q d g hstep (n * k) n) (hgrow k)

/-- **All windows**: q(nj) ≤ q(0) + Σ_{k<j} s_k. -/
theorem window_grow_all (q d g s : Nat → R) (n : Nat)
    (hstep : ∀ t, Le K O.toCone (K.add (q (t + 1)) (d t)) (K.add (q t) (g t)))
    (hgrow : ∀ k, Le K O.toCone (sumN K (fun i => g (n * k + i)) n)
      (K.add (sumN K (fun i => d (n * k + i)) n) (s k))) :
    ∀ j, Le K O.toCone (q (n * j)) (K.add (q 0) (sumN K s j))
  | 0 => ⟨K.zero, O.toCone.nn_zero, rfl⟩
  | j + 1 => by
    have h1 := window_grow_one K O q d g s n hstep hgrow j
    have h2 := DyadicLarge.le_add' K O.toCone _ _ (s j) (s j) (window_grow_all q d g s n hstep hgrow j)
      (le_refl' K O.toCone (s j))
    have e : K.add (K.add (q 0) (sumN K s j)) (s j) = K.add (q 0) (sumN K s (j + 1)) := by
      show K.add (K.add (q 0) (sumN K s j)) (s j) = K.add (q 0) (K.add (sumN K s j) (s j))
      lib_ring
    rw [e] at h2
    exact le_trans' K O.toCone _ _ _ h1 h2

/-- **Bounded growth**: Σ_{k<j} s_k ≤ S for all j gives q(nj) ≤ q(0) + S. -/
theorem window_grow_bound (q d g s : Nat → R) (n : Nat) (S : R)
    (hstep : ∀ t, Le K O.toCone (K.add (q (t + 1)) (d t)) (K.add (q t) (g t)))
    (hgrow : ∀ k, Le K O.toCone (sumN K (fun i => g (n * k + i)) n)
      (K.add (sumN K (fun i => d (n * k + i)) n) (s k)))
    (hS : ∀ j, Le K O.toCone (sumN K s j) S) :
    ∀ j, Le K O.toCone (q (n * j)) (K.add (q 0) S) := fun j =>
  le_trans' K O.toCone _ _ _ (window_grow_all K O q d g s n hstep hgrow j)
    (DyadicLarge.le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (q 0)) (hS j))

end Gen
end WindowGrowP

#print axioms WindowGrowP.cancel_grow
#print axioms WindowGrowP.window_grow_one
#print axioms WindowGrowP.window_grow_all
#print axioms WindowGrowP.window_grow_bound
