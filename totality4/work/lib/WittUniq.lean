/-
  lib/WittUniq.lean — T46 shared library: ghost components determine Witt coordinates when q = p·1 is not a zero
  divisor (agent1 LGL P2d: uniqueness of Witt sums and products, e.g. over Z[x, y]).
    pw_nzd        q a = 0 ⇒ a = 0 gives q^m a = 0 ⇒ a = 0
    witt_uniq     w_m(S) = w_m(S') for all m ≤ n  ⇒  S_m = S'_m for all m ≤ n
    phi_neg, witt_neg_exist   the Witt negative has coordinates in R (any p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittExist

namespace LibWittUniq
open DetChain LibRing LibSum LibGhostInt LibWittExist

variable {R : Type} (K : CRing R)

theorem pw_nzd (q : R) (hq : ∀ a, K.mul q a = K.zero → a = K.zero) : ∀ m (a : R), K.mul (pw K q m) a = K.zero → a = K.zero
  | 0, a, h => by
    have : K.mul (pw K q 0) a = a := by show K.mul K.one a = a; lib_ring
    rw [← this]; exact h
  | m + 1, a, h => by
    have e : K.mul (pw K q (m + 1)) a = K.mul (pw K q m) (K.mul q a) := by show K.mul (K.mul (pw K q m) q) a = _; lib_ring
    rw [e] at h
    exact hq a (pw_nzd q hq m _ h)

/-- **uniqueness of Witt coordinates.** -/
theorem witt_uniq (k : Nat) (hq : ∀ a, K.mul (castN K (k + 2)) a = K.zero → a = K.zero) (S S' : Nat → R) :
    ∀ n, (∀ m, m < n + 1 → ghost K k S m = ghost K k S' m) → ∀ m, m < n + 1 → S m = S' m
  | 0, h, m, hm => by
    cases m with
    | succ m => exact absurd (Nat.lt_of_succ_lt_succ hm) (Nat.not_lt_zero m)
    | zero =>
      have e := h 0 (Nat.lt_succ_self 0)
      have e1 : ghost K k S 0 = S 0 := by show K.add (K.mul K.one (K.mul K.one (S 0))) K.zero = S 0; lib_ring
      have e2 : ghost K k S' 0 = S' 0 := by show K.add (K.mul K.one (K.mul K.one (S' 0))) K.zero = S' 0; lib_ring
      rw [e1, e2] at e; exact e
  | n + 1, h, m, hm => by
    have ih := witt_uniq k hq S S' n (fun m' hm' => h m' (Nat.lt_succ_of_lt hm'))
    cases Nat.lt_or_ge m (n + 1) with
    | inl hlt => exact ih m hlt
    | inr hge =>
      have hm' : m = n + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hm) hge
      rw [hm']
      have e := h (n + 1) (Nat.lt_succ_self _)
      rw [ghost_succ, ghost_succ,
        ghost_ext K k (fun i => pw K (S i) (k + 2)) (fun i => pw K (S' i) (k + 2)) n
          (fun i hi => by show pw K (S i) (k + 2) = pw K (S' i) (k + 2); rw [ih i hi])] at e
      have z : K.mul (pw K (castN K (k + 2)) (n + 1)) (K.add (S (n + 1)) (K.neg (S' (n + 1)))) = K.zero := by
        have : K.mul (pw K (castN K (k + 2)) (n + 1)) (K.add (S (n + 1)) (K.neg (S' (n + 1))))
            = K.add (K.add (ghost K k (fun i => pw K (S' i) (k + 2)) n) (K.mul (pw K (castN K (k + 2)) (n + 1)) (S (n + 1))))
                (K.neg (K.add (ghost K k (fun i => pw K (S' i) (k + 2)) n) (K.mul (pw K (castN K (k + 2)) (n + 1)) (S' (n + 1))))) := by
          lib_ring
        rw [this, e]; lib_ring
      have d := pw_nzd K _ hq (n + 1) _ z
      have : S (n + 1) = K.add (K.add (S (n + 1)) (K.neg (S' (n + 1)))) (S' (n + 1)) := by lib_ring
      rw [this, d]; lib_ring

open LibFrobLift LibDworkStep LibZp in
/-- ghost targets of a negative: −w(x) (any p). -/
theorem phi_neg (σ : Endo K) (k : Nat) (x : Nat → R) (hx : ∀ i, σ.f (x i) = pw K (x i) (k + 2)) (n : Nat) :
    Div K (castN K (k + 2)) (n + 1) (sub K (K.neg (ghost K k x (n + 1))) (σ.f (K.neg (ghost K k x n)))) := by
  have hneg : ∀ a, σ.f (K.neg a) = K.neg (σ.f a) := by
    intro a
    have e : K.add (σ.f (K.neg a)) (σ.f a) = K.zero := by rw [← σ.add]; rw [show K.add (K.neg a) a = K.zero by lib_ring]; exact σ.zero
    have : σ.f (K.neg a) = K.add (K.add (σ.f (K.neg a)) (σ.f a)) (K.neg (σ.f a)) := by lib_ring
    rw [this, e]; lib_ring
  refine ⟨K.neg (x (n + 1)), ?_⟩
  rw [ghost_succ, hneg, endo_ghost,
    ghost_ext K k (fun i => σ.f (x i)) (fun i => pw K (x i) (k + 2)) n (fun i _ => hx i)]
  unfold sub; lib_ring

open LibFrobLift LibDworkStep LibZp in
theorem witt_neg_exist (σ : Endo K) (k : Nat) (hp : Prime1 (k + 1))
    (hσ : ∀ a, Div K (castN K (k + 2)) 1 (sub K (σ.f a) (pw K a (k + 2))))
    (x : Nat → R) (hx : ∀ i, σ.f (x i) = pw K (x i) (k + 2)) (n : Nat) :
    ∃ S : Nat → R, ∀ m, m < n + 1 → ghost K k S m = K.neg (ghost K k x m) :=
  witt_exist K σ k hp hσ (fun m => K.neg (ghost K k x m)) (phi_neg K σ k x hx) n

end LibWittUniq

#print axioms LibWittUniq.pw_nzd
#print axioms LibWittUniq.witt_uniq
#print axioms LibWittUniq.phi_neg
#print axioms LibWittUniq.witt_neg_exist
