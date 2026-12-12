/-
  lib/WittFV.lean — T46 shared library: Witt Frobenius F and the relation F V = p on ghost components (agent1 LGL
  P2d). F is defined by w_n(F x) = w_(n+1)(x).
    phi_frob, witt_frob_exist   for σ a Frobenius lift with σ x_i = x_i^p, F x has coordinates in R
    ghost_fv                     w_n(F (V x)) = q · w_n(x)   (F V = p on ghost components)
    ghost_zero, add_neg_w, add_zero_w   0 and negatives in truncated Witt vectors
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittVT

namespace LibWittFV
open DetChain LibRing LibSum LibZp LibGhostInt LibFrobLift LibDworkStep LibWittExist LibWittVT

variable {R : Type} (K : CRing R) (σ : Endo K)

theorem phi_frob (k : Nat) (x : Nat → R) (hx : ∀ i, σ.f (x i) = pw K (x i) (k + 2)) (n : Nat) :
    Div K (castN K (k + 2)) (n + 1) (sub K (ghost K k x (n + 2)) (σ.f (ghost K k x (n + 1)))) := by
  refine ⟨K.mul (castN K (k + 2)) (x (n + 2)), ?_⟩
  rw [ghost_succ K k x (n + 1), endo_ghost,
    ghost_ext K k (fun i => σ.f (x i)) (fun i => pw K (x i) (k + 2)) (n + 1) (fun i _ => hx i)]
  show sub K (K.add _ (K.mul (K.mul (pw K (castN K (k + 2)) (n + 1)) (castN K (k + 2))) (x (n + 2)))) _ = _
  unfold sub; lib_ring

theorem witt_frob_exist (k : Nat) (hp : Prime1 (k + 1)) (hσ : ∀ a, Div K (castN K (k + 2)) 1 (sub K (σ.f a) (pw K a (k + 2))))
    (x : Nat → R) (hx : ∀ i, σ.f (x i) = pw K (x i) (k + 2)) (n : Nat) :
    ∃ S : Nat → R, ∀ m, m < n + 1 → ghost K k S m = ghost K k x (m + 1) :=
  witt_exist K σ k hp hσ (fun m => ghost K k x (m + 1)) (phi_frob K σ k x hx) n

/-- **F V = p on ghost components.** -/
theorem ghost_fv (k : Nat) (x S : Nat → R) (n : Nat) (hS : ∀ m, m < n + 1 → ghost K k S m = ghost K k (vsh K x) (m + 1)) :
    ∀ m, m < n + 1 → ghost K k S m = K.mul (castN K (k + 2)) (ghost K k x m) :=
  fun m hm => (hS m hm).trans (ghost_vsh K k x m)

theorem ghost_zero (k : Nat) (n : Nat) : ghost K k (fun _ => K.zero) n = K.zero := by
  unfold ghost
  refine Eq.trans (sum_rng_ext K _ (fun _ => K.zero) (n + 1) (fun i _ => ?_)) (sum_zero (toSemi K) _)
  show K.mul _ (pw K K.zero _) = K.zero
  rw [pw_zero_pos K _ (pow_pos' k _)]; lib_ring

/-- **x + (−x) = 0 in truncated Witt vectors** (q not a zero divisor). -/
theorem add_neg_w (k : Nat) (hq : ∀ a, K.mul (castN K (k + 2)) a = K.zero → a = K.zero) (n : Nat) (x N A : Nat → R)
    (hN : ∀ m, m < n + 1 → ghost K k N m = K.neg (ghost K k x m))
    (hA : ∀ m, m < n + 1 → ghost K k A m = K.add (ghost K k x m) (ghost K k N m)) :
    ∀ m, m < n + 1 → A m = K.zero :=
  LibWittRingLaw.same_ghost K k hq n A (fun _ => K.zero) (fun _ => K.zero)
    (fun m hm => by rw [hA m hm, hN m hm]; lib_ring) (fun m _ => ghost_zero K k m)

/-- x + 0 = x. -/
theorem add_zero_w (k : Nat) (hq : ∀ a, K.mul (castN K (k + 2)) a = K.zero → a = K.zero) (n : Nat) (x A : Nat → R)
    (hA : ∀ m, m < n + 1 → ghost K k A m = K.add (ghost K k x m) (ghost K k (fun _ => K.zero) m)) :
    ∀ m, m < n + 1 → A m = x m :=
  LibWittRingLaw.same_ghost K k hq n A x (fun m => ghost K k x m)
    (fun m hm => by rw [hA m hm, ghost_zero]; lib_ring) (fun _ _ => rfl)

end LibWittFV

#print axioms LibWittFV.phi_frob
#print axioms LibWittFV.witt_frob_exist
#print axioms LibWittFV.ghost_fv
#print axioms LibWittFV.ghost_zero
#print axioms LibWittFV.add_neg_w
#print axioms LibWittFV.add_zero_w
