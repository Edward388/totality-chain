/-
  lib/WittExist.lean — T46 shared library: existence of Witt coordinates for sums and products (agent1 LGL P2d:
  integrality of Witt addition and multiplication). Let σ be a ring endomorphism of R lifting Frobenius modulo
  q = p·1 (p = k + 2 prime). For any ghost targets Φ with Φ_(n+1) ≡ σ(Φ_n) mod q^(n+1), there are coordinates S
  in R with w_m(S) = Φ_m for all m ≤ n. For x, y with σ x_i = x_i^p and σ y_i = y_i^p this applies to
  Φ = w(x) + w(y) and Φ = w(x) · w(y): the Witt sum and product have coordinates in R.
    upd, ghost_upd       changing a coordinate above n does not change w_n
    witt_exist           coordinates with prescribed ghost components up to n
    phi_add, phi_mul     the ghost targets of the sum and product satisfy the congruence
    witt_add_exist, witt_mul_exist
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DworkStep
import lib.KunRing

namespace LibWittExist
open DetChain LibRing LibSum LibBinom LibZp LibFrobLift LibGhostInt LibDworkStep

variable {R : Type} (K : CRing R)

/-- set coordinate j to s. -/
def upd (S : Nat → R) (j : Nat) (s : R) : Nat → R := fun i => cond (Nat.beq i j) s (S i)

theorem upd_lt (S : Nat → R) (j : Nat) (s : R) (i : Nat) (h : i < j) : upd S j s i = S i := by
  show cond (Nat.beq i j) s (S i) = S i
  cases hb : Nat.beq i j with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb ▸ h) (Nat.lt_irrefl j)

theorem upd_eq (S : Nat → R) (j : Nat) (s : R) : upd S j s j = s := by
  show cond (Nat.beq j j) s (S j) = s
  rw [LibKunRing.beq_self]; rfl

theorem ghost_ext (k : Nat) (x y : Nat → R) (n : Nat) (h : ∀ i, i < n + 1 → x i = y i) :
    ghost K k x n = ghost K k y n :=
  sum_rng_ext K _ _ (n + 1) (fun i hi => by rw [h i hi])

variable (σ : Endo K)

/-- **coordinates with prescribed ghost components.** -/
theorem witt_exist (k : Nat) (hp : Prime1 (k + 1)) (hσ : ∀ a, Div K (castN K (k + 2)) 1 (sub K (σ.f a) (pw K a (k + 2))))
    (Φ : Nat → R) (hΦ : ∀ n, Div K (castN K (k + 2)) (n + 1) (sub K (Φ (n + 1)) (σ.f (Φ n)))) :
    ∀ n, ∃ S : Nat → R, ∀ m, m < n + 1 → ghost K k S m = Φ m
  | 0 => ⟨fun _ => Φ 0, fun m hm => by
      cases m with
      | zero => show K.add (K.mul K.one (K.mul K.one (Φ 0))) K.zero = Φ 0; lib_ring
      | succ m => exact absurd (Nat.lt_of_succ_lt_succ hm) (Nat.not_lt_zero m)⟩
  | n + 1 => by
    obtain ⟨S, hS⟩ := witt_exist k hp hσ Φ hΦ n
    have h1 : Div K (castN K (k + 2)) (n + 1) (sub K (Φ (n + 1)) (σ.f (ghost K k S n))) := by
      rw [hS n (Nat.lt_succ_self n)]; exact hΦ n
    obtain ⟨s, hs⟩ := dwork_step K σ k hp hσ S n (Φ (n + 1)) h1
    refine ⟨upd S (n + 1) s, fun m hm => ?_⟩
    cases Nat.lt_or_ge m (n + 1) with
    | inl hlt =>
      rw [ghost_ext K k _ S m (fun i hi => upd_lt S (n + 1) s i (Nat.lt_of_lt_of_le hi hlt))]
      exact hS m hlt
    | inr hge =>
      have hm' : m = n + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hm) hge
      rw [hm', ghost_succ, upd_eq, hs,
        ghost_ext K k (fun i => pw K (upd S (n + 1) s i) (k + 2)) (fun i => pw K (S i) (k + 2)) n
          (fun i hi => by show pw K (upd S (n + 1) s i) (k + 2) = pw K (S i) (k + 2); rw [upd_lt S (n + 1) s i hi])]

/-- ghost targets of a sum. -/
theorem phi_add (k : Nat) (x y : Nat → R) (hx : ∀ i, σ.f (x i) = pw K (x i) (k + 2)) (hy : ∀ i, σ.f (y i) = pw K (y i) (k + 2))
    (n : Nat) : Div K (castN K (k + 2)) (n + 1)
      (sub K (K.add (ghost K k x (n + 1)) (ghost K k y (n + 1))) (σ.f (K.add (ghost K k x n) (ghost K k y n)))) := by
  refine ⟨K.add (x (n + 1)) (y (n + 1)), ?_⟩
  rw [ghost_succ, ghost_succ, σ.add, endo_ghost, endo_ghost,
    ghost_ext K k (fun i => σ.f (x i)) (fun i => pw K (x i) (k + 2)) n (fun i _ => hx i),
    ghost_ext K k (fun i => σ.f (y i)) (fun i => pw K (y i) (k + 2)) n (fun i _ => hy i)]
  unfold sub; lib_ring

/-- ghost targets of a product. -/
theorem phi_mul (k : Nat) (x y : Nat → R) (hx : ∀ i, σ.f (x i) = pw K (x i) (k + 2)) (hy : ∀ i, σ.f (y i) = pw K (y i) (k + 2))
    (n : Nat) : Div K (castN K (k + 2)) (n + 1)
      (sub K (K.mul (ghost K k x (n + 1)) (ghost K k y (n + 1))) (σ.f (K.mul (ghost K k x n) (ghost K k y n)))) := by
  rw [ghost_succ, ghost_succ, σ.mul, endo_ghost, endo_ghost,
    ghost_ext K k (fun i => σ.f (x i)) (fun i => pw K (x i) (k + 2)) n (fun i _ => hx i),
    ghost_ext K k (fun i => σ.f (y i)) (fun i => pw K (y i) (k + 2)) n (fun i _ => hy i)]
  refine ⟨K.add (K.add (K.mul (ghost K k (fun i => pw K (x i) (k + 2)) n) (y (n + 1)))
    (K.mul (x (n + 1)) (ghost K k (fun i => pw K (y i) (k + 2)) n)))
    (K.mul (pw K (castN K (k + 2)) (n + 1)) (K.mul (x (n + 1)) (y (n + 1)))), ?_⟩
  unfold sub; lib_ring

theorem witt_add_exist (k : Nat) (hp : Prime1 (k + 1)) (hσ : ∀ a, Div K (castN K (k + 2)) 1 (sub K (σ.f a) (pw K a (k + 2))))
    (x y : Nat → R) (hx : ∀ i, σ.f (x i) = pw K (x i) (k + 2)) (hy : ∀ i, σ.f (y i) = pw K (y i) (k + 2)) (n : Nat) :
    ∃ S : Nat → R, ∀ m, m < n + 1 → ghost K k S m = K.add (ghost K k x m) (ghost K k y m) :=
  witt_exist K σ k hp hσ (fun m => K.add (ghost K k x m) (ghost K k y m)) (phi_add K σ k x y hx hy) n

theorem witt_mul_exist (k : Nat) (hp : Prime1 (k + 1)) (hσ : ∀ a, Div K (castN K (k + 2)) 1 (sub K (σ.f a) (pw K a (k + 2))))
    (x y : Nat → R) (hx : ∀ i, σ.f (x i) = pw K (x i) (k + 2)) (hy : ∀ i, σ.f (y i) = pw K (y i) (k + 2)) (n : Nat) :
    ∃ S : Nat → R, ∀ m, m < n + 1 → ghost K k S m = K.mul (ghost K k x m) (ghost K k y m) :=
  witt_exist K σ k hp hσ (fun m => K.mul (ghost K k x m) (ghost K k y m)) (phi_mul K σ k x y hx hy) n

end LibWittExist

#print axioms LibWittExist.upd_lt
#print axioms LibWittExist.upd_eq
#print axioms LibWittExist.ghost_ext
#print axioms LibWittExist.witt_exist
#print axioms LibWittExist.phi_add
#print axioms LibWittExist.phi_mul
#print axioms LibWittExist.witt_add_exist
#print axioms LibWittExist.witt_mul_exist
