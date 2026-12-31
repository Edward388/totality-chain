/-
  ym/ModeSum — T45, CL1-b3 (Band0, region of BandP, step 47m-15j): the antiperiodic box against the periodic one, all modes of a time slice together.
  A slice has V sites; u_k, k < V, are rational vectors, orthogonal but not normalised, with weights ρ_k: |g|² = Σ_k ρ_k ⟨u_k, g⟩² and
  ⟨u_j, Σ_k ρ_k c_k u_k⟩ = c_j are HYPOTHESES (Gram–Schmidt of approximate cosines gives them without error).
    bx A f N    the form Σ_{t ≤ N} (|f_{t+1} − f_t|² + A(f_t)) of a box, f_{N+1} = f_0 or − f_0
    split       if A(g) = Σ_k ρ_k m_k ⟨u_k, g⟩² then **bx A f N = Σ_k ρ_k fr m_k ⟨u_k, f⟩ N**, a sum of the chains of ym/RingDet
    shift       moving f_t by Σ_k ρ_k s_k(t) ⟨u_k, f_0⟩ u_k moves each chain by s_k(t) times its value at the time 0
    main        **the moved antiperiodic form is the periodic one plus Σ_k ρ_k w_k ⟨u_k, f_0⟩²**, with ρ_k ⟨u_k, f_0⟩² ≤ d_k bx A f N and w_k d_k = 4 / dt(m_k)
  This is the hypothesis of ym/PivFun.ratio with the factor ∏_k (1 + 4 / dt(m_k)).  The error of A for approximate modes and the numbering of the sites are not
  treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RingAnti

namespace ModeSum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussLoss (tw dt)
open RingDet (fr)
open PivFun (su)

/-! ## sums -/

theorem su_ext : ∀ (n : Nat) (f g : Nat → Q), (∀ i, i < n → f i = g i) → su n f = su n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show ratR.add (f n) (su n f) = ratR.add (g n) (su n g)
    rw [h n (Nat.lt_succ_self n), su_ext n f g (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem su_add : ∀ (n : Nat) (f g : Nat → Q), su n (fun i => ratR.add (f i) (g i)) = ratR.add (su n f) (su n g)
  | 0, _, _ => by
    show ratR.zero = ratR.add ratR.zero ratR.zero
    lib_ring
  | n + 1, f, g => by
    show ratR.add (ratR.add (f n) (g n)) (su n (fun i => ratR.add (f i) (g i))) = ratR.add (ratR.add (f n) (su n f)) (ratR.add (g n) (su n g))
    rw [su_add n f g]
    generalize su n f = u
    generalize su n g = v
    lib_ring

theorem su_mul (c : Q) : ∀ (n : Nat) (f : Nat → Q), su n (fun i => ratR.mul c (f i)) = ratR.mul c (su n f)
  | 0, _ => by
    show ratR.zero = ratR.mul c ratR.zero
    lib_ring
  | n + 1, f => by
    show ratR.add (ratR.mul c (f n)) (su n (fun i => ratR.mul c (f i))) = ratR.mul c (ratR.add (f n) (su n f))
    rw [su_mul c n f]
    generalize su n f = u
    lib_ring

theorem su_zero : ∀ n : Nat, su n (fun _ => ratR.zero) = ratR.zero
  | 0 => rfl
  | n + 1 => by
    show ratR.add ratR.zero (su n (fun _ => ratR.zero)) = ratR.zero
    rw [su_zero n]
    lib_ring

theorem su_swap (n : Nat) (f : Nat → Nat → Q) : ∀ m : Nat, su m (fun i => su n (fun j => f i j)) = su n (fun j => su m (fun i => f i j))
  | 0 => (su_zero n).symm
  | m + 1 => by
    show ratR.add (su n (fun j => f m j)) (su m (fun i => su n (fun j => f i j))) = su n (fun j => ratR.add (f m j) (su m (fun i => f i j)))
    rw [su_swap n f m, su_add]

theorem su_nn : ∀ (n : Nat) (f : Nat → Q), (∀ i, i < n → ratO.le ratR.zero (f i)) → ratO.le ratR.zero (su n f)
  | 0, _, _ => ratO.le_refl _
  | n + 1, f, h => nn_add ratR ratO _ _ (h n (Nat.lt_succ_self n)) (su_nn n f (fun i hi => h i (Nat.lt_succ_of_lt hi)))

/-- one term of a sum of terms ≥ 0 -/
theorem su_one : ∀ (n : Nat) (f : Nat → Q), (∀ i, i < n → ratO.le ratR.zero (f i)) → ∀ k, k < n → ratO.le (f k) (su n f)
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, f, h, k, hk => by
    have h' : ∀ i, i < n → ratO.le ratR.zero (f i) := fun i hi => h i (Nat.lt_succ_of_lt hi)
    cases Nat.lt_or_ge k n with
    | inl l =>
      refine ratO.le_trans _ _ _ (su_one n f h' k l) (of_cert ratR ratO _ _ _ (h n (Nat.lt_succ_self n)) ?_)
      show ratR.add (ratR.add (f n) (su n f)) (ratR.neg (su n f)) = f n
      generalize su n f = u
      lib_ring
    | inr l =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) l
      rw [e]
      refine of_cert ratR ratO _ _ _ (su_nn n f h') ?_
      show ratR.add (ratR.add (f n) (su n f)) (ratR.neg (f n)) = su n f
      generalize su n f = u
      lib_ring

theorem fr_su (m : Q) (a : Nat → Q) : ∀ N, fr ratR m a N = su (N + 1) (fun t => ratR.add (ratR.mul (ratR.add (a (t + 1)) (ratR.neg (a t))) (ratR.add (a (t + 1)) (ratR.neg (a t)))) (ratR.mul m (ratR.mul (a t) (a t))))
  | 0 => by
    show ratR.add (ratR.mul (ratR.add (a 1) (ratR.neg (a 0))) (ratR.add (a 1) (ratR.neg (a 0)))) (ratR.mul m (ratR.mul (a 0) (a 0))) = ratR.add (ratR.add (ratR.mul (ratR.add (a 1) (ratR.neg (a 0))) (ratR.add (a 1) (ratR.neg (a 0)))) (ratR.mul m (ratR.mul (a 0) (a 0)))) ratR.zero
    lib_ring
  | N + 1 => by
    show ratR.add (fr ratR m a N) (ratR.add (ratR.mul (ratR.add (a (N + 2)) (ratR.neg (a (N + 1)))) (ratR.add (a (N + 2)) (ratR.neg (a (N + 1))))) (ratR.mul m (ratR.mul (a (N + 1)) (a (N + 1))))) = ratR.add _ (su (N + 1) _)
    rw [← fr_su m a N]
    exact ratR.add_comm _ _

theorem fr_nn (m : Q) (hm : ratO.le ratR.zero m) (a : Nat → Q) (N : Nat) : ratO.le ratR.zero (fr ratR m a N) := by
  rw [fr_su]
  exact su_nn _ _ (fun t _ => nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO _) (ratO.mul_nonneg _ _ hm (TwistGap.sq0 ratR ratO _)))

/-! ## the modes -/

section
variable (V : Nat) (u : Nat → Nat → Q) (ρ m : Nat → Q)

/-- ⟨u_k, g⟩ -/
def am (k : Nat) (g : Nat → Q) : Q := su V (fun y => ratR.mul (u k y) (g y))

theorem am_add (k : Nat) (g h : Nat → Q) : am V u k (fun y => ratR.add (g y) (h y)) = ratR.add (am V u k g) (am V u k h) := by
  unfold am
  rw [← su_add]
  exact su_ext _ _ _ (fun y _ => by
    dsimp only
    lib_ring)

theorem am_sub (k : Nat) (g h : Nat → Q) : am V u k (fun y => ratR.add (g y) (ratR.neg (h y))) = ratR.add (am V u k g) (ratR.neg (am V u k h)) := by
  have e : am V u k (fun y => ratR.mul (ratR.neg ratR.one) (h y)) = ratR.neg (am V u k h) := by
    unfold am
    rw [su_ext V _ (fun y => ratR.mul (ratR.neg ratR.one) (ratR.mul (u k y) (h y))) (fun y _ => by
    dsimp only
    lib_ring), su_mul]
    generalize su V (fun y => ratR.mul (u k y) (h y)) = z
    lib_ring
  rw [← e, ← am_add]
  unfold am
  exact su_ext _ _ _ (fun y _ => by
    dsimp only
    lib_ring)

/-- the form of a box -/
def bx (A : (Nat → Q) → Q) (f : Nat → Nat → Q) (N : Nat) : Q :=
  su (N + 1) (fun t => ratR.add (su V (fun y => ratR.mul (ratR.add (f (t + 1) y) (ratR.neg (f t y))) (ratR.add (f (t + 1) y) (ratR.neg (f t y))))) (A (f t)))

/-- the potential of the modes -/
def pot (g : Nat → Q) : Q := su V (fun k => ratR.mul (ρ k) (ratR.mul (m k) (ratR.mul (am V u k g) (am V u k g))))

variable (P : ∀ g : Nat → Q, su V (fun y => ratR.mul (g y) (g y)) = su V (fun k => ratR.mul (ρ k) (ratR.mul (am V u k g) (am V u k g))))

include P in
/-- **the box as a sum of chains** -/
theorem split (f : Nat → Nat → Q) (N : Nat) : bx V (pot V u ρ m) f N = su V (fun k => ratR.mul (ρ k) (fr ratR (m k) (fun t => am V u k (f t)) N)) := by
  have e : ∀ t, ratR.add (su V (fun y => ratR.mul (ratR.add (f (t + 1) y) (ratR.neg (f t y))) (ratR.add (f (t + 1) y) (ratR.neg (f t y))))) (pot V u ρ m (f t)) =
      su V (fun k => ratR.mul (ρ k) (ratR.add (ratR.mul (ratR.add (am V u k (f (t + 1))) (ratR.neg (am V u k (f t)))) (ratR.add (am V u k (f (t + 1))) (ratR.neg (am V u k (f t))))) (ratR.mul (m k) (ratR.mul (am V u k (f t)) (am V u k (f t)))))) := fun t => by
    rw [P (fun y => ratR.add (f (t + 1) y) (ratR.neg (f t y)))]
    unfold pot
    rw [← su_add]
    exact su_ext _ _ _ (fun k _ => by
      rw [am_sub]
      lib_ring)
  unfold bx
  rw [su_ext (N + 1) _ _ (fun t _ => e t), su_swap]
  refine su_ext _ _ _ (fun k _ => ?_)
  rw [su_mul, fr_su]

variable (O : ∀ (c : Nat → Q) (j : Nat), j < V → am V u j (fun y => su V (fun k => ratR.mul (ratR.mul (ρ k) (c k)) (u k y))) = c j)

/-- the moved field -/
def mo (s : Nat → Nat → Q) (f : Nat → Nat → Q) (t : Nat) (y : Nat) : Q :=
  ratR.add (f t y) (su V (fun k => ratR.mul (ratR.mul (ρ k) (ratR.mul (am V u k (f 0)) (s k t))) (u k y)))

include O in
/-- **each mode is moved by its own value at the time 0** -/
theorem shift (s : Nat → Nat → Q) (f : Nat → Nat → Q) (t j : Nat) (hj : j < V) :
    am V u j (mo V u ρ s f t) = ratR.add (am V u j (f t)) (ratR.mul (am V u j (f 0)) (s j t)) := by
  refine (am_add V u j (f t) (fun y => su V (fun k => ratR.mul (ratR.mul (ρ k) (ratR.mul (am V u k (f 0)) (s k t))) (u k y)))).trans ?_
  exact congrArg (ratR.add (am V u j (f t))) (O (fun k => ratR.mul (am V u k (f 0)) (s k t)) j hj)

/-- what is needed of the shift of one mode, given by ym/RingAnti.mode -/
def Good (s : Nat → Q) (w d mk : Q) (N : Nat) : Prop := ∀ a : Nat → Q, a (N + 1) = a 0 →
  fr ratR mk (fun t => ratR.add (a t) (ratR.mul (a 0) (s t))) N = ratR.add (fr ratR mk a N) (ratR.mul w (ratR.mul (a 0) (a 0))) ∧
  ratO.le (ratR.mul (a 0) (a 0)) (ratR.mul d (fr ratR mk a N))

include P O in
/-- **the antiperiodic box at the moved point** -/
theorem main (hρ : ∀ k, k < V → ratO.le ratR.zero (ρ k)) (hm : ∀ k, k < V → ratO.le ratR.zero (m k)) (N : Nat) (s : Nat → Nat → Q) (w d : Nat → Q) (d0 : ∀ k, k < V → ratO.le ratR.zero (d k))
    (hs : ∀ k, k < V → Good (s k) (w k) (d k) (m k) N) (f : Nat → Nat → Q) (hf : f (N + 1) = f 0) :
    bx V (pot V u ρ m) (mo V u ρ s f) N = ratR.add (bx V (pot V u ρ m) f N) (su V (fun k => ratR.mul (w k) (ratR.mul (ρ k) (ratR.mul (am V u k (f 0)) (am V u k (f 0)))))) ∧
    ∀ k, k < V → ratO.le (ratR.mul (ρ k) (ratR.mul (am V u k (f 0)) (am V u k (f 0)))) (ratR.mul (d k) (bx V (pot V u ρ m) f N)) := by
  have cl : ∀ k, (fun t => am V u k (f t)) (N + 1) = (fun t => am V u k (f t)) 0 := fun k => congrArg (am V u k) hf
  constructor
  · rw [split V u ρ m P, split V u ρ m P, ← su_add]
    refine su_ext _ _ _ (fun k hk => ?_)
    have q := (hs k hk (fun t => am V u k (f t)) (cl k)).1
    have e : fr ratR (m k) (fun t => am V u k (mo V u ρ s f t)) N = fr ratR (m k) (fun t => ratR.add (am V u k (f t)) (ratR.mul (am V u k (f 0)) (s k t))) N := by
      rw [fr_su, fr_su]
      refine su_ext _ _ _ (fun t _ => ?_)
      show ratR.add (ratR.mul (ratR.add (am V u k (mo V u ρ s f (t + 1))) (ratR.neg (am V u k (mo V u ρ s f t)))) (ratR.add (am V u k (mo V u ρ s f (t + 1))) (ratR.neg (am V u k (mo V u ρ s f t))))) (ratR.mul (m k) (ratR.mul (am V u k (mo V u ρ s f t)) (am V u k (mo V u ρ s f t)))) = _
      rw [shift V u ρ O s f (t + 1) k hk, shift V u ρ O s f t k hk]
    rw [e, q]
    generalize fr ratR (m k) (fun t => am V u k (f t)) N = F
    show ratR.mul (ρ k) (ratR.add F (ratR.mul (w k) (ratR.mul (am V u k (f 0)) (am V u k (f 0))))) = _
    lib_ring
  · intro k hk
    rw [split V u ρ m P]
    have q := (hs k hk (fun t => am V u k (f t)) (cl k)).2
    have r := su_one V (fun k => ratR.mul (ρ k) (fr ratR (m k) (fun t => am V u k (f t)) N)) (fun i hi => ratO.mul_nonneg _ _ (hρ i hi) (fr_nn _ (hm i hi) _ N)) k hk
    generalize su V (fun k => ratR.mul (ρ k) (fr ratR (m k) (fun t => am V u k (f t)) N)) = Z at r ⊢
    have a1 := ratO.mul_nonneg _ _ (hρ k hk) (to_sub ratR ratO _ _ q)
    have a2 := ratO.mul_nonneg _ _ (d0 k hk) (to_sub ratR ratO _ _ r)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a1 a2) ?_
    show _ = ratR.add (ratR.mul (ρ k) (ratR.add (ratR.mul (d k) (fr ratR (m k) (fun t => am V u k (f t)) N)) (ratR.neg (ratR.mul (am V u k (f 0)) (am V u k (f 0)))))) (ratR.mul (d k) (ratR.add Z (ratR.neg (ratR.mul (ρ k) (fr ratR (m k) (fun t => am V u k (f t)) N)))))
    generalize fr ratR (m k) (fun t => am V u k (f t)) N = F
    lib_ring
end

end ModeSum
#print axioms ModeSum.su_ext
#print axioms ModeSum.su_add
#print axioms ModeSum.su_mul
#print axioms ModeSum.su_zero
#print axioms ModeSum.su_swap
#print axioms ModeSum.su_nn
#print axioms ModeSum.su_one
#print axioms ModeSum.fr_su
#print axioms ModeSum.fr_nn
#print axioms ModeSum.am_add
#print axioms ModeSum.am_sub
#print axioms ModeSum.split
#print axioms ModeSum.shift
#print axioms ModeSum.main
