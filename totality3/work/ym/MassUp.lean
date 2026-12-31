/-
  ym/MassUp — T45, CL1-b3 (Band0, region of BandP, step 47m-15d): the ratio of the determinants with one more mass, and the modes of mass 0.
  dt m n is the determinant of a periodic chain of n sites with the mass m, dt m n + τ the one with a phase; τ = 4 is the antiperiodic chain.
    cs_up    the traces increase with the mass;  dt_up: **so do the determinants**
    swp      ∏ (b + τ) ∏ a ≤ ∏ (a + τ) ∏ b if a ≤ b, term by term
    more     **a bound k ∏ (a + τ) ≤ k' ∏ a goes over to every b ≥ a**: so ym/TwBox.ratio holds with one mass μ ≥ 0 added to all modes
    zero     a list of modes with the mass at least μ and 4 ≤ c n² μ:  ∏ (dt + τ) ≤ (1 + c)^(number) ∏ dt
    both     **together, all modes, those of mass 0 included**
  In a cell of radius r a weight exp(−|x|²/r²) costs a constant, which is a mass μ; with 1/μ and the number of the modes of mass 0 in hand the factor (1 + c)^(number) is a
  power of β.  That the form of the box has these modes is not proved here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwBox
import ym.B3Box

namespace MassUp

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable (h1 : O.le K.zero K.one) (m m' : R) (hm : O.le K.zero m) (h : O.le m m')

include h1 hm h in
/-- the traces increase with the mass, and so do their steps -/
theorem cs_up : ∀ n, O.le K.zero (K.add (cs K m' n) (K.neg (cs K m n))) ∧
    O.le K.zero (K.add (K.add (cs K m' (n + 1)) (K.neg (cs K m (n + 1)))) (K.neg (K.add (cs K m' n) (K.neg (cs K m n)))))
  | 0 => by
    have a := to_sub K O _ _ h
    constructor
    · refine R2aAbs.leq K O _ _ ?_
      show K.zero = K.add (tw K) (K.neg (tw K))
      lib_ring
    · refine O.le_trans _ _ _ a (R2aAbs.leq K O _ _ ?_)
      show K.add m' (K.neg m) = K.add (K.add (K.add (tw K) m') (K.neg (K.add (tw K) m))) (K.neg (K.add (tw K) (K.neg (tw K))))
      generalize tw K = t
      lib_ring
  | n + 1 => by
    obtain ⟨a, b⟩ := cs_up n
    have d1 : O.le K.zero (K.add (cs K m' (n + 1)) (K.neg (cs K m (n + 1)))) := of_cert K O _ _ _ (nn_add K O _ _ a b) (by lib_ring)
    have c0 : O.le K.zero (cs K m (n + 1)) := by
      have q := dt_nn K O h1 m hm (n + 1)
      unfold dt at q
      refine of_cert K O _ _ _ (nn_add K O _ _ q (nn_add K O _ _ h1 h1)) ?_
      unfold tw
      lib_ring
    have m0 := O.le_trans _ _ _ hm h
    refine ⟨d1, ?_⟩
    have p := nn_add K O _ _ (nn_add K O _ _ b (O.mul_nonneg _ _ m0 d1)) (O.mul_nonneg _ _ (to_sub K O _ _ h) c0)
    refine O.le_trans _ _ _ p (R2aAbs.leq K O _ _ ?_)
    show _ = K.add (K.add (K.add (K.mul (K.add (tw K) m') (cs K m' (n + 1))) (K.neg (cs K m' n))) (K.neg (K.add (K.mul (K.add (tw K) m) (cs K m (n + 1))) (K.neg (cs K m n)))))
      (K.neg (K.add (cs K m' (n + 1)) (K.neg (cs K m (n + 1)))))
    unfold tw
    lib_ring

include h1 hm h in
/-- **the determinant increases with the mass** -/
theorem dt_up (n : Nat) : O.le (dt K m n) (dt K m' n) := by
  refine of_cert K O _ _ _ (cs_up K O h1 m m' hm h n).1 ?_
  unfold dt
  lib_ring
end

section
variable {A : Type} (a b τ : A → R)

/-- **the exchange of two products** -/
theorem swp (h1 : O.le K.zero K.one) : ∀ l : List A, (∀ x, x ∈ l → O.le K.zero (a x) ∧ O.le (a x) (b x) ∧ O.le K.zero (τ x)) →
    O.le K.zero (pr K a l) ∧ O.le K.zero (pr K b l) ∧ O.le K.zero (pr K (fun x => K.add (a x) (τ x)) l) ∧ O.le K.zero (pr K (fun x => K.add (b x) (τ x)) l) ∧
    O.le (K.mul (pr K (fun x => K.add (b x) (τ x)) l) (pr K a l)) (K.mul (pr K (fun x => K.add (a x) (τ x)) l) (pr K b l))
  | [], _ => ⟨h1, h1, h1, h1, O.le_refl _⟩
  | x :: l, h => by
    obtain ⟨p1, p2, p3, p4, p5⟩ := swp h1 l (fun y hy => h y (List.Mem.tail _ hy))
    obtain ⟨q1, q2, q3⟩ := h x (List.Mem.head _)
    have b0 := O.le_trans _ _ _ q1 q2
    have at0 := nn_add K O _ _ q1 q3
    have bt0 := nn_add K O _ _ b0 q3
    refine ⟨O.mul_nonneg _ _ q1 p1, O.mul_nonneg _ _ b0 p2, O.mul_nonneg _ _ at0 p3, O.mul_nonneg _ _ bt0 p4, ?_⟩
    have s1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ bt0 q1) (to_sub K O _ _ p5)
    have s2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ q3 (to_sub K O _ _ q2)) (O.mul_nonneg _ _ p3 p2)
    refine of_cert K O _ _ _ (nn_add K O _ _ s1 s2) ?_
    show K.add (K.mul (K.mul (K.add (a x) (τ x)) (pr K (fun x => K.add (a x) (τ x)) l)) (K.mul (b x) (pr K b l))) (K.neg (K.mul (K.mul (K.add (b x) (τ x)) (pr K (fun x => K.add (b x) (τ x)) l)) (K.mul (a x) (pr K a l)))) = _
    generalize pr K a l = u1
    generalize pr K b l = u2
    generalize pr K (fun x => K.add (a x) (τ x)) l = u3
    generalize pr K (fun x => K.add (b x) (τ x)) l = u4
    lib_ring

/-- **a bound of the ratio goes over to larger determinants** -/
theorem more (h1 : O.le K.zero K.one) (l : List A) (h : ∀ x, x ∈ l → O.le K.zero (a x) ∧ O.le (a x) (b x) ∧ O.le K.zero (τ x)) (hp : Pos K O (pr K a l)) (k k' : R) (k0 : O.le K.zero k)
    (e : O.le (K.mul k (pr K (fun x => K.add (a x) (τ x)) l)) (K.mul k' (pr K a l))) :
    O.le (K.mul k (pr K (fun x => K.add (b x) (τ x)) l)) (K.mul k' (pr K b l)) := by
  obtain ⟨_, p2, _, _, p5⟩ := swp K O a b τ h1 l h
  refine B3Box.cancelN K O (pr K a l) _ _ hp ?_
  have s1 := O.mul_nonneg _ _ k0 (to_sub K O _ _ p5)
  have s2 := O.mul_nonneg _ _ p2 (to_sub K O _ _ e)
  refine of_cert K O _ _ _ (nn_add K O _ _ s1 s2) ?_
  generalize pr K a l = u1
  generalize pr K b l = u2
  generalize pr K (fun x => K.add (a x) (τ x)) l = u3
  generalize pr K (fun x => K.add (b x) (τ x)) l = u4
  lib_ring
end

section
variable (h1 : O.le K.zero K.one) (n : Nat) (μ c : R) (μ0 : O.le K.zero μ) (c0 : O.le K.zero c) (hc : O.le (fo K) (K.mul c (K.mul (K.mul (cN K n) (cN K n)) μ)))
  (τ : R → R) (t0 : ∀ m, O.le K.zero (τ m)) (t4 : ∀ m, O.le (τ m) (fo K))

include h1 μ0 c0 hc t0 t4 in
/-- **the modes of small mass** -/
theorem zero (l : List R) (h : ∀ m, m ∈ l → O.le μ m) : O.le (pr K (fun m => K.add (dt K m n) (τ m)) l) (K.mul (TwGroup.pw K (K.add K.one c) l.length) (pr K (fun m => dt K m n) l)) := by
  refine (TwGroup.few K O h1 (fun m => dt K m n) τ c c0 t0 t4 l (fun m hm => ?_)).2.2
  have g := O.le_trans _ _ _ (dt_low K O h1 μ μ0 n) (dt_up K O h1 μ m μ0 (h m hm) n)
  refine ⟨O.le_trans _ _ _ (dt_nn K O h1 μ μ0 n) (dt_up K O h1 μ m μ0 (h m hm) n), O.le_trans _ _ _ hc ?_⟩
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ c0 (to_sub K O _ _ g)) (by lib_ring)

include h1 μ0 c0 hc t0 t4 in
/-- **all modes with the mass μ added** : l the modes with a bound of the ratio without μ, l₀ the others -/
theorem both (l l0 : List R) (hl : ∀ m, m ∈ l → O.le K.zero m) (hz : ∀ m, m ∈ l0 → O.le K.zero m) (hp : Pos K O (pr K (fun m => dt K m n) l)) (k k' : R) (k0 : O.le K.zero k) (k0' : O.le K.zero k')
    (e : O.le (K.mul k (pr K (fun m => K.add (dt K m n) (τ m)) l)) (K.mul k' (pr K (fun m => dt K m n) l))) :
    O.le (K.mul k (K.mul (pr K (fun m => K.add (dt K (K.add m μ) n) (τ m)) l) (pr K (fun m => K.add (dt K (K.add m μ) n) (τ m)) l0)))
      (K.mul (K.mul k' (TwGroup.pw K (K.add K.one c) l0.length)) (K.mul (pr K (fun m => dt K (K.add m μ) n) l) (pr K (fun m => dt K (K.add m μ) n) l0))) := by
  have up : ∀ m, O.le K.zero m → O.le K.zero (dt K m n) ∧ O.le (dt K m n) (dt K (K.add m μ) n) ∧ O.le K.zero (τ m) := fun m hm =>
    ⟨dt_nn K O h1 m hm n, dt_up K O h1 m _ hm (of_cert K O _ _ _ μ0 (by lib_ring)) n, t0 m⟩
  have s := swp K O (fun m => dt K m n) (fun m => dt K (K.add m μ) n) τ h1 l (fun m hm => up m (hl m hm))
  have p := more K O (fun m => dt K m n) (fun m => dt K (K.add m μ) n) τ h1 l (fun m hm => up m (hl m hm)) hp k k' k0 e
  have z : O.le K.zero (pr K (fun m => dt K (K.add m μ) n) l0) ∧ O.le K.zero (pr K (fun m => K.add (dt K (K.add m μ) n) (τ m)) l0) ∧
      O.le (pr K (fun m => K.add (dt K (K.add m μ) n) (τ m)) l0) (K.mul (TwGroup.pw K (K.add K.one c) l0.length) (pr K (fun m => dt K (K.add m μ) n) l0)) :=
    TwGroup.few K O h1 (fun m => dt K (K.add m μ) n) τ c c0 t0 t4 l0 (fun m hm => by
      have g := O.le_trans _ _ _ (dt_low K O h1 μ μ0 n) (dt_up K O h1 μ (K.add m μ) μ0 (of_cert K O _ _ _ (hz m hm) (by lib_ring)) n)
      refine ⟨O.le_trans _ _ _ (up m (hz m hm)).1 (up m (hz m hm)).2.1, O.le_trans _ _ _ hc ?_⟩
      exact of_cert K O _ _ _ (O.mul_nonneg _ _ c0 (to_sub K O _ _ g)) (by lib_ring))
  obtain ⟨z1, z2, z3⟩ := z
  have q1 := O.mul_nonneg _ _ z2 (to_sub K O _ _ p)
  have q2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ k0' s.2.1) (to_sub K O _ _ z3)
  refine of_cert K O _ _ _ (nn_add K O _ _ q1 q2) ?_
  generalize pr K (fun m => dt K (K.add m μ) n) l = x1
  generalize pr K (fun m => dt K (K.add m μ) n) l0 = x2
  generalize pr K (fun m => K.add (dt K (K.add m μ) n) (τ m)) l = x3
  generalize pr K (fun m => K.add (dt K (K.add m μ) n) (τ m)) l0 = x4
  generalize TwGroup.pw K (K.add K.one c) l0.length = x5
  lib_ring
end

end MassUp
#print axioms MassUp.cs_up
#print axioms MassUp.dt_up
#print axioms MassUp.swp
#print axioms MassUp.more
#print axioms MassUp.zero
#print axioms MassUp.both
