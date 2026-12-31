/-
  ym/TwistDet — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 2): the Gaussian determinant with a constant
  holonomy in one direction against the one without, uniformly in the size of the box.
  For a mode of mass m of the three other directions the chain of n sites has the determinant dt m n (ym/GaussLoss); if the field is multiplied
  by a phase of angle θ round the chain it is dt m n + τ with τ = 2 − 2 cos θ, a number between 0 and 4.  (These two formulas are the usual ones;
  they are not proved here: the statements are on the numbers dt m n + τ.)
    can      a factor ≥ 1 can be cancelled, without division
    pr_one   all dt m n ≥ 1 for the nonzero modes of the box when the chain has at least the length of its sides
    ratio    **∏ dt(m) ≤ ∏ (dt(m) + τ_m) and 3 ∏ (dt(m) + τ_m) ≤ 16 ∏ dt(m)** over all (2h)³ − 1 nonzero modes, for all 0 ≤ τ_m ≤ 4, every h and every
             chain of n = 2T ≥ 4h sites
  The reason: dt m n + τ ≤ dt m n + 4 = dt m (2n) / dt m n, so the ratio is at most the Gaussian loss of ym/BoxModes.  The zero mode is excluded; a
  holonomy in one of the three transverse directions changes the masses and is not treated here.
  Over every ordered commutative ring, no division.  Lean 4 core only, no axioms.
-/
import ym.BoxModes

namespace TwistDet

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass BoxModes
open SU2Char (cN cN_add)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **a factor which is at least 1** -/
theorem can (D x y : R) (h : O.le K.one D) (e : O.le (K.mul D x) (K.mul D y)) : O.le x y := by
  cases O.le_total x y with
  | inl g => exact g
  | inr g => exact of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ h) (to_sub K O _ _ g)) (to_sub K O _ _ e)) (by lib_ring)

/-- products of terms in order -/
theorem pr_le {A : Type} (h1 : O.le K.zero K.one) (f g : A → R) : ∀ l : List A, (∀ a, a ∈ l → O.le K.zero (f a) ∧ O.le (f a) (g a)) → O.le (pr K f l) (pr K g l)
  | [], _ => O.le_refl _
  | a :: l, h => by
    obtain ⟨f0, fg⟩ := h a (List.Mem.head _)
    have i := pr_le h1 f g l (fun b hb => h b (List.Mem.tail _ hb))
    have p := pr_nn K O h1 g l (fun b hb => O.le_trans _ _ _ (h b (List.Mem.tail _ hb)).1 (h b (List.Mem.tail _ hb)).2)
    show O.le (K.mul (f a) (pr K f l)) (K.mul (g a) (pr K g l))
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ f0 (to_sub K O _ _ i)) (O.mul_nonneg _ _ p (to_sub K O _ _ fg))) ?_
    generalize pr K f l = x
    generalize pr K g l = y
    lib_ring

/-- a product of terms ≥ 1 -/
theorem pr_ge {A : Type} (h1 : O.le K.zero K.one) (f : A → R) (l : List A) (h : ∀ a, a ∈ l → O.le K.one (f a)) : O.le K.one (pr K f l) := by
  have e : ∀ l : List A, pr K (fun _ => K.one) l = K.one := fun l => by
    induction l with
    | nil => rfl
    | cons a l i =>
      show K.mul K.one (pr K (fun _ => K.one) l) = K.one
      rw [i, K.one_mul]
  have r := pr_le K O h1 (fun _ => K.one) f l (fun a ha => ⟨h1, h a ha⟩)
  rw [e] at r
  exact r

/-- a nonzero mode of the box on a long chain -/
theorem dt_one (h1 : O.le K.zero K.one) (h j : Nat) (m : R) (l : Lg K O h j m) (n i : Nat) (e : n = h + i) : O.le K.one (dt K m n) := by
  obtain ⟨m0, l⟩ := l
  have ch := SU2CharExp.cN_nn K O h1 h
  have ci := SU2CharExp.cN_nn K O h1 i
  have cj := SU2CharExp.cN_nn K O h1 j
  have a := O.mul_nonneg _ _ (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ ch ci) (O.mul_nonneg _ _ ch ci)) (O.mul_nonneg _ _ ci ci)) m0
  have b := nn_add K O _ _ (nn_add K O _ _ cj cj) (O.mul_nonneg _ _ cj cj)
  have b2 := nn_add K O _ _ b b
  have b4 := nn_add K O _ _ b2 b2
  have o3 := nn_add K O _ _ h1 (nn_add K O _ _ h1 h1)
  refine O.le_trans _ _ _ ?_ (dt_low K O h1 m m0 n)
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ a (to_sub K O _ _ l)) (nn_add K O _ _ b4 o3)) ?_
  have es : cN K (j + 1) = K.add K.one (cN K j) := rfl
  rw [e, cN_add, es]
  unfold fo tw
  generalize cN K h = x
  generalize cN K i = y
  generalize cN K j = z
  lib_ring

section
variable (p : R) (s : Nat → R) (s0 : s 0 = K.zero) (hs : ∀ k, s (k + 2) = K.add (K.mul p (s (k + 1))) (K.neg (s k)))
variable (hp : O.le p (tw K)) (h : Nat) (sn : ∀ k, k ≤ h → O.le K.zero (s k))

include s0 hs hp sn in
/-- **every nonzero mode** -/
theorem pr_one (h1 : O.le K.zero K.one) (top : s h = tw K) (n i : Nat) (e : n = h + i) (m : R) (hm : m ∈ flat (sh h (ms K s)) h) : O.le K.zero m ∧ O.le K.one (dt K m n) := by
  rw [← shc_flat h (ms K s) h (Nat.le_refl h)] at hm
  exact mem_flat (shc h (ms K s)) (fun m => O.le K.zero m ∧ O.le K.one (dt K m n)) (fun j a ha => by
    have l := shc_lg K O p s s0 hs hp h sn h1 top j a ha
    exact ⟨l.1, dt_one K O h1 h j a l n i e⟩) h m hm

include s0 hs hp sn in
/-- **the determinants with and without the holonomy** -/
theorem ratio (h1 : O.le K.zero K.one) (top : s h = tw K) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (q : R)
    (hq : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q = K.one) (q0 : O.le K.zero q) (T : Nat) (hT : h + h ≤ T) (τ : R → R) (t0 : ∀ m, O.le K.zero (τ m)) (t4 : ∀ m, O.le (τ m) (fo K)) :
    O.le (pr K (fun m => dt K m (T + T)) (flat (sh h (ms K s)) h)) (pr K (fun m => K.add (dt K m (T + T)) (τ m)) (flat (sh h (ms K s)) h)) ∧
    O.le (K.mul (cN K 3) (pr K (fun m => K.add (dt K m (T + T)) (τ m)) (flat (sh h (ms K s)) h))) (K.mul (cN K 16) (pr K (fun m => dt K m (T + T)) (flat (sh h (ms K s)) h))) := by
  obtain ⟨i, ei⟩ := exi h T (Nat.le_trans (Nat.le_add_right h h) hT)
  have M := pr_one K O p s s0 hs hp h sn h1 top (T + T) (i + T) (by rw [← ei, Nat.add_assoc])
  have D0 : ∀ m, m ∈ flat (sh h (ms K s)) h → O.le K.zero (dt K m (T + T)) := fun m hm => O.le_trans _ _ _ h1 (M m hm).2
  refine ⟨pr_le K O h1 _ _ _ (fun m hm => ⟨D0 m hm, of_cert K O _ _ _ (t0 m) (by
    generalize dt K m (T + T) = x
    generalize τ m = y
    lib_ring)⟩), ?_⟩
  have D1 := pr_ge K O h1 (fun m => dt K m (T + T)) (flat (sh h (ms K s)) h) (fun m hm => (M m hm).2)
  have L := loss K O p s s0 hs hp h sn h1 top r hr r0 q hq q0 T hT
  -- the product of the two determinants against the doubled chain
  have P := pr_le K O h1 (fun m => K.mul (dt K m (T + T)) (K.add (dt K m (T + T)) (τ m))) (fun m => dt K m (T + T + (T + T))) (flat (sh h (ms K s)) h) (fun m hm => by
    have d := D0 m hm
    refine ⟨O.mul_nonneg _ _ d (nn_add K O _ _ d (t0 m)), ?_⟩
    show O.le (K.mul (dt K m (T + T)) (K.add (dt K m (T + T)) (τ m))) (dt K m (T + T + (T + T)))
    rw [dt_dbl K m (T + T)]
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ d (to_sub K O _ _ (t4 m))) ?_
    generalize dt K m (T + T) = x
    generalize τ m = y
    lib_ring)
  rw [pr_mul K (fun m => dt K m (T + T)) (fun m => K.add (dt K m (T + T)) (τ m)) (fun m => K.mul (dt K m (T + T)) (K.add (dt K m (T + T)) (τ m))) (fun _ => rfl)] at P
  have c3 := SU2CharExp.cN_nn K O h1 3
  have P3 := O.mul_nonneg _ _ c3 (to_sub K O _ _ P)
  refine can K O _ _ _ D1 (of_cert K O _ _ _ (nn_add K O _ _ P3 (to_sub K O _ _ L)) ?_)
  generalize pr K (fun m => dt K m (T + T)) (flat (sh h (ms K s)) h) = x
  generalize pr K (fun m => K.add (dt K m (T + T)) (τ m)) (flat (sh h (ms K s)) h) = y
  generalize pr K (fun m => dt K m (T + T + (T + T))) (flat (sh h (ms K s)) h) = z
  generalize cN K 3 = a
  generalize cN K 16 = b
  lib_ring
end

end TwistDet
#print axioms TwistDet.can
#print axioms TwistDet.pr_le
#print axioms TwistDet.pr_ge
#print axioms TwistDet.dt_one
#print axioms TwistDet.pr_one
#print axioms TwistDet.ratio
