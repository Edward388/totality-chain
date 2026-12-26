/-
  ym/GaussSum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 7): the loss of all Gaussian modes together is bounded
  with no dependence on the number of modes, when the modes come in shells as in a three-dimensional box.
    weier     (1 − Σ e) ∏ (1 + e) ≤ 1 for e ≥ 0
    sq_sum    Σ_{j=1}^{J+1} 1/j² + 1/(J+1) ≤ 2   (reciprocals are given as a sequence r with (j+1) r_j = 1)
    shell     if the shell j = 1, 2, … has at most 26 j² members, each with e ≤ c / j⁴, then Σ e ≤ 52 c, for any number of shells
    uni       **(1 − 52 c) ∏ dt(2T) ≤ (∏ dt(T))²** for the modes of ym/GaussLoss: the squared Gaussian loss is at most 1/(1 − 52 c)
  In Z³ the shell max|k_i| = j has 24 j² + 2 ≤ 26 j² points.  That the modes of the box have these masses is not proved here; the zero
  modes (flat directions) are excluded.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.GaussLoss
import ym.TorusComb

namespace GaussSum

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def sm {A : Type} (g : A → R) : List A → R
  | [] => K.zero
  | a :: l => K.add (g a) (sm g l)

theorem sm_app {A : Type} (g : A → R) (l' : List A) : ∀ l : List A, sm K g (l ++ l') = K.add (sm K g l) (sm K g l')
  | [] => by
    show sm K g l' = K.add K.zero (sm K g l')
    lib_ring
  | a :: l => by
    show K.add (g a) (sm K g (l ++ l')) = K.add (K.add (g a) (sm K g l)) (sm K g l')
    rw [sm_app g l' l]
    lib_ring

theorem sm_nn {A : Type} (g : A → R) : ∀ l : List A, (∀ a, a ∈ l → O.le K.zero (g a)) → O.le K.zero (sm K g l)
  | [], _ => O.le_refl _
  | a :: l, h => nn_add K O _ _ (h a (List.Mem.head _)) (sm_nn g l (fun b hb => h b (List.Mem.tail _ hb)))

/-- **a product against a sum** -/
theorem weier {A : Type} (h1 : O.le K.zero K.one) (g : A → R) : ∀ l : List A, (∀ a, a ∈ l → O.le K.zero (g a)) →
    O.le (K.mul (pr K (fun a => K.add K.one (g a)) l) (K.add K.one (K.neg (sm K g l)))) K.one
  | [], _ => of_cert K O _ _ _ (O.le_refl K.zero) (by
    show K.add K.one (K.neg (K.mul K.one (K.add K.one (K.neg K.zero)))) = K.zero
    lib_ring)
  | a :: l, h => by
    have h' : ∀ b, b ∈ l → O.le K.zero (g b) := fun b hb => h b (List.Mem.tail _ hb)
    have i := to_sub K O _ _ (weier h1 g l h')
    have e := h a (List.Mem.head _)
    have s := sm_nn K O g l h'
    have p := pr_nn K O h1 (fun a => K.add K.one (g a)) l (fun b hb => nn_add K O _ _ h1 (h' b hb))
    show O.le (K.mul (K.mul (K.add K.one (g a)) (pr K (fun a => K.add K.one (g a)) l)) (K.add K.one (K.neg (K.add (g a) (sm K g l))))) K.one
    generalize pr K (fun a => K.add K.one (g a)) l = P at i p ⊢
    generalize sm K g l = S at i s ⊢
    generalize g a = x at e ⊢
    exact of_cert K O _ _ _ (nn_add K O _ _ i (O.mul_nonneg _ _ p (O.mul_nonneg _ _ e (nn_add K O _ _ s e)))) (by lib_ring)

theorem sm_le {A : Type} (g : A → R) (b : R) : ∀ l : List A, (∀ a, a ∈ l → O.le (g a) b) → O.le (sm K g l) (K.mul (cN K l.length) b)
  | [], _ => of_cert K O _ _ _ (O.le_refl K.zero) (by
    show K.add (K.mul K.zero b) (K.neg K.zero) = K.zero
    lib_ring)
  | a :: l, h => of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (h a (List.Mem.head _))) (to_sub K O _ _ (sm_le g b l (fun c hc => h c (List.Mem.tail _ hc))))) (by
    show K.add (K.mul (K.add K.one (cN K l.length)) b) (K.neg (K.add (g a) (sm K g l))) = _
    lib_ring)

/-! ## the sum over the shells -/

section
variable (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j))

def sq : Nat → R
  | 0 => K.zero
  | J + 1 => K.add (K.mul (r J) (r J)) (sq J)

include hr r0 in
theorem sq_sum : ∀ J, O.le (K.add (sq K r (J + 1)) (r J)) (tw K)
  | 0 => by
    have a : r 0 = K.one := by
      have h := hr 0
      rw [show cN K (0 + 1) = K.one from SU2CharExp.cN_one K, K.one_mul] at h
      exact h
    refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
    show K.add (tw K) (K.neg (K.add (K.add (K.mul (r 0) (r 0)) K.zero) (r 0))) = K.zero
    rw [a]
    unfold tw
    lib_ring
  | J + 1 => by
    have i := to_sub K O _ _ (sq_sum J)
    -- 1/(j+1) − 1/(j+2) = 1/((j+1)(j+2)) ≥ 1/(j+2)²
    have a := hr J
    have b : K.mul (K.add K.one (cN K (J + 1))) (r (J + 1)) = K.one := hr (J + 1)
    have d : K.add (r J) (K.neg (r (J + 1))) = K.mul (r J) (r (J + 1)) := by
      have s : K.add (r J) (K.neg (r (J + 1))) = K.add (K.add (K.mul (r J) (K.mul (K.add K.one (cN K (J + 1))) (r (J + 1)))) (K.neg (K.mul (K.mul (cN K (J + 1)) (r J)) (r (J + 1)))))
          (K.add (K.mul (r J) (K.add K.one (K.neg (K.mul (K.add K.one (cN K (J + 1))) (r (J + 1)))))) (K.mul (r (J + 1)) (K.add (K.mul (cN K (J + 1)) (r J)) (K.neg K.one)))) := by
        generalize cN K (J + 1) = n
        generalize r J = x
        generalize r (J + 1) = y
        lib_ring
      rw [s, a, b]
      have t : K.add (K.mul (r J) K.one) (K.neg (K.mul K.one (r (J + 1)))) = K.mul (r J) (r (J + 1)) := by
        have q : K.mul (r J) (r (J + 1)) = K.add (K.mul (r J) (K.mul (K.add K.one (cN K (J + 1))) (r (J + 1)))) (K.neg (K.mul (K.mul (cN K (J + 1)) (r J)) (r (J + 1)))) := by
          generalize cN K (J + 1) = n
          generalize r J = x
          generalize r (J + 1) = y
          lib_ring
        rw [q, a, b]
      rw [← t]
      generalize r J = x
      generalize r (J + 1) = y
      lib_ring
    -- r J − r (J+1) = r J r (J+1) ≥ 0, so r J r (J+1) ≥ r (J+1)²
    have e : O.le K.zero (K.mul (r (J + 1)) (K.mul (r J) (r (J + 1)))) := O.mul_nonneg _ _ (r0 _) (O.mul_nonneg _ _ (r0 _) (r0 _))
    have w : K.add (r J) (K.neg (r (J + 1))) = K.mul (r (J + 1)) (r J) := d.trans (K.mul_comm _ _)
    have v : ∀ x y : R, K.add (K.mul y x) (K.neg (K.mul y y)) = K.mul y (K.add x (K.neg y)) := fun x y => by lib_ring
    have z : K.add (K.add (r J) (K.neg (r (J + 1)))) (K.neg (K.mul (r (J + 1)) (r (J + 1)))) = K.mul (r (J + 1)) (K.mul (r J) (r (J + 1))) :=
      (congrArg (fun t => K.add t (K.neg (K.mul (r (J + 1)) (r (J + 1))))) w).trans ((v (r J) (r (J + 1))).trans (congrArg (K.mul (r (J + 1))) d))
    rw [← z] at e
    show O.le (K.add (K.add (K.mul (r (J + 1)) (r (J + 1))) (sq K r (J + 1))) (r (J + 1))) (tw K)
    refine of_cert K O _ _ _ (nn_add K O _ _ i e) ?_
    generalize sq K r (J + 1) = s
    generalize r J = x
    generalize r (J + 1) = y
    generalize tw K = t
    lib_ring

/-- all shells up to J -/
def flat {A : Type} (f : Nat → List A) : Nat → List A
  | 0 => []
  | J + 1 => f J ++ flat f J

theorem mem_flat {A : Type} (f : Nat → List A) (P : A → Prop) (h : ∀ j a, a ∈ f j → P a) : ∀ J a, a ∈ flat f J → P a
  | 0, _, m => nomatch m
  | J + 1, a, m => by
    cases TorusComb.mem_ap a (flat f J) (f J) m with
    | inl x => exact h J a x
    | inr x => exact mem_flat f P h J a x

include hr r0 in
/-- **the sum over any number of shells** -/
theorem shell {A : Type} (h1 : O.le K.zero K.one) (g : A → R) (c : R) (c0 : O.le K.zero c) (f : Nat → List A) (hn : ∀ j, (f j).length ≤ 26 * ((j + 1) * (j + 1)))
    (hf : ∀ j a, a ∈ f j → O.le (g a) (K.mul c (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j))))) (J : Nat) : O.le (sm K g (flat f J)) (K.mul (cN K 52) c) := by
  have one : ∀ j, O.le (sm K g (f j)) (K.mul (K.mul (cN K 26) c) (K.mul (r j) (r j))) := fun j => by
    have a := sm_le K O g _ (f j) (hf j)
    have q := O.mul_nonneg _ _ (r0 j) (r0 j)
    have m := O.mul_nonneg _ _ (to_sub K O _ _ (SU2CharExp.cN_mono K O h1 _ _ (hn j))) (O.mul_nonneg _ _ c0 (O.mul_nonneg _ _ q q))
    refine O.le_trans _ _ _ a (of_cert K O _ _ _ m ?_)
    have e : K.mul (K.mul (cN K 26) c) (K.mul (r j) (r j)) = K.mul (cN K (26 * ((j + 1) * (j + 1)))) (K.mul c (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j)))) := by
      rw [SU2CharExp.cN_mul K 26, SU2CharExp.cN_mul K (j + 1)]
      have s : K.mul (K.mul (cN K 26) (K.mul (cN K (j + 1)) (cN K (j + 1)))) (K.mul c (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j)))) =
          K.mul (K.mul (cN K 26) c) (K.mul (K.mul (K.mul (cN K (j + 1)) (r j)) (K.mul (cN K (j + 1)) (r j))) (K.mul (r j) (r j))) := by
        generalize cN K 26 = w
        generalize cN K (j + 1) = n
        generalize r j = x
        lib_ring
      rw [s, hr j]
      generalize cN K 26 = w
      generalize r j = x
      lib_ring
    rw [e]
    generalize cN K (26 * ((j + 1) * (j + 1))) = u
    generalize cN K (f j).length = v
    generalize K.mul c (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j))) = w
    lib_ring
  have all : ∀ J, O.le (sm K g (flat f J)) (K.mul (K.mul (cN K 26) c) (sq K r J)) := fun J => by
    induction J with
    | zero => exact of_cert K O _ _ _ (O.le_refl K.zero) (by
        show K.add (K.mul (K.mul (cN K 26) c) K.zero) (K.neg K.zero) = K.zero
        generalize cN K 26 = w
        lib_ring)
    | succ J ih =>
      show O.le (sm K g (f J ++ flat f J)) (K.mul (K.mul (cN K 26) c) (K.add (K.mul (r J) (r J)) (sq K r J)))
      rw [sm_app]
      refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (one J)) (to_sub K O _ _ ih)) ?_
      generalize K.mul (cN K 26) c = w
      generalize K.mul (r J) (r J) = x
      generalize sq K r J = y
      generalize sm K g (f J) = u
      generalize sm K g (flat f J) = v
      lib_ring
  have two : O.le (sq K r J) (tw K) := by
    cases J with
    | zero => exact nn_add K O _ _ h1 h1
    | succ J =>
      refine O.le_trans _ _ _ (of_cert K O _ _ _ (r0 J) ?_) (sq_sum K O r hr r0 J)
      generalize sq K r (J + 1) = x
      generalize r J = y
      lib_ring
  have w0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 26) c0) (to_sub K O _ _ two)
  refine O.le_trans _ _ _ (all J) (of_cert K O _ _ _ w0 ?_)
  rw [show (52 : Nat) = 26 + 26 from rfl, SU2Char.cN_add K 26 26]
  generalize cN K 26 = w
  generalize sq K r J = x
  unfold tw
  lib_ring

include hr r0 in
/-- **the loss of all modes, with no dependence on their number** -/
theorem uni (h1 : O.le K.zero K.one) (T : Nat) (c : R) (c0 : O.le K.zero c) (c1 : O.le (K.mul (cN K 52) c) K.one) (f : Nat → List (R × R))
    (hn : ∀ j, (f j).length ≤ 26 * ((j + 1) * (j + 1))) (hm : ∀ j a, a ∈ f j → O.le K.zero a.1 ∧ O.le K.zero a.2 ∧ O.le (fo K) (K.mul a.2 (dt K a.1 T)))
    (hf : ∀ j a, a ∈ f j → O.le a.2 (K.mul c (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j))))) (J : Nat) :
    O.le (K.mul (K.add K.one (K.neg (K.mul (cN K 52) c))) (pr K (fun a : R × R => dt K a.1 (T + T)) (flat f J)))
      (K.mul (pr K (fun a : R × R => dt K a.1 T) (flat f J)) (pr K (fun a : R × R => dt K a.1 T) (flat f J))) := by
  have hp := mem_flat f (fun a : R × R => O.le K.zero a.1 ∧ O.le K.zero a.2 ∧ O.le (fo K) (K.mul a.2 (dt K a.1 T))) hm J
  have m := to_sub K O _ _ (many K O h1 T (flat f J) (fun a ha => ⟨(hp a ha).1, (hp a ha).2.2⟩))
  have w := to_sub K O _ _ (weier K O h1 (fun a : R × R => a.2) (flat f J) (fun a ha => (hp a ha).2.1))
  have s := to_sub K O _ _ (shell K O r hr r0 h1 (fun a : R × R => a.2) c c0 f hn hf J)
  have z := pr_nn K O h1 (fun a : R × R => K.add K.one a.2) (flat f J) (fun a ha => nn_add K O _ _ h1 (hp a ha).2.1)
  have y := pr_nn K O h1 (fun a : R × R => dt K a.1 T) (flat f J) (fun a ha => dt_nn K O h1 a.1 (hp a ha).1 T)
  have q := to_sub K O _ _ c1
  generalize pr K (fun a : R × R => dt K a.1 (T + T)) (flat f J) = X at m ⊢
  generalize pr K (fun a : R × R => dt K a.1 T) (flat f J) = Y at m y ⊢
  generalize pr K (fun a : R × R => K.add K.one a.2) (flat f J) = Z at m w z
  generalize sm K (fun a : R × R => a.2) (flat f J) = S at w s
  generalize K.mul (cN K 52) c = t at s q ⊢
  have yy := O.mul_nonneg _ _ y y
  exact of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ yy w) (O.mul_nonneg _ _ (O.mul_nonneg _ _ yy z) s)) (O.mul_nonneg _ _ q m)) (by lib_ring)

end

end GaussSum

#print axioms GaussSum.weier
#print axioms GaussSum.sq_sum
#print axioms GaussSum.shell
#print axioms GaussSum.uni
