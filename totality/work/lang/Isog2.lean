/-
  lang/Isog2 — T48, cycle 599: **2-isogenous curves have the same point count**: for p = 2m + 3 prime, a, b ∈ 𝔽_p, b ≠ 0,
    Σ_x χ(x(x² + ax + b)) = Σ_x χ(x(x² − 2ax + a² − 4b))
  (y² = x(x² + ax + b) and its 2-isogenous curve). Proof: for x ≠ 0, χ(x(x² + ax + b)) = χ(u + a), u = x + b/x;
  #{x : x + b/x = u} = [u = 0] + 1 + χ(u² − 4b) (completing the square, SqCount); Σχ(u + a) = 0; then u ↦ u + a.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.SqCount

namespace SqCount

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)

theorem complL : Complete LibInt.intR (ConicSum.L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR

/-- Σ_x F(x + c) = Σ_x F(x). -/
theorem shift_sum (F : Zp (2 * m + 1 + 1) → Int) (c : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun x => F ((K m).add x c)) (L m) = sumK LibInt.intR F (L m) :=
  reindex LibInt.intR _ (complL m) (fun x => (K m).add x c) (fun x => (K m).add x ((K m).neg c))
    (fun x => by show (K m).add ((K m).add x c) ((K m).neg c) = x; lib_ring) (fun y => by show (K m).add ((K m).add y ((K m).neg c)) c = y; lib_ring) F

include hpr in
/-- Σ_x F(2x + c) = Σ_x F(x) (2 is a unit). -/
theorem lin_sum (F : Zp (2 * m + 1 + 1) → Int) (c : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun x => F ((K m).add ((K m).mul ((K m).add (K m).one (K m).one) x) c)) (L m) = sumK LibInt.intR F (L m) := by
  have h2 : (K m).add (K m).one (K m).one ≠ (K m).zero := GaussSplit.two_ne_zero (2 * m)
  have hi := iv_mul_self m hpr _ h2
  exact reindex LibInt.intR _ (complL m) (fun x => (K m).add ((K m).mul ((K m).add (K m).one (K m).one) x) c)
    (fun y => (K m).mul (iv m ((K m).add (K m).one (K m).one)) ((K m).add y ((K m).neg c)))
    (fun x => by
      show (K m).mul (iv m ((K m).add (K m).one (K m).one)) ((K m).add ((K m).add ((K m).mul ((K m).add (K m).one (K m).one) x) c) ((K m).neg c)) = x
      calc _ = (K m).mul ((K m).mul (iv m ((K m).add (K m).one (K m).one)) ((K m).add (K m).one (K m).one)) x := by lib_ring
        _ = x := by rw [hi]; lib_ring)
    (fun y => by
      show (K m).add ((K m).mul ((K m).add (K m).one (K m).one) ((K m).mul (iv m ((K m).add (K m).one (K m).one)) ((K m).add y ((K m).neg c)))) c = y
      calc _ = (K m).add ((K m).mul ((K m).mul (iv m ((K m).add (K m).one (K m).one)) ((K m).add (K m).one (K m).one)) ((K m).add y ((K m).neg c))) c := by lib_ring
        _ = y := by rw [hi]; lib_ring) F

include hpr in
/-- #{x : x² − ux + b = 0} = 1 + χ(u² − 4b). -/
theorem quad_count (u b : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun x => delta LibInt.intR ((K m).add ((K m).add ((K m).mul x x) ((K m).neg ((K m).mul u x))) b) (K m).zero) (L m) =
      1 + chi m ((K m).add ((K m).mul u u) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b))) := by
  have h2 : (K m).add (K m).one (K m).one ≠ (K m).zero := GaussSplit.two_ne_zero (2 * m)
  have h4 : (K m).mul ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one) ≠ (K m).zero := fun e => by
    cases nozd (2 * m + 1) hpr _ _ e with
    | inl h => exact h2 h
    | inr h => exact h2 h
  -- 4(x² − ux + b) = (2x − u)² − (u² − 4b)
  have hpt : ∀ x, delta LibInt.intR ((K m).add ((K m).add ((K m).mul x x) ((K m).neg ((K m).mul u x))) b) (K m).zero =
      delta LibInt.intR ((K m).mul ((K m).add ((K m).mul ((K m).add (K m).one (K m).one) x) ((K m).neg u)) ((K m).add ((K m).mul ((K m).add (K m).one (K m).one) x) ((K m).neg u)))
        ((K m).add ((K m).mul u u) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b))) := fun x => by
    have key : (K m).mul ((K m).add ((K m).mul ((K m).add (K m).one (K m).one) x) ((K m).neg u)) ((K m).add ((K m).mul ((K m).add (K m).one (K m).one) x) ((K m).neg u)) =
        (K m).add ((K m).mul ((K m).mul ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) ((K m).add ((K m).add ((K m).mul x x) ((K m).neg ((K m).mul u x))) b))
          ((K m).add ((K m).mul u u) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b))) := by lib_ring
    rw [key]
    generalize (K m).add ((K m).add ((K m).mul x x) ((K m).neg ((K m).mul u x))) b = Fx
    generalize (K m).add ((K m).mul u u) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b)) = D
    generalize (K m).mul ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one) = four at h4 ⊢
    unfold delta
    by_cases hq : Fx = (K m).zero
    · rw [ite_pos' _ _ hq, ite_pos' _ _ (by rw [hq]; lib_ring)]
    · rw [ite_neg' _ _ hq, ite_neg' _ _ (fun e => by
        have e' : (K m).mul four Fx = (K m).zero := by
          calc (K m).mul four Fx = (K m).add ((K m).add ((K m).mul four Fx) D) ((K m).neg D) := by lib_ring
            _ = (K m).add D ((K m).neg D) := by rw [e]
            _ = _ := by lib_ring
        cases nozd (2 * m + 1) hpr _ _ e' with
        | inl h => exact h4 h
        | inr h => exact hq h)]
  rw [sumK_ext _ _ _ hpt]
  rw [lin_sum m hpr (fun t => delta LibInt.intR ((K m).mul t t) ((K m).add ((K m).mul u u) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b)))) ((K m).neg u)]
  exact sq_count m hpr _

theorem dpos {G : Type} [DecidableEq G] (y z : G) (h : y = z) : delta LibInt.intR y z = 1 := by unfold delta; rw [ite_pos' _ _ h]; rfl
theorem dneg {G : Type} [DecidableEq G] (y z : G) (h : ¬ y = z) : delta LibInt.intR y z = 0 := by unfold delta; rw [ite_neg' _ _ h]; rfl

def uu (b x : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := (K m).add x ((K m).mul b (iv m x))

theorem uu_zero (b : Zp (2 * m + 1 + 1)) : uu m b (K m).zero = (K m).zero := by
  show (K m).add (K m).zero ((K m).mul b (iv m (K m).zero)) = _; rw [iv_zero]; lib_ring

theorem hsub (f g : Zp (2 * m + 1 + 1) → Int) :
    sumK LibInt.intR (fun x => f x - g x) (L m) = sumK LibInt.intR f (L m) - sumK LibInt.intR g (L m) := by
  have h1 := sumK_add LibInt.intR f (fun x => LibInt.intR.neg (g x)) (L m)
  rw [CMInert.sum_neg_fun LibInt.intR g] at h1
  exact h1.trans (by show _ + -_ = _; lib_int)

include hpr in
/-- **2-isogeny**: Σχ(x(x² + ax + b)) = Σχ(x(x² − 2ax + a² − 4b)) for b ≠ 0. -/
theorem isog2 (a b : Zp (2 * m + 1 + 1)) (hb : b ≠ (K m).zero) :
    sumK LibInt.intR (fun x => chi m ((K m).mul x ((K m).add ((K m).add ((K m).mul x x) ((K m).mul a x)) b))) (L m) =
    sumK LibInt.intR (fun x => chi m ((K m).mul x ((K m).add ((K m).add ((K m).mul x x) ((K m).neg ((K m).mul ((K m).add (K m).one (K m).one) ((K m).mul a x))))
      ((K m).add ((K m).mul a a) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b)))))) (L m) := by
  have hc := complL m
  have p1 : ∀ x, chi m ((K m).mul x ((K m).add ((K m).add ((K m).mul x x) ((K m).mul a x)) b)) =
      chi m ((K m).add (uu m b x) a) - delta LibInt.intR x (K m).zero * chi m a := fun x => by
    by_cases hx : x = (K m).zero
    · rw [hx, uu_zero, dpos _ _ rfl,
        show (K m).mul (K m).zero ((K m).add ((K m).add ((K m).mul (K m).zero (K m).zero) ((K m).mul a (K m).zero)) b) = (K m).zero by lib_ring,
        show (K m).add (K m).zero a = a by lib_ring, chi_zero]
      lib_int
    · have hi := iv_mul_self m hpr x hx
      have e : (K m).mul x ((K m).add ((K m).add ((K m).mul x x) ((K m).mul a x)) b) = (K m).mul ((K m).mul x x) ((K m).add (uu m b x) a) := by
        show _ = (K m).mul ((K m).mul x x) ((K m).add ((K m).add x ((K m).mul b (iv m x))) a)
        calc _ = (K m).add ((K m).mul ((K m).mul x x) ((K m).add x a)) ((K m).mul (K m).one ((K m).mul b x)) := by lib_ring
          _ = (K m).add ((K m).mul ((K m).mul x x) ((K m).add x a)) ((K m).mul ((K m).mul (iv m x) x) ((K m).mul b x)) := by rw [hi]
          _ = _ := by lib_ring
      rw [e, chi_mul m hpr, chi_sq m hpr x hx, dneg _ _ hx]; lib_int
  have p3 : ∀ v x, delta LibInt.intR v (uu m b x) = delta LibInt.intR x (K m).zero * delta LibInt.intR v (K m).zero +
      delta LibInt.intR ((K m).add ((K m).add ((K m).mul x x) ((K m).neg ((K m).mul v x))) b) (K m).zero := fun v x => by
    by_cases hx : x = (K m).zero
    · rw [hx, uu_zero, dpos _ _ rfl, show (K m).add ((K m).add ((K m).mul (K m).zero (K m).zero) ((K m).neg ((K m).mul v (K m).zero))) b = b by lib_ring,
        dneg _ _ hb]
      lib_int
    · have hi := iv_mul_self m hpr x hx
      have key : (K m).add ((K m).add ((K m).mul x x) ((K m).neg ((K m).mul v x))) b = (K m).mul x ((K m).add (uu m b x) ((K m).neg v)) := by
        show _ = (K m).mul x ((K m).add ((K m).add x ((K m).mul b (iv m x))) ((K m).neg v))
        calc _ = (K m).add ((K m).add ((K m).mul x x) ((K m).neg ((K m).mul v x))) ((K m).mul (K m).one b) := by lib_ring
          _ = (K m).add ((K m).add ((K m).mul x x) ((K m).neg ((K m).mul v x))) ((K m).mul ((K m).mul (iv m x) x) b) := by rw [hi]
          _ = _ := by lib_ring
      rw [key, dneg _ _ hx]
      by_cases hv : v = uu m b x
      · rw [dpos _ _ hv, dpos _ _ (show (K m).mul x ((K m).add (uu m b x) ((K m).neg v)) = (K m).zero by rw [hv]; lib_ring)]; lib_int
      · rw [dneg _ _ hv, dneg ((K m).mul x ((K m).add (uu m b x) ((K m).neg v))) (K m).zero (fun e => by
          cases nozd (2 * m + 1) hpr _ _ e with
          | inl h => exact hx h
          | inr h =>
            apply hv
            calc v = (K m).add (uu m b x) ((K m).neg ((K m).add (uu m b x) ((K m).neg v))) := by lib_ring
              _ = (K m).add (uu m b x) ((K m).neg (K m).zero) := by rw [h]
              _ = _ := by lib_ring)]
        lib_int
  have hA : sumK LibInt.intR (fun x => delta LibInt.intR x (K m).zero * chi m a) (L m) = chi m a := by
    have h := delta_sum LibInt.intR (fun _ => chi m a) (K m).zero (L m)
    rw [hc] at h
    exact h.trans (by show 1 * chi m a = chi m a; lib_int)
  have hT : sumK LibInt.intR (fun x => chi m ((K m).add (uu m b x) a)) (L m) =
      sumK LibInt.intR (fun v => sumK LibInt.intR (fun x => delta LibInt.intR v (uu m b x)) (L m) * chi m ((K m).add v a)) (L m) := by
    have e1 : ∀ x, chi m ((K m).add (uu m b x) a) = sumK LibInt.intR (fun v => delta LibInt.intR v (uu m b x) * chi m ((K m).add v a)) (L m) := fun x => by
      have h := delta_sum LibInt.intR (fun v => chi m ((K m).add v a)) (uu m b x) (L m)
      rw [hc] at h
      exact (h.trans (by show 1 * chi m ((K m).add (uu m b x) a) = chi m ((K m).add (uu m b x) a); lib_int)).symm
    rw [sumK_ext _ _ _ e1, sumK_swap]
    exact sumK_ext _ _ _ (fun v => (sumK_mul LibInt.intR _ _ _).symm) _
  have hN : ∀ v, sumK LibInt.intR (fun x => delta LibInt.intR v (uu m b x)) (L m) = delta LibInt.intR v (K m).zero + (1 + chi m ((K m).add ((K m).mul v v) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b)))) := fun v => by
    rw [sumK_ext _ _ _ (p3 v)]
    show sumK LibInt.intR (fun x => LibInt.intR.add (LibInt.intR.mul (delta LibInt.intR x (K m).zero) (delta LibInt.intR v (K m).zero))
      (delta LibInt.intR ((K m).add ((K m).add ((K m).mul x x) ((K m).neg ((K m).mul v x))) b) (K m).zero)) (L m) = _
    rw [sumK_add, ← sumK_mul, hc, quad_count m hpr v b]
    show 1 * delta LibInt.intR v (K m).zero + _ = _; lib_int
  have hS0 : sumK LibInt.intR (fun v => chi m ((K m).add v a)) (L m) = 0 := by
    rw [shift_sum m (chi m) a]; exact chi_sum m hpr
  have hDa : sumK LibInt.intR (fun v => delta LibInt.intR v (K m).zero * chi m ((K m).add v a)) (L m) = chi m a := by
    have h := delta_sum LibInt.intR (fun v => chi m ((K m).add v a)) (K m).zero (L m)
    rw [hc] at h
    exact h.trans (by rw [show (K m).add (K m).zero a = a by lib_ring]; show 1 * chi m a = chi m a; lib_int)
  have e2 : ∀ v, sumK LibInt.intR (fun x => delta LibInt.intR v (uu m b x)) (L m) * chi m ((K m).add v a) =
      LibInt.intR.add (LibInt.intR.add (delta LibInt.intR v (K m).zero * chi m ((K m).add v a)) (chi m ((K m).add v a)))
        (chi m ((K m).mul ((K m).add v a) ((K m).add ((K m).mul v v) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b))))) := fun v => by
    rw [hN v, chi_mul m hpr]
    generalize delta LibInt.intR v (K m).zero = d
    generalize chi m ((K m).add ((K m).mul v v) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b))) = c1
    generalize chi m ((K m).add v a) = c2
    show (d + (1 + c1)) * c2 = d * c2 + c2 + c2 * c1; lib_int
  have e3 : ∀ v, chi m ((K m).mul ((K m).add v a) ((K m).add ((K m).add ((K m).mul ((K m).add v a) ((K m).add v a)) ((K m).neg ((K m).mul ((K m).add (K m).one (K m).one) ((K m).mul a ((K m).add v a)))))
      ((K m).add ((K m).mul a a) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b))))) = chi m ((K m).mul ((K m).add v a) ((K m).add ((K m).mul v v) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b)))) := fun v => by
    rw [show (K m).add ((K m).add ((K m).mul ((K m).add v a) ((K m).add v a)) ((K m).neg ((K m).mul ((K m).add (K m).one (K m).one) ((K m).mul a ((K m).add v a)))))
      ((K m).add ((K m).mul a a) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b))) = (K m).add ((K m).mul v v) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b)) by lib_ring]
  rw [sumK_ext _ _ _ p1, hsub, hA, hT, sumK_ext _ _ _ e2, sumK_add, sumK_add, hDa, hS0]
  rw [← shift_sum m (fun x => chi m ((K m).mul x ((K m).add ((K m).add ((K m).mul x x) ((K m).neg ((K m).mul ((K m).add (K m).one (K m).one) ((K m).mul a x))))
      ((K m).add ((K m).mul a a) ((K m).neg ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) b)))))) a, sumK_ext _ _ _ e3]
  show chi m a + 0 + _ - chi m a = _; lib_int

end SqCount

#print axioms SqCount.complL
#print axioms SqCount.shift_sum
#print axioms SqCount.lin_sum
#print axioms SqCount.quad_count
#print axioms SqCount.dpos
#print axioms SqCount.hsub
#print axioms SqCount.isog2
