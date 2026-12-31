/-
  ym/ActLow — T45, CL1-b3 (Band0, region of BandP, step 47m-15cd): **the grid sum of the exponential of an action near a form, from below**.
  D is the pivot data of a form F = F₀ + μ |x|², σ a shift, x(z) the point of the grid, A an action with A(x) ≤ F₀(x + σ) + Er on the points |x_l| ≤ t.
    xs fo_s   the form at the shifted point is Σ p_k y_k² with the shifts as
    si        where the weight does not vanish, i Σ p_k y_k² ≤ n
    fe_b      a bound for the variables below n is one for the function
    low       **E(K) Σ Wi ≤ c^(n(M+1)+1) Σ_z E(K' − λ A(x(z)))**, λ = (M + 1) i, if K + λ Er ≤ K', (M+1) n ≤ K and λ A ≤ K'
  The mass gives the size of the support: |x + σ|² ≤ n / (μ i).  No bound of A is asked outside of |x_l| ≤ t except λ A ≤ K'.
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SumWei

namespace ActLow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open YMChain (Pos)
open BoxPiv (pick pick_t pick_f)
open PivAdd (Vc PD ev S ok)
open PivFun (Is su tv tv_ext fe fe_lt fe_eq)
open ModeSum (su_one)
open CellDbl (pvs pvs_pos)
open PivGau (Vn JJ)
open PivGrid (J1 Wi)
open ExpGain (ex ex_nn)
open TreeExp (T4 cp)
open ExpWei (yk uk fo al xv)

section
variable (h c : Q) (σ : Nat → Q)

/-- the shifted point of the grid -/
def xs : (n : Nat) → Vn Nat n → Vc n
  | 0, _ => ()
  | n + 1, z => (ratR.add (σ n) (ratR.add c (ratR.mul (cN ratR z.1) h)), xs n z.2)

def as1 (n k : Nat) (A : Vc n) (r : Vn Nat k) (q : Q) : Decidable (k = n) → Q
  | isTrue e => ratR.add (σ n) (ev n A (xs h c σ n (e ▸ r)))
  | isFalse _ => q

/-- the shifts -/
def as : (n : Nat) → PD n → (k : Nat) → Vn Nat k → Q
  | 0, _, _, _ => ratR.zero
  | n + 1, D, k, r => as1 h c σ n k D.1.2 r (as n D.2 k r) (Nat.decEq k n)

theorem as_t (n : Nat) (D : PD (n + 1)) (r : Vn Nat n) : as h c σ (n + 1) D n r = ratR.add (σ n) (ev n D.1.2 (xs h c σ n r)) := by
  show as1 h c σ n n D.1.2 r (as h c σ n D.2 n r) (Nat.decEq n n) = _
  cases Nat.decEq n n with
  | isTrue _ => rfl
  | isFalse k => exact absurd rfl k

theorem as_f (n : Nat) (D : PD (n + 1)) (k : Nat) (hk : k < n) (r : Vn Nat k) : as h c σ (n + 1) D k r = as h c σ n D.2 k r := by
  show as1 h c σ n k D.1.2 r (as h c σ n D.2 k r) (Nat.decEq k n) = _
  cases Nat.decEq k n with
  | isTrue e => exact absurd (e ▸ hk) (Nat.lt_irrefl _)
  | isFalse _ => rfl

/-- **the form at the shifted point** -/
theorem fo_s : ∀ (n : Nat) (D : PD n) (z : Vn Nat n), fo h c (pvs n D) (as h c σ n D) n z = S n D (xs h c σ n z)
  | 0, _, _ => rfl
  | n + 1, D, z => by
    have e := ExpWei.fo_cg h c (pvs (n + 1) D) (pvs n D.2) (as h c σ (n + 1) D) (as h c σ n D.2) n (fun k hk => pick_f _ _ (fun g : k = n => absurd hk (g ▸ Nat.lt_irrefl k)) _) (fun k hk r => as_f h c σ n D k hk r) z.2
    have e1 : pvs (n + 1) D n = D.1.1 := pick_t _ _ rfl _
    show ratR.add (ratR.mul (pvs (n + 1) D n) (ratR.mul (yk h c (as h c σ (n + 1) D) n z) (yk h c (as h c σ (n + 1) D) n z))) (fo h c (pvs (n + 1) D) (as h c σ (n + 1) D) n z.2)
      = ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (ratR.add (σ n) (ratR.add c (ratR.mul (cN ratR z.1) h))) (ev n D.1.2 (xs h c σ n z.2))) (ratR.add (ratR.add (σ n) (ratR.add c (ratR.mul (cN ratR z.1) h))) (ev n D.1.2 (xs h c σ n z.2))))) (S n D.2 (xs h c σ n z.2))
    rw [e, fo_s n D.2 z.2, e1]
    unfold yk
    rw [as_t]
    generalize ev n D.1.2 (xs h c σ n z.2) = u
    generalize S n D.2 (xs h c σ n z.2) = v
    generalize ratR.mul (cN ratR z.1) h = w
    lib_ring

/-- the shifted point from the point -/
theorem xs_tv : ∀ (n : Nat) (z : Vn Nat n), xs h c σ n z = tv n (fun l => ratR.add (fe n (xv h c n z) l) (σ l))
  | 0, _ => rfl
  | n + 1, z => by
    show (ratR.add (σ n) (ratR.add c (ratR.mul (cN ratR z.1) h)), xs h c σ n z.2) = (ratR.add (fe (n + 1) (xv h c (n + 1) z) n) (σ n), tv n (fun l => ratR.add (fe (n + 1) (xv h c (n + 1) z) l) (σ l)))
    rw [xs_tv n z.2, fe_eq]
    exact congr (congrArg Prod.mk (ratR.add_comm _ _)) (tv_ext n _ _ (fun l hl => by rw [fe_lt n (xv h c (n + 1) z) l hl]; rfl))
end

/-- a bound below n -/
theorem fe_b (X : Q) (X0 : ratO.le ratR.zero X) : ∀ (n : Nat) (x : Vc n), (∀ l, l < n → ratO.le (ratR.mul (fe n x l) (fe n x l)) X) → ∀ l, ratO.le (ratR.mul (fe n x l) (fe n x l)) X
  | 0, x, _, l => by
    show ratO.le (ratR.mul ratR.zero ratR.zero) X
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) X0
    lib_ring
  | n + 1, x, H, l => by
    cases Nat.lt_or_ge l n with
    | inl a => exact H l (Nat.lt_succ_of_lt a)
    | inr a =>
      have e : fe (n + 1) x l = fe (n + 1) x n := (PivFun.pk_f _ _ (fun b => Nat.lt_irrefl n (Nat.lt_of_le_of_lt a b)) _).trans (fe_eq n x).symm
      rw [e]
      exact H n (Nat.lt_succ_self n)

section
variable (i : Q) (h c : Q)

/-- all i p y² at most 1 -/
theorem al_s (p : Nat → Q) (a : (n : Nat) → Vn Nat n → Q) : ∀ n z, al i h c (fun t => ratO.le ratR.zero t ∧ ratO.le t ratR.one) p a n z → ratO.le (ratR.mul i (fo h c p a n z)) (cN ratR n)
  | 0, _, _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul i ratR.zero = ratR.zero
    lib_ring)
  | n + 1, z, H => by
    have q := al_s p a n z.2 H.2
    have u : ratO.le (ratR.mul i (ratR.mul (p n) (ratR.mul (yk h c a n z) (yk h c a n z)))) ratR.one := H.1.2
    show ratO.le (ratR.mul i (ratR.add (ratR.mul (p n) (ratR.mul (yk h c a n z) (yk h c a n z))) (fo h c p a n z.2))) (ratR.add ratR.one (cN ratR n))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ u) (to_sub ratR ratO _ _ q)) ?_
    generalize ratR.mul (p n) (ratR.mul (yk h c a n z) (yk h c a n z)) = x1
    generalize fo h c p a n z.2 = x2
    generalize cN ratR n = x3
    lib_ring
end

section
variable (i : Q) (i0 : ratO.le ratR.zero i) (M : Nat) (h c : Q)

include i0 in
/-- **the support of the weight** -/
theorem si (p : Nat → Q) (p0 : ∀ k, ratO.le ratR.zero (p k)) (a : (n : Nat) → Vn Nat n → Q) (n : Nat) (z : Vn Nat n) : Wi i M h c p a n z = ratR.zero ∨ ratO.le (ratR.mul i (fo h c p a n z)) (cN ratR n) := by
  cases ExpWei.sup i i0 M h c p p0 a n z with
  | inl e => exact Or.inl e
  | inr e => exact Or.inr (al_s i h c p a n z e.1)

variable (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat)

/-- the coupling -/
def lam (i : Q) (M : Nat) : Q := ratR.mul (cN ratR (M + 1)) i

/-- the exponential of the action at a point of the grid -/
def Fa (A : (Nat → Q) → Q) (K' : Q) (n : Nat) (z : Vn Nat n) : Q := ex N (ratR.add K' (ratR.neg (ratR.mul (lam i M) (A (fe n (xv h c n z))))))

include i0 hB hε in
/-- **the grid sum of the exponential of the action from below** -/
theorem low (T : T4 B ε N) (n G : Nat) (D : PD n) (F F0 : (Nat → Q) → Q) (hD : Is n D F) (μ : Q) (μ0 : ratO.le ratR.zero μ)
    (hF : ∀ f, F f = ratR.add (F0 f) (ratR.mul μ (su n (fun l => ratR.mul (f l) (f l))))) (F00 : ∀ f, ratO.le ratR.zero (F0 f))
    (σ : Nat → Q) (s2 X t2 : Q) (hσ : ∀ l, ratO.le (ratR.mul (σ l) (σ l)) s2) (X0 : ratO.le ratR.zero X) (t0 : ratO.le ratR.zero t2)
    (hX : ∀ u : Q, ratO.le (ratR.mul (ratR.mul i μ) u) (cN ratR n) → ratO.le u X) (ht : ratO.le (ratR.add (ratR.add X X) (ratR.add s2 s2)) t2)
    (A : (Nat → Q) → Q) (Er K K' : Q) (hA : ∀ x, (∀ l, ratO.le (ratR.mul (x l) (x l)) t2) → ratO.le (A x) (ratR.add (F0 (fun l => ratR.add (x l) (σ l))) Er))
    (hK : ratO.le (ratR.mul (cN ratR (M + 1)) (cN ratR n)) K) (hKB : ratO.le K B) (hE : ratO.le (ratR.add K (ratR.mul (lam i M) Er)) K') (hA' : ∀ x, ratO.le (ratR.mul (lam i M) (A x)) K') :
    ratO.le (ratR.mul (ex N K) (JJ (J1 G) n (Wi i M h c (pvs n D) (as h c σ n D) n))) (ratR.mul (ratR.mul (cp ε (n * (M + 1) + 1)) ratR.one) (JJ (J1 G) n (Fa i M h c N A K' n))) := by
  have p0 : ∀ k, ratO.le ratR.zero (pvs n D k) := fun k => (pvs_pos n D hD.1 k).1
  have cM := SU2CharExp.cN_nn ratR ratO RootLow.o1 (M + 1)
  have l0 : ratO.le ratR.zero (lam i M) := ratO.mul_nonneg _ _ cM i0
  refine SumWei.lower i i0 M h c B ε hB hε N (pvs n D) p0 (as h c σ n D) n G T K hKB (Fa i M h c N A K' n) (fun z => ex_nn N _ (to_sub ratR ratO _ _ (hA' _))) ratR.one RootLow.o1 (fun z => ?_)
  cases si i i0 M h c (pvs n D) p0 (as h c σ n D) n z with
  | inl e => exact Or.inl e
  | inr e =>
    refine Or.inr ?_
    have sK : ratO.le (ratR.mul (cN ratR (M + 1)) (ratR.mul i (fo h c (pvs n D) (as h c σ n D) n z))) K := ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ cM e) hK
    refine ⟨sK, ?_⟩
    have ef : fo h c (pvs n D) (as h c σ n D) n z = ratR.add (F0 (fun l => ratR.add (fe n (xv h c n z) l) (σ l))) (ratR.mul μ (su n (fun l => ratR.mul (ratR.add (fe n (xv h c n z) l) (σ l)) (ratR.add (fe n (xv h c n z) l) (σ l))))) := by
      rw [fo_s, xs_tv, hD.2, hF]
    have m0 : ratO.le ratR.zero (su n (fun l => ratR.mul (ratR.add (fe n (xv h c n z) l) (σ l)) (ratR.add (fe n (xv h c n z) l) (σ l)))) := ModeSum.su_nn n _ (fun _ _ => TwistGap.sq0 ratR ratO _)
    rw [ef] at e sK ⊢
    have f0 := F00 (fun l => ratR.add (fe n (xv h c n z) l) (σ l))
    -- the size of the point
    have b1 : ratO.le (su n (fun l => ratR.mul (ratR.add (fe n (xv h c n z) l) (σ l)) (ratR.add (fe n (xv h c n z) l) (σ l)))) X := by
      refine hX _ (ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 f0) ?_) e)
      generalize su n (fun l => ratR.mul (ratR.add (fe n (xv h c n z) l) (σ l)) (ratR.add (fe n (xv h c n z) l) (σ l))) = x1
      generalize F0 (fun l => ratR.add (fe n (xv h c n z) l) (σ l)) = x2
      lib_ring
    have b2 : ∀ l, l < n → ratO.le (ratR.mul (fe n (xv h c n z) l) (fe n (xv h c n z) l)) t2 := fun l hl => by
      have q := ratO.le_trans _ _ _ (su_one n (fun l => ratR.mul (ratR.add (fe n (xv h c n z) l) (σ l)) (ratR.add (fe n (xv h c n z) l) (σ l))) (fun _ _ => TwistGap.sq0 ratR ratO _) l hl) b1
      have q' := hσ l
      refine ratO.le_trans _ _ _ ?_ ht
      have k := TwistGap.sq0 ratR ratO (ratR.add (fe n (xv h c n z) l) (ratR.add (σ l) (σ l)))
      have w1 := to_sub ratR ratO _ _ q
      have w2 := to_sub ratR ratO _ _ q'
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ k (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ w1 w1) (nn_add ratR ratO _ _ w2 w2))) ?_
      generalize fe n (xv h c n z) l = x1
      generalize σ l = x2
      lib_ring
    have a := hA (fe n (xv h c n z)) (fe_b t2 t0 n _ b2)
    have r : ratO.le (ratR.add K (ratR.neg (ratR.mul (cN ratR (M + 1)) (ratR.mul i (ratR.add (F0 (fun l => ratR.add (fe n (xv h c n z) l) (σ l))) (ratR.mul μ (su n (fun l => ratR.mul (ratR.add (fe n (xv h c n z) l) (σ l)) (ratR.add (fe n (xv h c n z) l) (σ l))))))))))
        (ratR.add K' (ratR.neg (ratR.mul (lam i M) (A (fe n (xv h c n z)))))) := by
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hE) (ratO.mul_nonneg _ _ l0 (to_sub ratR ratO _ _ a))) (ratO.mul_nonneg _ _ l0 (ratO.mul_nonneg _ _ μ0 m0))) ?_
      generalize su n (fun l => ratR.mul (ratR.add (fe n (xv h c n z) l) (σ l)) (ratR.add (fe n (xv h c n z) l) (σ l))) = x1
      generalize F0 (fun l => ratR.add (fe n (xv h c n z) l) (σ l)) = x2
      generalize A (fe n (xv h c n z)) = x3
      unfold lam
      generalize cN ratR (M + 1) = x4
      lib_ring
    rw [ratR.one_mul]
    exact TrunStep.ex_mo N _ _ (to_sub ratR ratO _ _ sK) r
end

end ActLow
#print axioms ActLow.as_t
#print axioms ActLow.as_f
#print axioms ActLow.fo_s
#print axioms ActLow.xs_tv
#print axioms ActLow.fe_b
#print axioms ActLow.al_s
#print axioms ActLow.si
#print axioms ActLow.low
