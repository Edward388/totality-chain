/-
  lib/FermatCurve.lean — T46 shared library, cycle 354 (G30): point counts of Fermat curves via Jacobi sums.

  Finite field data (q − 1 = n + 1 = e·d), generator g, ζ of order d (integral domain L):
    chiJ j a       a ≠ 0: (ζ^j)^{log a};  a = 0: [j = 0]           (χ_0 is 1 at 0 too)
    cnt_eq         for all a:  #{x : x^d = a} = Σ_{j<d} χ_j(a)
    fiber          Σ_x F(x^d) = Σ_a #{x : x^d = a}·F(a)
    fermat_count   #{(x, y) : x^d + y^d = 1} = Σ_{i,j<d} J(χ_i, χ_j)
  Lean 4 core only, no axioms.
-/
import lib.FinFourier
import lib.CharCount

namespace LibFermatCurve
open DetChain LibRing LibSum LibSemi LibDist LibPoly LibLegSum LibOrd LibDLog LibCharOrth

variable {R : Type} [DecidableEq R] (K : CRing R) {L : Type} (K' : CRing L)

omit [DecidableEq R] in
theorem castN_sumL {A : Type} (f : A → Nat) : ∀ l : List A,
    castN K' (sum natS f l) = sum (toSemi K') (fun a => castN K' (f a)) l
  | [] => rfl
  | a :: l => by
    show castN K' (f a + sum natS f l) = K'.add (castN K' (f a)) (sum (toSemi K') (fun a => castN K' (f a)) l)
    rw [LibBinom.castN_add, castN_sumL f l]

omit [DecidableEq R] in
theorem sum_ind_cast {A : Type} (p : A → Bool) : ∀ l : List A,
    sum (toSemi K') (fun x => indK (toSemi K') (p x)) l = castN K' (filt p l).length
  | [] => rfl
  | a :: l => by
    show K'.add (indK (toSemi K') (p a)) (sum (toSemi K') (fun x => indK (toSemi K') (p x)) l)
      = castN K' (cond (p a) (a :: filt p l) (filt p l)).length
    rw [sum_ind_cast p l]
    cases p a with
    | true => show K'.add K'.one _ = K'.add K'.one _; rfl
    | false => show K'.add K'.zero (castN K' (filt p l).length) = castN K' (filt p l).length; lib_ring

def Nd (els : List R) (d : Nat) (a : R) : Nat := (filt (fun x => decide (pw K x d = a)) els).length

variable (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els)

include hd hall in
/-- **Σ_x F(x^d) = Σ_a #{x^d = a}·F(a).** -/
theorem fiber (d : Nat) (F : R → L) :
    sum (toSemi K') (fun x => F (pw K x d)) els = sum (toSemi K') (fun a => K'.mul (castN K' (Nd K els d a)) (F a)) els := by
  have e1 : ∀ x, F (pw K x d) = sum (toSemi K') (fun a => K'.mul (indK (toSemi K') (decide (a = pw K x d))) (F a)) els :=
    fun x => (pickK (toSemi K') els (pw K x d) (LibCharOrth.onehot_of_dist K' _ els hd (hall _)) F).symm
  rw [sum_ext (toSemi K') _ _ e1, sum_swap (toSemi K')]
  apply sum_ext (toSemi K'); intro a
  refine Eq.trans (sum_mul (toSemi K') _ _ els).symm ?_
  show K'.mul _ (F a) = K'.mul _ (F a)
  rw [show sum (toSemi K') (fun x => indK (toSemi K') (decide (a = pw K x d))) els
      = sum (toSemi K') (fun x => indK (toSemi K') (decide (pw K x d = a))) els from sum_ext (toSemi K') _ _ (fun x => by
        by_cases h : pw K x d = a
        · rw [decide_eq_true h, decide_eq_true h.symm]
        · rw [decide_eq_false h, decide_eq_false (fun e => h e.symm)]) _]
  rw [sum_ind_cast]; rfl

def chiJ (g : R) (N : Nat) (ζ : L) (j : Nat) (a : R) : L :=
  cond (decide (a = K.zero)) (cond (Nat.beq j 0) K'.one K'.zero) (pw K' (pw K' ζ j) (dlog K g N a))

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (n : Nat) (hlen : els.length = n + 2)
  (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) {g : R} (ho : IsOrd (toSemi K) g (n + 1))
  (hK' : NoZD K') (d' e' : Nat) (hde : n + 1 = (e' + 1) * (d' + 1)) {ζ : L} (hz : IsOrd (toSemi K') ζ (d' + 1))

include hK h10 hd hall hlen hfer ho hK' hde hz in
/-- **#{x : x^d = a} = Σ_{j<d} χ_j(a)** (for all a). -/
theorem cnt_eq (a : R) :
    castN K' (Nd K els (d' + 1) a) = sum (toSemi K') (fun j => chiJ K K' g (n + 1) ζ j a) (rng (d' + 1)) := by
  by_cases ha : a = K.zero
  · have hN : Nd K els (d' + 1) a = 1 := by
      unfold Nd
      rw [ha]
      apply LibQuadCharFF.len_eq_of (filt _ els) [K.zero] (dist_filt _ hd) ⟨(fun _ h => nomatch h), trivial⟩
      · intro x hx
        have hx2 := of_decide_eq_true (mem_filt hx).2
        by_cases h0 : x = K.zero
        · rw [h0]; exact .head _
        · exact absurd hx2 (LibPowRes.pw_ne K x h0 hK h10 (d' + 1))
      · intro x hx
        cases hx with
        | head => exact filt_mem (hall _) (decide_eq_true (by show K.mul (pw K K.zero d') K.zero = K.zero; lib_ring))
        | tail _ h => exact nomatch h
    rw [hN, LibDetKernel.sum_split0]
    have hc0 : ∀ j, chiJ K K' g (n + 1) ζ j a = cond (Nat.beq j 0) K'.one K'.zero := fun j => by
      unfold chiJ; rw [decide_eq_true ha]; rfl
    rw [hc0 0]
    rw [sum_ext (toSemi K') _ (fun _ => K'.mul K'.zero K'.zero) (fun k => by rw [hc0 (k + 1)]; show K'.zero = _; lib_ring)]
    have hs : sum (toSemi K') (fun _ => K'.mul K'.zero K'.zero) (rng d') = K'.zero :=
      (sum_mul (toSemi K') K'.zero (fun _ => K'.zero) (rng d')).symm.trans (by show K'.mul _ K'.zero = K'.zero; lib_ring)
    rw [hs]
    show K'.add K'.one K'.zero = K'.add K'.one K'.zero; rfl
  · have hc := LibCharCount.char_count K hK h10 els hd hall n hlen hfer ho K' hK' d' e' hde ζ hz a ha
    unfold Nd; rw [hc]
    unfold chi
    rw [← LibFinFourier.sum_pw]
    apply sum_ext (toSemi K'); intro j
    unfold chiJ; rw [decide_eq_false ha]
    exact (LibCharFF.pw_swap K' ζ j _).symm

include hK h10 hd hall hlen hfer ho hK' hde hz in
/-- **#{(x, y) : x^d + y^d = 1} = Σ_{i,j<d} J(χ_i, χ_j).** -/
theorem fermat_count :
    castN K' (sum natS (fun x => Nd K els (d' + 1) (K.add K.one (K.neg (pw K x (d' + 1))))) els)
      = sum (toSemi K') (fun i => sum (toSemi K') (fun j =>
          LibGaussJacobi.J K K' els (chiJ K K' g (n + 1) ζ i) (chiJ K K' g (n + 1) ζ j)) (rng (d' + 1))) (rng (d' + 1)) := by
  rw [castN_sumL]
  rw [fiber K K' els hd hall (d' + 1) (fun a => castN K' (Nd K els (d' + 1) (K.add K.one (K.neg a))))]
  have pt : ∀ a, K'.mul (castN K' (Nd K els (d' + 1) a)) (castN K' (Nd K els (d' + 1) (K.add K.one (K.neg a))))
      = sum (toSemi K') (fun i => sum (toSemi K') (fun j =>
          K'.mul (chiJ K K' g (n + 1) ζ i a) (chiJ K K' g (n + 1) ζ j (K.add K.one (K.neg a)))) (rng (d' + 1))) (rng (d' + 1)) := by
    intro a
    rw [cnt_eq K K' els hd hall hK h10 n hlen hfer ho hK' d' e' hde hz a,
      cnt_eq K K' els hd hall hK h10 n hlen hfer ho hK' d' e' hde hz (K.add K.one (K.neg a))]
    refine Eq.trans (sum_mul (toSemi K') _ _ _) ?_
    apply sum_ext (toSemi K'); intro i
    exact mul_sum (toSemi K') _ _ _
  rw [sum_ext (toSemi K') _ _ pt, sum_swap (toSemi K')]
  apply sum_ext (toSemi K'); intro i
  rw [sum_swap (toSemi K')]
  rfl

end LibFermatCurve

#print axioms LibFermatCurve.castN_sumL
#print axioms LibFermatCurve.fiber
#print axioms LibFermatCurve.cnt_eq
#print axioms LibFermatCurve.fermat_count

#print axioms LibFermatCurve.sum_ind_cast
