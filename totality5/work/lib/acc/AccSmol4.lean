/-
  lib/acc/AccSmol4.lean — T46 shared library, P vs NP cell 5' (round 1628, piece (c5) of mod3_lower2): Smolensky's
  counting bound over the field F_4. Let p be an F_4 term list of degree <= d (monomials of length n) and K with
  n <= 2K. If S is a list of pairwise distinct 0/1 vectors of length n at which p equals w^{|x|}, then |S| is at most
  the number of monomials of length n and degree <= K + d (smol_count4). Every function on S agrees with a term list
  of degree <= K + d (AccZReduce4.reduce_on4), whose terms regroup over the distinct monomial list (regroup4); then
  the F_4 dimension count AccPigeon4.surj_dim4. The F_4 analogue of AccSmol3.smol_count.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZReduce4
import lib.acc.AccSmol3

namespace LibAccSmol4
open LibAccF4 LibAccAnf LibAccAnfGates LibAccAnfOr LibAccAnfDeg3 LibAccAnfCount LibAccPigeon3 LibAccPigeon4
  LibAccSmol3 LibAccZBasis4 LibAccZInterp4 LibAccZReduce4

def sel4 : Bool → F4 → F4
  | true, a => a
  | false, _ => .z

theorem sumF_zero (g : List Bool → F4) : ∀ M : List (List Bool), (∀ m, m ∈ M → g m = .z) → sumF g M = .z
  | [], _ => rfl
  | m :: M, h => by
    show add (g m) (sumF g M) = .z
    rw [h m (List.Mem.head M), sumF_zero g M (fun m' hm => h m' (List.Mem.tail m hm))]; rfl

/-- picking out one monomial of a distinct list. -/
theorem pick4 (s : List Bool) (a : F4) (g : List Bool → F4) : ∀ M : List (List Bool), DistG beqL M → s ∈ M →
    sumF (fun m => mul (sel4 (beqL s m) a) (g m)) M = mul a (g s)
  | [], _, h => absurd h List.not_mem_nil
  | m :: M, hD, hs => by
    cases hD with
    | cons hne hM =>
      show add (mul (sel4 (beqL s m) a) (g m)) (sumF (fun m => mul (sel4 (beqL s m) a) (g m)) M) = mul a (g s)
      cases hs with
      | head =>
        rw [beqL_refl, sumF_zero _ M (fun m' hm => by
          show mul (sel4 (beqL s m') a) (g m') = .z
          rw [beqL_symm m' s (hne m' hm)]; rfl)]
        exact add_z _
      | tail _ h' =>
        rw [hne s h', pick4 s a g M hM h']
        rfl

def coefT4 (m : List Bool) : List Tm4 → F4
  | [] => .z
  | s :: T => add (sel4 (beqL s.2 m) s.1) (coefT4 m T)

def coefV4 (T : List Tm4) : List (List Bool) → List F4
  | [] => []
  | m :: M => coefT4 m T :: coefV4 T M

def zipT4 : List F4 → List (List Bool) → List Tm4
  | a :: c, m :: M => (a, m) :: zipT4 c M
  | [], _ => []
  | _ :: _, [] => []

theorem len_coefV4 (T : List Tm4) : ∀ M : List (List Bool), (coefV4 T M).length = M.length
  | [] => rfl
  | _ :: M => congrArg Nat.succ (len_coefV4 T M)

theorem tv_zipT4 (x : List Bool) (T : List Tm4) : ∀ M : List (List Bool),
    tv4 x (zipT4 (coefV4 T M) M) = sumF (fun m => mul (coefT4 m T) (bf (leL m x))) M
  | [] => rfl
  | m :: M => by
    show add (mul (coefT4 m T) (bf (leL m x))) (tv4 x (zipT4 (coefV4 T M) M)) = _
    rw [tv_zipT4 x T M]; rfl

/-- **regrouping**: terms over a distinct monomial list containing all their monomials. -/
theorem regroup4 (x : List Bool) (M : List (List Bool)) (hD : DistG beqL M) : ∀ T : List Tm4, (∀ s, s ∈ T → s.2 ∈ M) →
    tv4 x (zipT4 (coefV4 T M) M) = tv4 x T
  | [], _ => by
    rw [tv_zipT4]
    exact sumF_zero _ M (fun m _ => rfl)
  | s :: T, hT => by
    rw [tv_zipT4]
    have ih := regroup4 x M hD T (fun u hu => hT u (List.Mem.tail s hu))
    rw [tv_zipT4] at ih
    show sumF (fun m => mul (add (sel4 (beqL s.2 m) s.1) (coefT4 m T)) (bf (leL m x))) M =
      add (mul s.1 (bf (leL s.2 x))) (tv4 x T)
    rw [sumF_congr _ (fun m => add (mul (sel4 (beqL s.2 m) s.1) (bf (leL m x))) (mul (coefT4 m T) (bf (leL m x))))
      (fun m => LibAccZ6Four.add_mul' _ _ _) M,
      sumF_add, pick4 s.2 s.1 (fun m => bf (leL m x)) M hD (hT s (List.Mem.head T)), ih]

/-- the value of v at the position of x in S. -/
def lookV4 : List (List Bool) → List F4 → List Bool → F4
  | s :: S, a :: v, x => match beqL s x with
    | true => a
    | false => lookV4 S v x
  | [], _, _ => .z
  | _ :: _, [], _ => .z

def valS4 (g : List Bool → F4) : List (List Bool) → List F4
  | [] => []
  | x :: S => g x :: valS4 g S

theorem len_valS4 (g : List Bool → F4) : ∀ S : List (List Bool), (valS4 g S).length = S.length
  | [] => rfl
  | _ :: S => congrArg Nat.succ (len_valS4 g S)

theorem valS4_congr (g h : List Bool → F4) : ∀ S : List (List Bool), (∀ x, x ∈ S → g x = h x) →
    valS4 g S = valS4 h S
  | [], _ => rfl
  | x :: S, e => by
    show g x :: valS4 g S = h x :: valS4 h S
    rw [e x (List.Mem.head S), valS4_congr g h S (fun y hy => e y (List.Mem.tail x hy))]

theorem valS4_look : ∀ (S : List (List Bool)) (v : List F4), DistG beqL S → v.length = S.length →
    valS4 (lookV4 S v) S = v
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => Nat.noConfusion h
  | _ :: _, [], _, h => Nat.noConfusion h
  | s :: S, a :: v, hD, hl => by
    cases hD with
    | cons hne hS =>
      show (match beqL s s with | true => a | false => lookV4 S v s) :: valS4 (lookV4 (s :: S) (a :: v)) S = a :: v
      rw [beqL_refl]
      have e : valS4 (lookV4 (s :: S) (a :: v)) S = valS4 (lookV4 S v) S :=
        valS4_congr _ _ S (fun x hx => by
          show (match beqL s x with | true => a | false => lookV4 S v x) = lookV4 S v x
          rw [beqL_symm x s (hne x hx)])
      rw [e, valS4_look S v hS (Nat.succ.inj hl)]

/-- **Smolensky's count over F_4**: the points where a degree-d polynomial equals w^{|x|} are at most the monomials
    of degree <= K + d (n <= 2K). -/
theorem smol_count4 (n K d : Nat) (hK : n ≤ K + K) (p : List Tm4) (hpl : ∀ s, s ∈ p → s.2.length = n)
    (hpd : ∀ s, s ∈ p → ones s.2 ≤ d) (S : List (List Bool)) (hS : DistG beqL S) (hSl : ∀ x, x ∈ S → x.length = n)
    (hSp : ∀ x, x ∈ S → tv4 x p = zv .w2 (full x.length) x) : S.length ≤ (monos n (K + d)).length := by
  refine surj_dim4 S.length (monos n (K + d)).length
    (fun c => valS4 (fun x => tv4 x (zipT4 c (monos n (K + d)))) S) (fun v hv => ?_)
  obtain ⟨T, hTl, hTd, hT⟩ := reduce_on4 n K d hK p hpl hpd (lookV4 S v)
  refine ⟨coefV4 T (monos n (K + d)), len_coefV4 T _, ?_⟩
  show valS4 (fun x => tv4 x (zipT4 (coefV4 T (monos n (K + d))) (monos n (K + d)))) S = v
  rw [valS4_congr _ (lookV4 S v) S (fun x hx => by
    show tv4 x (zipT4 (coefV4 T (monos n (K + d))) (monos n (K + d))) = lookV4 S v x
    rw [regroup4 x _ (dist_monos n (K + d)) T (fun s hs => mem_monos n (K + d) s.2 (hTl s hs) (hTd s hs))]
    exact hT x (hSl x hx) (hSp x hx))]
  exact valS4_look S v hS hv

end LibAccSmol4

#print axioms LibAccSmol4.sumF_zero
#print axioms LibAccSmol4.pick4
#print axioms LibAccSmol4.len_coefV4
#print axioms LibAccSmol4.tv_zipT4
#print axioms LibAccSmol4.regroup4
#print axioms LibAccSmol4.len_valS4
#print axioms LibAccSmol4.valS4_congr
#print axioms LibAccSmol4.valS4_look
#print axioms LibAccSmol4.smol_count4
