/-
  lib/TriCoefAll.lean — T46 shared library, cycle 705 (G574, G575): characteristic polynomial coefficients of triangular matrices = elementary symmetric functions of the diagonal (any k).

    prodL d l     Π_{s ∈ l} d s
    esym n k d    e_k(d₀, …, d_{n−1}) = Σ_{|S|=k} Π_{s∈S} d_s
    sel_sorted    selL n f is strictly increasing
    c_lower       lower triangular (s < t ⇒ M s t = 0) ⇒ c_k(M) = e_k(diagonal)
    c_upper       upper triangular (t < s ⇒ M s t = 0) ⇒ c_k(M) = e_k(diagonal)
    c_diag        diagonal matrix (both) ⇒ same
  Lean 4 core only, no axioms.
-/
import lib.CoefMinorsCor
import lib.DetUpper

namespace LibTriCoefAll
open DetChain LibRing LibDet LibPrincMinor LibDegSubsets LibCoefMinors

variable {R : Type} (K : CRing R)

def prodL (d : Nat → R) : List Nat → R
  | [] => K.one
  | a :: l => K.mul (d a) (prodL d l)

def esym (n k : Nat) (d : Nat → R) : R := SG K n k (fun f => prodL K d (selL n f))

theorem diag_sel (M : Nat → Nat → R) : ∀ L : List Nat,
    diagProd K (fun i j => M (nthD L i) (nthD L j)) (lenL L) = prodL K (fun s => M s s) L
  | [] => rfl
  | a :: l => by
    show K.mul (M a a) (diagProd K (fun i j => M (nthD l i) (nthD l j)) (lenL l)) = K.mul (M a a) (prodL K _ l)
    rw [diag_sel M l]

theorem nth_all (P : Nat → Prop) : ∀ (l : List Nat) (i : Nat), AllL P l → i < lenL l → P (nthD l i)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, ⟨h, _⟩, _ => h
  | _ :: l, i + 1, ⟨_, h⟩, hi => nth_all P l i h (Nat.lt_of_succ_lt_succ hi)

def Sorted (L : List Nat) : Prop := ∀ i j, i < j → j < lenL L → nthD L i < nthD L j

theorem sorted_app (l : List Nat) (a : Nat) (hs : Sorted l) (ha : AllL (fun x => x < a) l) : Sorted (appL l [a]) := by
  intro i j hij hj
  rw [len_app1] at hj
  rw [nth_app_lt l a i (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj))]
  cases Nat.lt_or_ge j (lenL l) with
  | inl h => rw [nth_app_lt l a j h]; exact hs i j hij h
  | inr h =>
    have : j = lenL l := Nat.le_antisymm (Nat.le_of_lt_succ hj) h
    subst this
    rw [nth_app_eq]
    exact nth_all _ l i ha hij

theorem sel_sorted : ∀ (n : Nat) (f : Nat → Bool), Sorted (selL n f)
  | 0, _ => fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | n + 1, f => by
    show Sorted (cond (f n) _ _)
    cases f n with
    | true => exact sorted_app _ n (sel_sorted n f) (selL_lt n f)
    | false => exact sel_sorted n f

/-- **Lower triangular: c_k = e_k(diagonal).** -/
theorem c_lower (k n : Nat) (M : Nat → Nat → R) (h : ∀ s t, s < t → M s t = K.zero) :
    LibCharPolyC.c K k n M = esym K n k (fun s => M s s) := by
  rw [c_minors]
  apply SG_congr; intro f
  unfold PM
  rw [det_lower K _ _ (fun i j hij hj => h _ _ (sel_sorted n f i j hij hj)), diag_sel]

/-- **Upper triangular: c_k = e_k(diagonal).** -/
theorem c_upper (k n : Nat) (M : Nat → Nat → R) (h : ∀ s t, t < s → M s t = K.zero) :
    LibCharPolyC.c K k n M = esym K n k (fun s => M s s) := by
  rw [c_minors]
  apply SG_congr; intro f
  unfold PM
  rw [LibDetUpper.det_upper K _ _ (fun i j hji hi => h _ _ (sel_sorted n f j i hji hi)), diag_sel]

/-- **Diagonal matrix: c_k = e_k(d).** -/
theorem c_diag (k n : Nat) (M : Nat → Nat → R) (h : ∀ s t, s ≠ t → M s t = K.zero) :
    LibCharPolyC.c K k n M = esym K n k (fun s => M s s) :=
  c_lower K k n M (fun s t hst => h s t (Nat.ne_of_lt hst))

end LibTriCoefAll

#print axioms LibTriCoefAll.sel_sorted
#print axioms LibTriCoefAll.c_lower
#print axioms LibTriCoefAll.c_upper
#print axioms LibTriCoefAll.c_diag

#print axioms LibTriCoefAll.diag_sel
#print axioms LibTriCoefAll.nth_all
#print axioms LibTriCoefAll.sorted_app
