/-
  ns/WindowBudgetZP.lean — T37 (goal G859c2-s6a): the window budget of WindowDecStepP from a bound on Z inside the
  window. With ForceUniform (Σ_r|N_r|² ≤ 135ι²·A·Z for the Galerkin nonlinearity),
    budget_step        135ι²Z(t) ≤ ν²  ⇒  hΣ|N_t|² ≤ hν²A(t),
    window_dec_Zcond   135ι²Z ≤ ν² at every step of every window  ⇒  Q(n(k + 1)) ≤ Q(nk) and Q(nj) ≤ Q(0).
  The open part of OPEN_LEMMAS_NS.window_start_bound is thereby a bound on Z at the steps of each window (for large
  data: a window-local enstrophy bound from the window-start value of Q).
  Lean 4 core plus ns/WindowDecStepP.
-/
import ns.WindowDecStepP

namespace WindowBudgetZP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- termwise comparison on the first n terms. -/
theorem sumN_le_lt (f g : Nat → R) : ∀ n, (∀ i, i < n → Le K O.toCone (f i) (g i)) →
    Le K O.toCone (sumN K f n) (sumN K g n)
  | 0, _ => le_refl' K O.toCone _
  | n + 1, h => le_add' K O.toCone _ _ _ _ (sumN_le_lt f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

include mul_inv h10 in
/-- Σ_r|N_r|² ≤ 135ι²·(A·Z) at one time (the bound inside EnstGalerkin.enst_global). -/
theorem force_step (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (ι : R) (a : Nat → I → V3 R)
    (s : Nat) :
    Le K O.toCone (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a s) (a s) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a s) (a s) r)) l)
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (As K l kz a s) (Zs K l kz a s))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZn : O.nn (Zs K l kz a s) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have fu := force_uniform K O inv mul_inv h10 l kz hd h1 M hM ι (kv K kz) (a s) (a s)
  have hH : Le K O.toCone (lsum K (fun p => K.mul (K.mul (mu K kz p) (mu K kz p)) (dot3 K (a s p) (a s p))) l)
      (As K l kz a s) :=
    lsum_le K O.toCone _ _ (fun p => le_mul_right' K O.toCone (nrm4_le K O.toCone (kz p)) (dot3_nn K O.toCone _)) l
  have m1 := le_mul_right' K O.toCone hH (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) hZn)
  have m2 := le_mul_nn K O.toCone (K.mul ι ι) _ _ (O.nn_sq ι) m1
  have t2 := le_trans' K O.toCone _ _ _ fu m2
  have e : K.mul (K.mul ι ι) (K.mul (As K l kz a s) (K.mul (castN K 135) (Zs K l kz a s)))
      = K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (As K l kz a s) (Zs K l kz a s)) := by lib_ring
  rw [e] at t2
  exact t2

include mul_inv h10 in
/-- **One step of the budget**: 135ι²Z(t) ≤ ν² ⇒ hΣ|N_t|² ≤ hν²A(t). -/
theorem budget_step (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (ι h ν : R) (hh : O.nn h)
    (a : Nat → I → V3 R) (s : Nat)
    (hZ : Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zs K l kz a s)) (K.mul ν ν)) :
    Le K O.toCone (K.mul h (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a s) (a s) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a s) (a s) r)) l))
      (K.mul (K.mul h (K.mul ν ν)) (As K l kz a s)) := by
  have hA : O.nn (As K l kz a s) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have fs := force_step K O inv mul_inv h10 l kz hd h1 M hM ι a s
  have e1 : K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (As K l kz a s) (Zs K l kz a s))
      = K.mul (As K l kz a s) (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zs K l kz a s)) := by lib_ring
  rw [e1] at fs
  have t := le_trans' K O.toCone _ _ _ fs (le_mul_nn K O.toCone (As K l kz a s) _ _ hA hZ)
  have t2 := le_mul_nn K O.toCone h _ _ hh t
  have e2 : K.mul h (K.mul (As K l kz a s) (K.mul ν ν)) = K.mul (K.mul h (K.mul ν ν)) (As K l kz a s) := by lib_ring
  rw [e2] at t2
  exact t2

include mul_inv h10 in
/-- **Window decrease from a bound on Z at the steps of each window.** -/
theorem window_dec_Zcond (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (ι h ν : R) (hh : O.nn h)
    (hν : O.nn ν) (a : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (n : Nat)
    (hZw : ∀ k i, i < n → Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zs K l kz a (n * k + i))) (K.mul ν ν)) :
    (∀ k, Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) (n * (k + 1))) (Q K ν h (Zs K l kz a) (As K l kz a) (n * k))) ∧
    ∀ j, Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) (n * j)) (Q K ν h (Zs K l kz a) (As K l kz a) 0) :=
  WindowDecStepP.enst_window_dec K O l kz h ν hh hν a
    (fun t r => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) hs n
    (fun k => sumN_le_lt K O _ _ n (fun i hi => budget_step K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh a (n * k + i)
      (hZw k i hi)))

end Gen
end WindowBudgetZP

#print axioms WindowBudgetZP.sumN_le_lt
#print axioms WindowBudgetZP.force_step
#print axioms WindowBudgetZP.budget_step
#print axioms WindowBudgetZP.window_dec_Zcond
