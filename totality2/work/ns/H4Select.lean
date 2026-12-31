/-
  ns/H4Select.lean — T37 goal G795cnR3-L-7d-2d-6 (choosing the Picard iterate of the approximate CN step): for the
  Picard iterates b_j of ns/H4IterAll and D_j = h nu^2 B5(b_j + a), the comparison asked by ns/H4ApproxMono,
      D_J <= 2 D_{J+1} + 2 eta,
  holds at some J <= n as soon as D_0 <= n eta (rep eta n). No estimate on differences of iterates is used: by the
  totality of the order, either the comparison holds at some J < n, or every step drops D by eta, so
  D_n + n eta <= D_0 <= n eta, D_n <= eta and the comparison holds at J = n (sel, le_eta). Hence
      (nu + nu) B4(b_{J+1}) <= (nu + nu) B4(a) + eta    for some J <= n                         (h4_select)
  so the approximate CN step can be taken as b_{J+1} with this J.
    two_le       x + e <= 2x + 2e for x, e >= 0
    sel          the selection in an ordered ring
    cancel_eq    an additive cancellation identity
    le_eta       D_n + n eta <= D_0 <= n eta gives D_n <= eta
    cmp_of_le    D_n <= eta gives D_n <= 2 D_{n+1} + 2 eta
    h4_select    the statement
  Lean 4 core plus ns/H4ApproxMono, ns/Riccati. Proofs by hand.
-/
import ns.H4ApproxMono
import ns.Riccati

namespace H4Select
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg
  EventH2 ForceH4 EnstStepV

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem two_le (x e : R) (hx : O.nn x) (he : O.nn e) :
    Le K O.toCone (K.add x e) (K.add (K.mul (K.add K.one K.one) x) (K.mul (K.add K.one K.one) e)) :=
  ⟨K.add x e, O.nn_add _ _ hx he, by lib_ring⟩

/-- **Either the comparison holds at some J < n, or D has dropped by eta at every step.** -/
theorem sel (D : Nat → R) (η : R) (hD : ∀ j, O.nn (D j)) (hη : O.nn η) : ∀ n,
    (∃ J, J < n ∧ Le K O.toCone (D J) (K.add (K.mul (K.add K.one K.one) (D (J + 1))) (K.mul (K.add K.one K.one) η)))
      ∨ Le K O.toCone (K.add (D n) (Riccati.rep K η n)) (D 0)
  | 0 => Or.inr ⟨K.zero, O.nn_zero, by
      show K.add (K.add (D 0) K.zero) K.zero = D 0
      generalize D 0 = x
      lib_ring⟩
  | n + 1 => by
    cases sel D η hD hη n with
    | inl hl =>
      obtain ⟨J, hJ, hc⟩ := hl
      exact Or.inl ⟨J, Nat.lt_succ_of_lt hJ, hc⟩
    | inr hr =>
      cases O.total (D n) (K.add (K.mul (K.add K.one K.one) (D (n + 1))) (K.mul (K.add K.one K.one) η)) with
      | inl h => exact Or.inl ⟨n, Nat.lt_succ_self n, h⟩
      | inr h =>
        refine Or.inr ?_
        have s2 := le_trans' K O.toCone _ _ _ (two_le K O (D (n + 1)) η (hD (n + 1)) hη) h
        have s3 := Riccati.le_add K O.toCone _ _ _ _ s2 (le_refl' K O.toCone (Riccati.rep K η n))
        have e : K.add (D (n + 1)) (Riccati.rep K η (n + 1)) = K.add (K.add (D (n + 1)) η) (Riccati.rep K η n) := by
          show K.add (D (n + 1)) (K.add (Riccati.rep K η n) η) = K.add (K.add (D (n + 1)) η) (Riccati.rep K η n)
          generalize D (n + 1) = x
          generalize Riccati.rep K η n = r
          lib_ring
        rw [e]
        exact le_trans' K O.toCone _ _ _ s3 hr

theorem cancel_eq (x r y η d1 d2 : R) (e1 : K.add (K.add x r) d1 = y) (e2 : K.add y d2 = r) :
    K.add x (K.add η (K.add d1 d2)) = η := by
  have k : K.add x (K.add η (K.add d1 d2)) = K.add η (K.add (K.add (K.add (K.add x r) d1) d2) (K.neg r)) := by
    lib_ring
  rw [e1, e2] at k
  exact k.trans (by lib_ring)

/-- **D_n + n eta <= D_0 <= n eta gives D_n <= eta.** -/
theorem le_eta (x r y η : R) (hη : O.nn η) (h1 : Le K O.toCone (K.add x r) y) (h2 : Le K O.toCone y r) :
    Le K O.toCone x η := by
  obtain ⟨d1, n1, e1⟩ := h1
  obtain ⟨d2, n2, e2⟩ := h2
  exact ⟨K.add η (K.add d1 d2), O.nn_add _ _ hη (O.nn_add _ _ n1 n2), cancel_eq K x r y η d1 d2 e1 e2⟩

/-- **D_n <= eta gives the comparison at n.** -/
theorem cmp_of_le (x y η : R) (hy : O.nn y) (hη : O.nn η) (h : Le K O.toCone x η) :
    Le K O.toCone x (K.add (K.mul (K.add K.one K.one) y) (K.mul (K.add K.one K.one) η)) :=
  le_trans' K O.toCone _ _ _ h ⟨K.add (K.mul (K.add K.one K.one) y) η,
    O.nn_add _ _ (O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) hy) hη,
    by lib_ring⟩

variable {I : Type} (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Some Picard iterate b_{J+1}, J <= n, keeps the H^4 size within eta, once D_0 <= n eta.** -/
theorem h4_select (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν2 : K.add ν ν ≠ K.zero) (a : I → V3 R) (b F : Nat → I → V3 R)
    (hF : ∀ j, Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (F j r) (F j r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b j q) (a q)) (fun q => add3 K (b j q) (a q)) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b j q) (a q)) (fun q => add3 K (b j q) (a q)) r))) l))
    (st : ∀ j r, PlanarCN.StepV K h ν (wt K kz r) (b (j + 1) r) (a r) (F j r))
    (hb0 : Le K O.toCone (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b 0 p) (b 0 p))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b 0 p) (a p)) (add3 K (b 0 p) (a p)))) l)))
      (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))))
    (hsmall : Le K O.toCone (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))))
        (K.mul (K.mul (EnstH4.c4 K) (K.mul ι ι)) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))) (K.mul ν ν))
    (h2 : K.add K.one K.one ≠ K.zero) (η : R) (hη : O.nn η) (n : Nat)
    (hn : Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b 0 p) (a p)) (add3 K (b 0 p) (a p)))) l))
      (Riccati.rep K η n)) :
    ∃ J, J ≤ n ∧ Le K O.toCone (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b (J + 1) p) (b (J + 1) p))) l))
      (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l)) η) := by
  have hD : ∀ j, O.nn (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p))
      (dot3 K (add3 K (b j p) (a p)) (add3 K (b j p) (a p)))) l)) := fun j =>
    O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _
      (O.nn_mul _ _ (O.nn_sq _) (O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _))) (dot3_nn K O.toCone _)) l)
  cases sel K O (fun j => K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p))
      (dot3 K (add3 K (b j p) (a p)) (add3 K (b j p) (a p)))) l)) η hD hη n with
  | inl hl =>
    obtain ⟨J, hJ, hc⟩ := hl
    exact ⟨J, Nat.le_of_lt hJ, H4ApproxMono.h4_approx_mono' K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν2 a b F hF st
      hb0 hsmall J η hc h2⟩
  | inr hr =>
    have hle := le_eta K O _ _ _ η hη hr hn
    exact ⟨n, Nat.le_refl n, H4ApproxMono.h4_approx_mono' K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν2 a b F hF st
      hb0 hsmall n η (cmp_of_le K O _ _ η (hD (n + 1)) hη hle) h2⟩

end Gen
end H4Select

#print axioms H4Select.two_le
#print axioms H4Select.sel
#print axioms H4Select.cancel_eq
#print axioms H4Select.le_eta
#print axioms H4Select.cmp_of_le
#print axioms H4Select.h4_select
