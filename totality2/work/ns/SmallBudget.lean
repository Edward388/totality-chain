/-
  ns/SmallBudget.lean — T37 (goal G859c2-s6k, step 3): for small energy × enstrophy the time budget of CondCauchyP
  holds unconditionally, uniformly in the cutoff. GlobalEZ.global_ez gives Q_t ≤ 2Q_0 for every t,
  CFLGlobal.cfl_global gives hν·Σ_{t<T} Z_{t+1} ≤ E_0 + βZ_0 for every T, and BudgetAll.budget_all turns both into
    small_budget   ∀ T, Σ_{t<T} 2hC·Z_t² ≤ B     whenever ν²·B = 2C·2Q_0·(νhZ_0 + E_0 + βZ_0).
  Lean 4 core plus ns/GlobalEZ, ns/BudgetAll.
-/
import ns.GlobalEZ
import ns.BudgetAll

namespace SmallBudget
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin CFLStep CFLGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem drop_outer (x y z w : R) (hx : O.nn x) (hz : O.nn z) (h : Le K O.toCone (K.add (K.add x y) z) w) :
    Le K O.toCone y w := by
  obtain ⟨d, hd, E⟩ := h
  exact ⟨K.add (K.add x z) d, O.nn_add _ _ (O.nn_add _ _ hx hz) hd, by rw [← E]; lib_ring⟩

theorem beta_nn (M : Nat) (ι h ν Es : R) (hEs : O.nn Es) : O.nn (beta K M ι h ν Es) := by
  have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have nc := cM_nn K O M
  exact O.nn_mul _ _ (O.nn_sq h) (O.nn_add _ _ (O.nn_mul _ _ three (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_mul _ _ (O.nn_sq _) hEs))))
    (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) nc)))

include mul_inv h10 in
/-- **Small data: the budget holds for every T.** -/
theorem small_budget (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Es Zb : R) (hh : O.nn h) (hν : O.nn ν) (hh0 : h ≠ K.zero) (hν0 : ν ≠ K.zero) (hEs : O.nn Es) (hZb : O.nn Zb)
    (hstepM : Le K O.toCone (K.mul (K.mul h ν) (cM K M)) K.one)
    (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es)
    (choice : Le K O.toCone (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (hZ0 : K.mul ν Zb = K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0))
    (n : Nat)
    (hn : Le K O.toCone (K.mul (castN K (n + 1)) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb))))
      (Q K ν h (Zs K l kz a) (As K l kz a) 0))
    (htime : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.mul (castN K 135) (K.mul ι ι))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν))))
    (C B : R) (hC : O.nn C)
    (hB : K.mul ν (K.mul ν B) = K.mul (K.mul (K.add C C) (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0)))
      (K.add (K.mul ν (K.mul h (Zs K l kz a 0)))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
    (T : Nat) :
    Le K O.toCone (sumN K (CondEnstP.bE K h C (Zs K l kz a)) T) B := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ t, O.nn (Zs K l kz a t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (a t r))) l
  have hA : ∀ t, O.nn (As K l kz a t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone (a t r))) l
  have hQ0 : O.nn (Q K ν h (Zs K l kz a) (As K l kz a) 0) :=
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ 0)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_mul _ _ hν hν)) (hA 0))
  have hQ := fun t => GlobalEZ.global_ez K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Es Zb hh hν hh0 hν0 hEs hZb
    hstepM a N hs hneut hP hcfl h0 choice hZ0 n hn htime t
  have hE : ∀ T, Le K O.toCone (K.mul (K.mul h ν) (sumN K (fun t => Zs K l kz a (t + 1)) T))
      (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) := fun T =>
    drop_outer K O _ _ _ _ (lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone (a T r)) l)
      (O.nn_mul _ _ (beta_nn K O M ι h ν Es hEs) (hZ T))
      (cfl_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 T)
  exact BudgetAll.budget_all K O ν h C _ _ B (Zs K l kz a) (As K l kz a) hh hC hν hν0 hZ hA
    (O.nn_add _ _ hQ0 hQ0) hQ hE hB T

end Gen
end SmallBudget

#print axioms SmallBudget.drop_outer
#print axioms SmallBudget.beta_nn
#print axioms SmallBudget.small_budget
