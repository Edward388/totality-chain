/-
  ns/GlobalEZP.lean — T37 cycle 1345 (goal G801 — done): GlobalEZ under a single product condition, over an ordered
  field. With X = c₁·Zb² (c₁ = cc(ι, C1), νZb = 2Q_0), c = 135ι², W = E_0 + hν·Z_0, choose the time
  τ = (n + 1)h with τ·X = Q_0 (τ = Q_0/X). If
      2c·W·X ≤ ν³·Q_0          (energy × enstrophy small: with Zb = 2Q_0/ν this is 8c·c₁·W·Q_0 ≤ ν⁵)
  then both window conditions of GlobalEZ hold and
    global_ez_prod   Q_T ≤ 2Q_0 for every T,
  uniformly in the truncation.

  Lean 4 core plus ns/GlobalEZ.
-/
import ns.GlobalEZ

namespace GlobalEZP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem global_ez_prod (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Es Zb τ : R) (hh : O.nn h) (hν : O.nn ν) (hh0 : h ≠ K.zero) (hν0 : ν ≠ K.zero) (hEs : O.nn Es) (hZb : O.nn Zb)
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
    (hX : O.nn (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb)))
    (hX0 : K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb) ≠ K.zero)
    (n : Nat) (hτ : K.mul (castN K (n + 1)) h = τ)
    (hτX : K.mul τ (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb)) = Q K ν h (Zs K l kz a) (As K l kz a) 0)
    (hprod : Le K O.toCone
      (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul (castN K 135) (K.mul ι ι))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
        (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb)))
      (K.mul (K.mul ν (K.mul ν ν)) (Q K ν h (Zs K l kz a) (As K l kz a) 0))) (T : Nat) :
    Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) T)
      (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0)) := by
  generalize hXd : K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb) = X at hX hX0 hτX hprod
  have hn : Le K O.toCone (K.mul (castN K (n + 1)) (K.mul h X)) (Q K ν h (Zs K l kz a) (As K l kz a) 0) :=
    ⟨K.zero, O.nn_zero, by rw [← hτX, ← hτ]; lib_ring⟩
  have htime : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.mul (castN K 135) (K.mul ι ι))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν))) := by
    refine EnstGlobal.le_of_mul_le K O X _ _ hX hX0 ?_
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ (le_trans' K O.toCone _ _ _ hprod ⟨K.zero, O.nn_zero, ?_⟩)
    rw [← hτX, ← hτ]; lib_ring
  rw [← hXd] at hn
  exact GlobalEZ.global_ez K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Es Zb hh hν hh0 hν0 hEs hZb hstepM a N
    hs hneut hP hcfl h0 choice hZ0 n hn htime T

end Gen

end GlobalEZP

#print axioms GlobalEZP.global_ez_prod
