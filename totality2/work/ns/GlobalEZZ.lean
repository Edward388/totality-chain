/-
  ns/GlobalEZZ.lean — T37 cycle 1377 (goal G812 — done): the pointwise enstrophy bound for data with small
  energy × enstrophy, over an ordered field. Under the hypotheses of GlobalEZ.global_ez (νZb = 2Q_0):
    global_ez_Z   Z_T ≤ Zb = 2Q_0/ν for every T,
  since νZ_T ≤ Q_T ≤ 2Q_0 = νZb; the bound is independent of the truncation.

  Lean 4 core plus ns/GlobalEZ.
-/
import ns.GlobalEZ

namespace GlobalEZZ
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem global_ez_Z (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν)))) (T : Nat) :
    Le K O.toCone (Zs K l kz a T) Zb := by
  have g := GlobalEZ.global_ez K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Es Zb hh hν hh0 hν0 hEs hZb hstepM a N
    hs hneut hP hcfl h0 choice hZ0 n hn htime T
  have hA : O.nn (As K l kz a T) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hz : Le K O.toCone (K.mul ν (Zs K l kz a T)) (Q K ν h (Zs K l kz a) (As K l kz a) T) :=
    ⟨K.mul (K.mul h (K.mul ν ν)) (As K l kz a T), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hA, rfl⟩
  rw [← hZ0] at g
  exact le_of_mul_le K O ν _ _ hν hν0 (le_trans' K O.toCone _ _ _ hz g)

end Gen

end GlobalEZZ

#print axioms GlobalEZZ.global_ez_Z
