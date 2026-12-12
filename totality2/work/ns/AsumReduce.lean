/-
  ns/AsumReduce.lean — T37 (goal G859c2-s3h): the large-data window hypothesis reduced to one bound. With the energy
  dissipation bound ν·Σ_{t<n} Z_t ≤ E (known for all data, CFLGlobal) and a bound h·ν²·Σ_{t<n} A_t ≤ S_A on the
  time-integrated H² quantity (known for small data, ns/EnstDiss; open for large data), Σ Q ≤ E + S_A, and every step
  is followed within L steps by a window start with Z ≤ Zb on the next window (ns/QWindows), whenever
  L·b > E + S_A and b + L·h·c₁Zb² ≤ ν·Zb.
    sumQ_of, asum_windows
  Lean 4 core plus ns/SmallSumQ, ns/QWindows.
-/
import ns.SmallSumQ
import ns.QWindows

namespace AsumReduce
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale EnstLocal
  EnstLocalGalerkin LatticeSum

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sumQ_of (ν h E SA : R) (Z A : Nat → R) (hZs : ∀ n, Le K O.toCone (K.mul ν (sumN K Z n)) E)
    (hAs : ∀ n, Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K A n)) SA) (n : Nat) :
    Le K O.toCone (sumN K (Q K ν h Z A) n) (K.add E SA) := by
  rw [SmallSumQ.sum_split]
  exact le_add' K O.toCone _ _ _ _ (hZs n) (hAs n)

end Ring

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **One bound on Σ h ν² A gives the good window starts.** -/
theorem asum_windows (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (E SA b : R) (hQnn : ∀ t, O.nn (Q K ν h (Zs K l kz a) (As K l kz a) t))
    (hZs : ∀ n, Le K O.toCone (K.mul ν (sumN K (Zs K l kz a) n)) E)
    (hAs : ∀ n, Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K (As K l kz a) n)) SA)
    (L : Nat) (hL : ¬ Le K O.toCone (K.mul (castN K L) b) (K.add E SA))
    (hbud : Le K O.toCone (K.add b (K.mul (castN K L) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb)))))
      (K.mul ν Zb))
    (m : Nat) :
    ∃ m', m < m' ∧ m' ≤ m + L ∧ ∀ t, t ≤ L → Le K O.toCone (Zs K l kz a (m' + t)) Zb :=
  QWindows.q_windows K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb a N hN hs choice
    (K.add E SA) b hQnn (sumQ_of K O ν h E SA (Zs K l kz a) (As K l kz a) hZs hAs) L hL hbud m

end Gen

end AsumReduce

#print axioms AsumReduce.sumQ_of
#print axioms AsumReduce.asum_windows
