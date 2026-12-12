/-
  ns/QWindows.lean — T37 (goal G859c2-s3f): good window starts with the enstrophy bound on the following window, for
  any data and truncation, under a bound on the partial sums of Q: if Σ_{t<m} Q_t ≤ S for all m, L·b > S and the
  local budget b + L·h·c₁Zb² ≤ ν·Zb holds, then after every step m there is a start m' ∈ (m, m + L] with
  Z_{m'+t} ≤ Zb for all t ≤ L (ns/GoodRun.good_next_y with Y = Q, then ns/WindowZAt.window_z_at).
    q_windows
  Lean 4 core plus ns/GoodRun, ns/WindowZAt.
-/
import ns.GoodRun
import ns.WindowZAt

namespace QWindows
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale EnstLocal
  EnstLocalGalerkin LatticeSum

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Good starts with a window of bounded enstrophy, after every step.** -/
theorem q_windows (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (S b : R) (hQnn : ∀ t, O.nn (Q K ν h (Zs K l kz a) (As K l kz a) t))
    (hS : ∀ m, Le K O.toCone (sumN K (Q K ν h (Zs K l kz a) (As K l kz a)) m) S)
    (L : Nat) (hL : ¬ Le K O.toCone (K.mul (castN K L) b) S)
    (hbud : Le K O.toCone (K.add b (K.mul (castN K L) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb)))))
      (K.mul ν Zb))
    (m : Nat) :
    ∃ m', m < m' ∧ m' ≤ m + L ∧ ∀ t, t ≤ L → Le K O.toCone (Zs K l kz a (m' + t)) Zb := by
  obtain ⟨m', e1, e2, g⟩ := GoodRun.good_next_y K O (Q K ν h (Zs K l kz a) (As K l kz a)) hQnn S b hS L hL m
  exact ⟨m', e1, e2, fun t ht => WindowZAt.window_z_at K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0
    hZb a N hN hs choice L m' b g hbud t ht⟩

end Gen

end QWindows

#print axioms QWindows.q_windows
