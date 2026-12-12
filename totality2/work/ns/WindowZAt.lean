/-
  ns/WindowZAt.lean — T37 (goal G859c2-s3d): ns/LocalTimeLe.window_z with an arbitrary window start m instead of n·k:
  if Q(m) ≤ Qmax and Qmax + n·h·c₁Zb² ≤ ν·Zb, then Z_{m+t} ≤ Zb for every t ≤ n. With good starts (ns/GoodChain,
  goodness = Q ≤ Qmax) this gives the enstrophy hypothesis hZA of ns/WindowAt on every window of length ≤ n.
    window_z_at
  Lean 4 core plus ns/LocalTimeLe.
-/
import ns.LocalTimeLe

namespace WindowZAt
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale EnstLocal
  EnstLocalGalerkin LatticeSum

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **one Qmax at the window starts gives one Zb on every window** -/
theorem window_z_at (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (n m : Nat) (Qmax : R) (hQ : Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) m) Qmax)
    (hbud : Le K O.toCone (K.add Qmax (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb)))))
      (K.mul ν Zb))
    (t : Nat) (ht : t ≤ n) : Le K O.toCone (Zs K l kz a (m + t)) Zb :=
  LocalTimeLe.local_time_le K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb
    (fun s => a (m + s)) (fun s => N (m + s)) (fun s => hN (m + s)) (fun s r => hs (m + s) r) choice n
    (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ hQ (le_refl' K O.toCone _)) hbud) t ht

end Gen

end WindowZAt

#print axioms WindowZAt.window_z_at
