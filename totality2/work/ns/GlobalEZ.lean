/-
  ns/GlobalEZ.lean — T37 cycle 1343 (goal G800 — done): a global, truncation-uniform enstrophy bound for large
  enstrophy and small energy·enstrophy, over an ordered field. Combine
    EnstLocalTime.local_time   Q_t ≤ 2Q_0 for t ≤ n_L, where n_L·h·c₁Zb² ≤ Q_0, νZb = 2Q_0
    EventRegU.event_reg_uniform  a good time t + 1 ≤ n + 1 with Q_{t+1+s} ≤ Q_{t+1} for all s, once 2cW ≤ ν²(n+1)hν
  with the windows matched (n_L = n + 1):
    global_ez   Q_T ≤ 2Q_0 for every T.
  The two window conditions are compatible when 2cW/ν³ ≤ Q_0/(c₁Zb²) = ν²/(4c₁Q_0), i.e. 8c·c₁·W·Q_0 ≤ ν⁵ — a
  smallness condition on energy × enstrophy (Leray's product form) rather than on the enstrophy alone; the bound
  2Q_0 is independent of the truncation.

  Lean 4 core plus ns/EventRegU, ns/EnstLocalTime, ns/DyadicModelZ (le_dest).
-/
import ns.EventRegU
import ns.EnstLocalTime

namespace GlobalEZ
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem global_ez (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
    Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) T)
      (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0)) := by
  have ⟨t, ht, _, hmono⟩ := EventRegU.event_reg_uniform K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hh0 hν0 hEs
    hstepM a N hs hneut hP hcfl h0 n htime
  have loc := fun T (hT : T ≤ n + 1) => EnstLocalTime.local_time K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb
    hh hν hν0 hZb a N hP hs choice hZ0 (n + 1) hn T hT
  have ht1 : t + 1 ≤ n + 1 := Nat.succ_le_of_lt ht
  cases Nat.lt_or_ge T (t + 1) with
  | inl hlt => exact (loc T (Nat.le_trans (Nat.le_of_lt_succ hlt) (Nat.le_succ_of_le (Nat.le_of_lt_succ ht)))).1
  | inr hge =>
    have ⟨s, hsT⟩ := DyadicModelZ.le_dest hge
    rw [← hsT]
    exact le_trans' K O.toCone _ _ _ (hmono s) (loc (t + 1) ht1).1

end Gen

end GlobalEZ

#print axioms GlobalEZ.global_ez
