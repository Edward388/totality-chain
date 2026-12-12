/-
  ns/GlobalEZD.lean — T37 cycle 1351 (goal G802 — done): bounded for all time and eventually exponentially decaying,
  for data with small energy × enstrophy, over an ordered field. Under the hypotheses of GlobalEZ.global_ez and the
  waiting-time condition of EventDecay (4c·W ≤ ν²·T₂, T₂ = (n₂ + 1)hν):
    global_ez_decay   Q_T ≤ 2Q_0 for every T, and some t ≤ n₂ has 2c·Q_{t+1} ≤ ν³ and
                      (2 + 2hν)ˢ·Q_{t+1+s} ≤ (2 + hν)ˢ·Q_{t+1} for every s,
  all constants independent of the truncation.

  Lean 4 core plus ns/GlobalEZ, ns/EventDecay.
-/
import ns.GlobalEZ
import ns.EventDecay

namespace GlobalEZD
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem global_ez_decay (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
    (n n2 : Nat)
    (hn : Le K O.toCone (K.mul (castN K (n + 1)) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb))))
      (Q K ν h (Zs K l kz a) (As K l kz a) 0))
    (htime : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.mul (castN K 135) (K.mul ι ι))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν))))
    (htime2 : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n2 + 1)) (K.mul h ν)))) :
    (∀ T, Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) T)
      (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0))) ∧
    ∃ t, t < n2 + 1 ∧
      Le K O.toCone (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))) (K.mul ν (K.mul ν ν)) ∧
      ∀ s, Le K O.toCone (K.mul (pw K (K.add (K.add K.one K.one) (K.add (K.mul h ν) (K.mul h ν))) s)
          (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1 + s)))
        (K.mul (pw K (K.add (K.add K.one K.one) (K.mul h ν)) s) (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))) :=
  ⟨fun T => GlobalEZ.global_ez K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Es Zb hh hν hh0 hν0 hEs hZb hstepM a N
      hs hneut hP hcfl h0 choice hZ0 n hn htime T,
    EventDecay.event_decay K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hh0 hν0 hEs hstepM a N hs hneut hP hcfl h0
      n2 htime2⟩

end Gen

end GlobalEZD

#print axioms GlobalEZD.global_ez_decay
