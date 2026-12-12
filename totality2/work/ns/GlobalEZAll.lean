/-
  ns/GlobalEZAll.lean — T37 cycle 1379 (goal G813 — done): one statement for data with small energy × enstrophy,
  over an ordered field. Under the hypotheses of GlobalHolder.global_holder and νZb = 2Q_0:
    global_ez_all   Z_T ≤ Zb for every T, and ν³·Σ_r|a_{T+k,r} − a_{T,r}|² ≤ k·(2G) for all T, k,
  a truncation-uniform bound and a truncation-uniform time modulus (the Arzelà–Ascoli input). The GlobalEZ hypotheses
  are derived: c₂Zb ≤ ν² from 2c₂Zb ≤ ν², the window (n+1)hc₁Zb² ≤ Q_0 from the budget Q_0 + (n+1)hc₁Zb² ≤ νZb = 2Q_0,
  and the κ = c waiting condition from the κ = 2c one.

  Lean 4 core plus ns/GlobalEZZ, ns/GlobalHolder.
-/
import ns.GlobalEZZ
import ns.GlobalHolder

namespace GlobalEZAll
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale EnstLocal
  EnstLocalGalerkin LatticeSum CFLStep CFLGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem global_ez_all (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
    (choice2 : Le K O.toCone (K.mul (K.add (cc K ι (C2 K inv Rc t0)) (cc K ι (C2 K inv Rc t0))) Zb) (K.mul ν ν))
    (hZ0 : K.mul ν Zb = K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0))
    (n : Nat)
    (budget : Le K O.toCone (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0)
      (K.mul (castN K (n + 1)) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))) (K.mul ν Zb))
    (htime : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν)))) :
    (∀ T, Le K O.toCone (Zs K l kz a T) Zb) ∧
    (∀ T k, Le K O.toCone
      (K.mul (K.mul ν (K.mul ν ν)) (lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (T + k) r) (a T r)) (EnstDiff.sub3 K (a (T + k) r) (a T r))) l))
      (K.mul (castN K k) (K.mul (K.add K.one K.one)
        (K.add (K.mul ν (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul h ν))
            (K.mul (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) Zb) (K.mul ν ν)) Zb)))
          (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) h)
            (K.mul (K.add (K.mul ν (K.mul ν ν)) (K.mul ν (K.mul ν ν))) (K.mul ν Zb))))))) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have hc2 : O.nn (cc K ι (C2 K inv Rc t0)) := O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
    (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))
  have choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν) :=
    le_trans' K O.toCone _ _ _ ⟨K.mul (cc K ι (C2 K inv Rc t0)) Zb, O.nn_mul _ _ hc2 hZb, by lib_ring⟩ choice2
  -- (n+1)·D ≤ Q_0 from Q_0 + (n+1)D ≤ νZb = Q_0 + Q_0
  have hn : Le K O.toCone (K.mul (castN K (n + 1)) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))
      (Q K ν h (Zs K l kz a) (As K l kz a) 0) := by
    rw [hZ0] at budget
    cases budget with
    | intro d hdd =>
      refine ⟨d, hdd.1, ?_⟩
      have e := hdd.2
      generalize Q K ν h (Zs K l kz a) (As K l kz a) 0 = Q0 at e ⊢
      generalize K.mul (castN K (n + 1)) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))) = X at e ⊢
      calc K.add X d = K.add (K.neg Q0) (K.add (K.add Q0 X) d) := by lib_ring
        _ = K.add (K.neg Q0) (K.add Q0 Q0) := by rw [e]
        _ = Q0 := by lib_ring
  have hc : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
  have hW : O.nn (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) :=
    O.nn_add _ _ (lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone _) l)
      (O.nn_mul _ _ (O.nn_mul _ _ hh hν) (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l))
  have htime1 : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.mul (castN K 135) (K.mul ι ι))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν))) :=
    le_trans' K O.toCone _ _ _ ⟨K.mul (K.add K.one K.one) (K.mul (K.mul (castN K 135) (K.mul ι ι))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))),
      O.nn_mul _ _ two (O.nn_mul _ _ hc hW), by lib_ring⟩ htime
  exact ⟨fun T => GlobalEZZ.global_ez_Z K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Es Zb hh hν hh0 hν0 hEs hZb
      hstepM a N hs hneut hP hcfl h0 choice hZ0 n hn htime1 T,
    fun T k => GlobalHolder.global_holder K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Es Zb hh hν hh0 hν0 hEs hZb
      hstepM a N hs hneut hP hcfl h0 choice2 n budget htime T k⟩

end Gen

end GlobalEZAll

#print axioms GlobalEZAll.global_ez_all
