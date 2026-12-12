/-
  ns/EventH3K.lean — T37 cycle 1331 (goal G794a): EventH3.event_h3 with a general smallness constant κ₃ ≥ c₃ι²:
  if 2κ₃ ≤ 1080ι²·T_3 (and the T_1, T_2 conditions of event_h3), some time t_3 has κ₃·(νB̃ + hν²B₄)(t_3) ≤ ν³ and
  νB̃ + hν²B₄ never increases afterwards. With κ₃ = 2c₃ι² this feeds EnstDiss at the H⁴ stage.

  Lean 4 core plus ns/EventH3.
-/
import ns.EventH3

namespace EventH3K
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg
  EventH2 EventH3

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem event_h3_k (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hh0 : h ≠ K.zero) (hν0 : ν ≠ K.zero) (hι0 : ι ≠ K.zero)
    (hEs : O.nn Es) (κ3 : R) (hκ3 : O.nn κ3) (hκle : Le K O.toCone (K.mul (EnstH3.c3 K) (K.mul ι ι)) κ3)
    (hstepM : Le K O.toCone (K.mul (K.mul h ν) (cM K M)) K.one)
    (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hPw : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))) l))
    (hPw2 : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n n2 n3 : Nat)
    (htime1 : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν))))
    (htime2 : Le K O.toCone (K.mul (K.add K.one K.one) (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))))
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K (n2 + 1)) (K.mul h ν))))
    (htime3 : Le K O.toCone (K.mul (K.add K.one K.one) κ3)
      (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (castN K (n3 + 1)) (K.mul h ν)))) :
    ∃ t3, Le K O.toCone (K.mul κ3
        (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l)
          (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l) t3))
        (K.mul ν (K.mul ν ν)) ∧
      ∀ s, Le K O.toCone
        (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l)
          (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l) (t3 + s))
        (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l)
          (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l) t3) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ two (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have ncH : O.nn (EnstH2.cH K) := O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ three n135)) (O.nn_mul _ _ two n135)
  have hd2 : O.nn (K.mul (EnstH2.cH K) (K.mul ι ι)) := O.nn_mul _ _ ncH (O.nn_sq ι)
  have hc3 : O.nn (K.mul (EnstH3.c3 K) (K.mul ι ι)) :=
    O.nn_mul _ _ (O.nn_mul _ _ (EnstH3.nn8 K O) (O.nn_add _ _ (O.nn_mul _ _ (EnstH3.nn9 K O) n135) n135)) (O.nn_sq ι)
  have hA : ∀ t, O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a t p) (a t p))) l) := fun t =>
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hB : ∀ t, O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) l) := fun t =>
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw p)) (dot3_nn K O.toCone _)) l
  -- stage H²: a time t2 with 2d₂·Q₂(t2) ≤ ν³
  have ⟨t2, hk, _⟩ := EventH2K.h2_eventual_k K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hh0 hν0 hι0 hEs
    (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))) (O.nn_add _ _ hd2 hd2)
    ⟨K.mul (EnstH2.cH K) (K.mul ι ι), hd2, rfl⟩ hstepM a N hs hneut hP hPw hcfl h0 n n2 htime1 htime2
  -- dissipated H³ mass after t2
  have dis := EnstDiss.enst_diss K O ν h (K.mul (EnstH2.cH K) (K.mul ι ι))
    (fun j => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l)
    (fun j => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l)
    hν hν0 hh hd2 (fun j => hA _) (fun j => hB _)
    (fun j => H2Step.h2_step K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν a N hPw hs (t2 + j)) hk (n3 + 1)
  have nQ : ∀ j, O.nn (Q K ν h (fun j => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l)
      (fun j => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l) j) :=
    fun j => O.nn_add _ _ (O.nn_mul _ _ hν (hA _)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hB _))
  have hsum : Le K O.toCone (sumN K (fun j => K.mul (K.mul h (K.mul ν ν))
        (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l)) (n3 + 1))
      (K.mul (K.add K.one K.one) (Q K ν h (fun j => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l)
        (fun j => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l) 0)) := by
    rw [NSChain.sumN_mul_left K _ _ (n3 + 1)]
    exact le_trans' K O.toCone _ _ _ ⟨K.mul (K.add K.one K.one) (Q K ν h _ _ (n3 + 1)), O.nn_mul _ _ two (nQ _), by lib_ring⟩ dis
  have ⟨j, _, hj⟩ := pigeon K O _ _ n3 hsum
  have hj0 : Le K O.toCone (K.mul (castN K (n3 + 1)) (K.mul (K.mul h (K.mul ν ν))
        (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l)))
      (K.mul (K.add K.one K.one) (Q K ν h (fun j => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l)
        (fun j => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l) 0)) := hj
  rw [EnstH3.Bform K kz l (a (t2 + j))] at hj0
  have hk' : Le K O.toCone (K.mul (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι)))
      (Q K ν h (fun j => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l)
        (fun j => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l) 0))
      (K.mul ν (K.mul ν ν)) := hk
  generalize Q K ν h (fun j => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l)
    (fun j => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l) 0 = Q1 at hj0 hk'
  -- stage H³ at t3 = t2 + j
  have nm3 : O.nn (K.mul (castN K (n3 + 1)) (K.mul h ν)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_mul _ _ hh hν)
  have m30 : K.mul (castN K (n3 + 1)) (K.mul h ν) ≠ K.zero := by
    intro e
    cases O.noZD _ _ e with
    | inl e1 => exact cast_succ_ne K O h10 n3 e1
    | inr e2 =>
      cases O.noZD _ _ e2 with
      | inl e3 => exact hh0 e3
      | inr e4 => exact hν0 e4
  have cm0 : K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (castN K (n3 + 1)) (K.mul h ν)) ≠ K.zero := by
    intro e
    cases O.noZD _ _ e with
    | inl e1 =>
      cases O.noZD _ _ e1 with
      | inl e2 => exact cH_ne K O h10 e2
      | inr e3 =>
        cases O.noZD _ _ e3 with
        | inl e4 => exact hι0 e4
        | inr e5 => exact hι0 e5
    | inr e2 => exact m30 e2
  have hBt := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (O.nn_sq (wt K kz r))) (dot3_nn K O.toCone (a (t2 + j) r))) l
  have hQ3 := alg_q K O ν h (cM K M)
    (lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l)
    (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l)
    hν hh hBt (B4_le K O l kz M hM (a (t2 + j))) hstepM
  have small3 := alg_cancel2 K O (K.mul (EnstH2.cH K) (K.mul ι ι)) κ3
    (K.mul (castN K (n3 + 1)) (K.mul h ν)) ν
    (lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t2 + j) p) (a (t2 + j) p))) l) Q1 _
    hd2 hκ3 nm3 hν cm0
    (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ (le_trans' K O.toCone _ _ _ hj0 ⟨K.zero, O.nn_zero, by lib_ring⟩))
    hk' htime3 hQ3
  have nB4 := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq (wt K kz r)) (O.nn_sq (wt K kz r))) (dot3_nn K O.toCone (a (t2 + j) r))) l
  have nQ3 : O.nn (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l)
      (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l) (t2 + j)) :=
    O.nn_add _ _ (O.nn_mul _ _ hν hBt) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) nB4)
  have smallH := le_trans' K O.toCone _ _ _ (le_mul_right' K O.toCone hκle nQ3) small3
  refine ⟨t2 + j, small3, fun s => ?_⟩
  exact EnstH3.h3_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν0
    (fun s => a (t2 + j + s)) (fun s => N (t2 + j + s)) (fun s => hPw2 (t2 + j + s))
    (fun s r => hs (t2 + j + s) r) smallH s

end Gen

end EventH3K

#print axioms EventH3K.event_h3_k
