/-
  ns/EventH2KB.lean — T37 (goal G859c2-s5h): EventH2K.h2_eventual_k (general smallness constant κ₂) with the eventual
  time bounded explicitly, as in ns/EventH2B:
    h2_eventual_kb   ∃ t₂ ≤ n + 1 + n₂ with κ₂·Q(t₂) ≤ ν³ and Q non-increasing afterwards.
  Lean 4 core plus ns/EventH2K.
-/
import ns.EventH2K

namespace EventH2KB
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg
  EventH2

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem h2_eventual_kb (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hh0 : h ≠ K.zero) (hν0 : ν ≠ K.zero) (hι0 : ι ≠ K.zero)
    (hEs : O.nn Es) (κ2 : R) (hκ2 : O.nn κ2) (hκle : Le K O.toCone (K.mul (EnstH2.cH K) (K.mul ι ι)) κ2)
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
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n n2 : Nat)
    (htime1 : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν))))
    (htime2 : Le K O.toCone (K.mul (K.add K.one K.one) κ2)
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K (n2 + 1)) (K.mul h ν)))) :
    ∃ t2, t2 ≤ n + 1 + n2 ∧ Le K O.toCone (K.mul κ2
        (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a t p) (a t p))) l)
          (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) l) t2))
        (K.mul ν (K.mul ν ν)) ∧
      ∀ s, Le K O.toCone
        (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a t p) (a t p))) l)
          (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) l) (t2 + s))
        (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a t p) (a t p))) l)
          (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) l) t2) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ t, O.nn (Zs K l kz a t) := fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hA : ∀ t, O.nn (As K l kz a t) := fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hc : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
  have c0 : K.mul (castN K 135) (K.mul ι ι) ≠ K.zero := by
    intro e
    cases O.noZD _ _ e with
    | inl e1 => exact cast_succ_ne K O h10 134 e1
    | inr e2 =>
      cases O.noZD _ _ e2 with
      | inl e3 => exact hι0 e3
      | inr e4 => exact hι0 e4
  -- stage 1: a time t1 with 2c·Q(t1) ≤ ν³
  have ⟨t, ht, hq1⟩ := good_time K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es
    (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
    hh hν hh0 hν0 hEs (O.nn_add _ _ hc hc) hstepM a N hs hneut hP hcfl h0 n htime1
  -- stage 2: dissipated H² mass after t1, then a time with small A
  have dis := EnstDiss.enst_diss K O ν h (K.mul (castN K 135) (K.mul ι ι)) (fun j => Zs K l kz a (t + 1 + j))
    (fun j => As K l kz a (t + 1 + j)) hν hν0 hh hc (fun j => hZ _) (fun j => hA _)
    (fun j => by
      have st := proj_step K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν a N hP hs (t + 1 + j)
      exact st)
    hq1 (n2 + 1)
  have nQ : ∀ j, O.nn (Q K ν h (fun j => Zs K l kz a (t + 1 + j)) (fun j => As K l kz a (t + 1 + j)) j) := fun j =>
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ _)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA _))
  have hsum : Le K O.toCone (sumN K (fun j => K.mul (K.mul h (K.mul ν ν)) (As K l kz a (t + 1 + j))) (n2 + 1))
      (K.mul (K.add K.one K.one) (Q K ν h (fun j => Zs K l kz a (t + 1 + j)) (fun j => As K l kz a (t + 1 + j)) 0)) := by
    rw [NSChain.sumN_mul_left K _ _ (n2 + 1)]
    refine le_trans' K O.toCone _ _ _ ⟨K.mul (K.add K.one K.one) (Q K ν h (fun j => Zs K l kz a (t + 1 + j)) (fun j => As K l kz a (t + 1 + j)) (n2 + 1)),
      O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (nQ _), by lib_ring⟩ dis
  have ⟨j, hjn, hj⟩ := pigeon K O _ _ n2 hsum
  -- stage 3: the H² smallness at t2 = t + 1 + j
  have nm2 : O.nn (K.mul (castN K (n2 + 1)) (K.mul h ν)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_mul _ _ hh hν)
  have m20 : K.mul (castN K (n2 + 1)) (K.mul h ν) ≠ K.zero := by
    intro e
    cases O.noZD _ _ e with
    | inl e1 => exact cast_succ_ne K O h10 n2 e1
    | inr e2 =>
      cases O.noZD _ _ e2 with
      | inl e3 => exact hh0 e3
      | inr e4 => exact hν0 e4
  have cm0 : K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K (n2 + 1)) (K.mul h ν)) ≠ K.zero := by
    intro e
    cases O.noZD _ _ e with
    | inl e1 => exact c0 e1
    | inr e2 => exact m20 e2
  have hAt := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq (wt K kz r)) (dot3_nn K O.toCone (a (t + 1 + j) r))) l
  have hQ2 := alg_q K O ν h (cM K M) (As K l kz a (t + 1 + j))
    (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a (t + 1 + j) p) (a (t + 1 + j) p))) l)
    hν hh hAt (B_le_A K O l kz M hM (a (t + 1 + j))) hstepM
  have hdd : O.nn (K.mul (EnstH2.cH K) (K.mul ι ι)) := by
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ two (RatModel.nn_one' K O.toCone)
    have c135 := RatModel.nn_cast K O.toCone 135
    have : O.nn (EnstH2.cH K) :=
      O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ three c135)) (O.nn_mul _ _ two c135)
    exact O.nn_mul _ _ this (O.nn_sq ι)
  have hj' : Le K O.toCone (K.mul (castN K (n2 + 1)) (K.mul (K.mul h (K.mul ν ν)) (As K l kz a (t + 1 + j))))
      (K.mul (K.add K.one K.one) (Q K ν h (fun j => Zs K l kz a (t + 1 + j)) (fun j => As K l kz a (t + 1 + j)) 0)) := hj
  have hq1' : Le K O.toCone (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
      (Q K ν h (fun j => Zs K l kz a (t + 1 + j)) (fun j => As K l kz a (t + 1 + j)) 0)) (K.mul ν (K.mul ν ν)) := hq1
  generalize Q K ν h (fun j => Zs K l kz a (t + 1 + j)) (fun j => As K l kz a (t + 1 + j)) 0 = Q1 at hj' hq1'
  have small2 := alg_cancel2 K O (K.mul (castN K 135) (K.mul ι ι)) κ2
    (K.mul (castN K (n2 + 1)) (K.mul h ν)) ν (As K l kz a (t + 1 + j)) Q1 _
    hc hκ2 nm2 hν cm0
    (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ (le_trans' K O.toCone _ _ _ hj' ⟨K.zero, O.nn_zero, by lib_ring⟩))
    hq1' htime2 hQ2
  have nQ2 : O.nn (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a t p) (a t p))) l)
      (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) l) (t + 1 + j)) :=
    O.nn_add _ _ (O.nn_mul _ _ hν hAt) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν))
      (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw p)) (dot3_nn K O.toCone _)) l))
  have smallH := le_trans' K O.toCone _ _ _ (le_mul_right' K O.toCone hκle nQ2) small2
  refine ⟨t + 1 + j, Nat.add_le_add (Nat.add_le_add_right (Nat.le_of_lt_succ ht) 1) (Nat.le_of_lt_succ hjn), small2, fun s => ?_⟩
  exact EnstH2.h2_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν0
    (fun s => a (t + 1 + j + s)) (fun s => N (t + 1 + j + s)) (fun s => hPw (t + 1 + j + s))
    (fun s r => hs (t + 1 + j + s) r) smallH s

end Gen

end EventH2KB

#print axioms EventH2KB.h2_eventual_kb
