/-
  ns/EventH4.lean — T37 cycle 1333 (goal G794 — done): discrete eventual H⁴ regularity for arbitrary data, over an
  ordered field. Hypotheses of EventH3.event_h3 (with κ₃ = 2c₃ι²) plus Σw3|N|² ≤ Σw3|Nl|² (w3 = w³, Leray
  projection). With c₄ = 32(27·135 + 135), B₄' = Σw·w3|a|², B₅ = Σ(w·w)w3|a|², Q₄ = νB₄' + hν²B₅: if moreover
      2·c₄ι² ≤ c₃ι²·T_4,    T_4 = (n_4 + 1)hν          (a pure-number waiting time)
  then some time t_4 has
    event_h4   c₄ι²·Q₄(t_4) ≤ ν³   and   Q₄(t_4 + s) ≤ Q₄(t_4) for every s,
  all constants independent of the truncation. Pieces: c3_ne (c₃ ≠ 0), B4form ((w·w)(w·w) = w·w3), B5_le (B₅ ≤ c_M B₄').

  Lean 4 core plus ns/EventH3K, ns/H3Step, ns/EnstH4.
-/
import ns.EventH3K
import ns.H3Step
import ns.EnstH4

namespace EventH4
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg
  EventH2 ForceH4

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include O h10 in
theorem c3_ne : EnstH3.c3 K ≠ K.zero := by
  have e : EnstH3.c3 K = K.mul (K.add (Tri4.k8 K) (K.mul (Tri4.k8 K) (EnstH3.k9 K))) (castN K 135) := by
    unfold EnstH3.c3; lib_ring
  have one := RatModel.nn_one' K O.toCone
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ one one
  have four : O.nn (K.add (K.add K.one K.one) (K.add K.one K.one)) := O.nn_add _ _ two two
  intro h0
  rw [e] at h0
  cases O.noZD _ _ h0 with
  | inl e1 =>
    have k0 := nn_sum_zero K O _ _ (EnstH3.nn8 K O) (O.nn_mul _ _ (EnstH3.nn8 K O) (EnstH3.nn9 K O)) e1
    have f0 : K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one)) = K.zero := k0
    have g0 := nn_sum_zero K O _ _ four four f0
    have t0 := nn_sum_zero K O _ _ two two g0
    exact h10 (nn_sum_zero K O _ _ one one t0)
  | inr e2 => exact cast_succ_ne K O h10 134 e2

theorem B4form (kz : I → Mode) (l : List I) (a : I → V3 R) :
    lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a p) (a p))) l
      = lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l :=
  lsum_ext K _ _ (fun p => by unfold w3; lib_ring) l

theorem B5_le (l : List I) (kz : I → Mode) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun r => K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (w3 K kz r)) (dot3 K (a r) (a r))) l)
      (K.mul (cM K M) (lsum K (fun r => K.mul (K.mul (wt K kz r) (w3 K kz r)) (dot3 K (a r) (a r))) l)) := by
  rw [← lsum_mul_left]
  apply lsum_le_mem K O
  intro r hr
  have hwr : O.nn (wt K kz r) := dot3_nn K O.toCone _
  have m := ForceSob.le_mul_right' K O.toCone (wt_le K O kz M r (hM r hr))
    (O.nn_mul _ _ (O.nn_mul _ _ hwr (O.nn_mul _ _ (O.nn_sq (wt K kz r)) hwr)) (dot3_nn K O.toCone (a r)))
  exact le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by unfold w3; lib_ring⟩ (le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, by unfold w3; lib_ring⟩)

include mul_inv h10 in
theorem event_h4 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hh0 : h ≠ K.zero) (hν0 : ν ≠ K.zero) (hι0 : ι ≠ K.zero)
    (hEs : O.nn Es)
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
    (hPw3 : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n n2 n3 n4 : Nat)
    (htime1 : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν))))
    (htime2 : Le K O.toCone (K.mul (K.add K.one K.one) (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))))
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K (n2 + 1)) (K.mul h ν))))
    (htime3 : Le K O.toCone (K.mul (K.add K.one K.one) (K.add (K.mul (EnstH3.c3 K) (K.mul ι ι)) (K.mul (EnstH3.c3 K) (K.mul ι ι))))
      (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (castN K (n3 + 1)) (K.mul h ν))))
    (htime4 : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (EnstH4.c4 K) (K.mul ι ι)))
      (K.mul (K.mul (EnstH3.c3 K) (K.mul ι ι)) (K.mul (castN K (n4 + 1)) (K.mul h ν)))) :
    ∃ t4, Le K O.toCone (K.mul (K.mul (EnstH4.c4 K) (K.mul ι ι))
        (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a t p) (a t p))) l)
          (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a t p) (a t p))) l) t4))
        (K.mul ν (K.mul ν ν)) ∧
      ∀ s, Le K O.toCone
        (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a t p) (a t p))) l)
          (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a t p) (a t p))) l) (t4 + s))
        (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a t p) (a t p))) l)
          (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a t p) (a t p))) l) t4) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have hc3 : O.nn (K.mul (EnstH3.c3 K) (K.mul ι ι)) :=
    O.nn_mul _ _ (O.nn_mul _ _ (EnstH3.nn8 K O) (O.nn_add _ _ (O.nn_mul _ _ (EnstH3.nn9 K O) n135) n135)) (O.nn_sq ι)
  have hc4 : O.nn (K.mul (EnstH4.c4 K) (K.mul ι ι)) :=
    O.nn_mul _ _ (O.nn_mul _ _ (ForceH4.nn32 K O) (O.nn_add _ _ (O.nn_mul _ _ (EnstH4.nn27 K O) n135) n135)) (O.nn_sq ι)
  have hA : ∀ t, O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l) := fun t =>
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (O.nn_sq _)) (dot3_nn K O.toCone _)) l
  have hB : ∀ t, O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l) := fun t =>
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) (dot3_nn K O.toCone _)) l
  -- stage H³: a time t3 with 2c₃ι²·Q₃(t3) ≤ ν³
  have ⟨t3, hk, _⟩ := EventH3K.event_h3_k K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hh0 hν0 hι0 hEs
    (K.add (K.mul (EnstH3.c3 K) (K.mul ι ι)) (K.mul (EnstH3.c3 K) (K.mul ι ι))) (O.nn_add _ _ hc3 hc3)
    ⟨K.mul (EnstH3.c3 K) (K.mul ι ι), hc3, rfl⟩ hstepM a N hs hneut hP hPw hPw2 hcfl h0 n n2 n3 htime1 htime2 htime3
  -- dissipated H⁴ mass after t3
  have dis := EnstDiss.enst_diss K O ν h (K.mul (EnstH3.c3 K) (K.mul ι ι)) (fun j => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) (fun j => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l)
    hν hν0 hh hc3 (fun j => hA _) (fun j => hB _)
    (fun j => H3Step.h3_step K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν a N hPw2 hs (t3 + j)) hk (n4 + 1)
  have nQ : ∀ j, O.nn (Q K ν h (fun j => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) (fun j => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) j) :=
    fun j => O.nn_add _ _ (O.nn_mul _ _ hν (hA _)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hB _))
  have hsum : Le K O.toCone (sumN K (fun j => K.mul (K.mul h (K.mul ν ν))
        (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l)) (n4 + 1))
      (K.mul (K.add K.one K.one) (Q K ν h (fun j => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) (fun j => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) 0)) := by
    rw [NSChain.sumN_mul_left K _ _ (n4 + 1)]
    exact le_trans' K O.toCone _ _ _ ⟨K.mul (K.add K.one K.one) (Q K ν h _ _ (n4 + 1)), O.nn_mul _ _ two (nQ _), by lib_ring⟩ dis
  have ⟨j, _, hj⟩ := pigeon K O _ _ n4 hsum
  have hj0 : Le K O.toCone (K.mul (castN K (n4 + 1)) (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l)))
      (K.mul (K.add K.one K.one) (Q K ν h (fun j => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) (fun j => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) 0)) := hj
  rw [B4form K kz l (a (t3 + j))] at hj0
  have hk' : Le K O.toCone (K.mul (K.add (K.mul (EnstH3.c3 K) (K.mul ι ι)) (K.mul (EnstH3.c3 K) (K.mul ι ι)))
      (Q K ν h (fun j => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) (fun j => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) 0)) (K.mul ν (K.mul ν ν)) := hk
  generalize Q K ν h (fun j => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) (fun j => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) 0 = Q1 at hj0 hk'
  -- stage H⁴ at t4 = t3 + j
  have nm4 : O.nn (K.mul (castN K (n4 + 1)) (K.mul h ν)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_mul _ _ hh hν)
  have m40 : K.mul (castN K (n4 + 1)) (K.mul h ν) ≠ K.zero := by
    intro e
    cases O.noZD _ _ e with
    | inl e1 => exact cast_succ_ne K O h10 n4 e1
    | inr e2 =>
      cases O.noZD _ _ e2 with
      | inl e3 => exact hh0 e3
      | inr e4 => exact hν0 e4
  have cm0 : K.mul (K.mul (EnstH3.c3 K) (K.mul ι ι)) (K.mul (castN K (n4 + 1)) (K.mul h ν)) ≠ K.zero := by
    intro e
    cases O.noZD _ _ e with
    | inl e1 =>
      cases O.noZD _ _ e1 with
      | inl e2 => exact c3_ne K O h10 e2
      | inr e3 =>
        cases O.noZD _ _ e3 with
        | inl e4 => exact hι0 e4
        | inr e5 => exact hι0 e5
    | inr e2 => exact m40 e2
  have hBt : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (O.nn_mul _ _ (O.nn_sq _) (hw r))) (dot3_nn K O.toCone _)) l
  have hQ4 := alg_q K O ν h (cM K M) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) hν hh hBt (B5_le K O l kz M hM (a (t3 + j))) hstepM
  have small4 := alg_cancel2 K O (K.mul (EnstH3.c3 K) (K.mul ι ι)) (K.mul (EnstH4.c4 K) (K.mul ι ι))
    (K.mul (castN K (n4 + 1)) (K.mul h ν)) ν (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) Q1 _
    hc3 hc4 nm4 hν cm0
    (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ (le_trans' K O.toCone _ _ _ hj0 ⟨K.zero, O.nn_zero, by lib_ring⟩))
    hk' htime4 hQ4
  refine ⟨t3 + j, small4, fun s => ?_⟩
  exact EnstH4.h4_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν0
    (fun s => a (t3 + j + s)) (fun s => N (t3 + j + s)) (fun s => hPw3 (t3 + j + s))
    (fun s r => hs (t3 + j + s) r) small4 s

end Gen

end EventH4

#print axioms EventH4.c3_ne
#print axioms EventH4.B4form
#print axioms EventH4.B5_le
#print axioms EventH4.event_h4
