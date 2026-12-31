/-
  ns/EventH5.lean — T37 goal G795cnR3-L-7b (the eventual H⁵ size for arbitrary data): the |p|¹⁰ weighted sum
  B₅ = Σ w⁵|a|² (w = |k|²) that bounds the restart size T of ns/StateRestart (ns/WienerHs.t_hs) becomes small along
  every run of the implicit-viscosity Galerkin scheme, uniformly in the truncation, over an ordered field.
    h4_step      the H⁴ step Q₄(s + 1) ≤ νB₄_s + h·(c₄ι²)·B₅_s·B₄_s (from EnstH4.h4_global)
    event_h4_k   EventH4.event_h4 with a general smallness constant κ₄ ≥ c₄ι²
    event_h5     with κ₄ = 2c₄ι²: some t₄ + j (j ≤ n₅) has c₄ι²·(n₅ + 1)·hν²·B₅(t₄ + j) ≤ ν³, and Q₄ is
                 non-increasing after t₄ (EnstDiss.enst_diss with h4_step, then the pigeonhole EventSmall.pigeon)
  Lean 4 core plus ns/EventH4. Proofs by hand.
-/
import ns.EventH4

namespace EventH5
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg
  EventH2 ForceH4 EnstStepV

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **The H⁴ enstrophy step** (the step inside EnstH4.h4_global, exposed for EnstDiss at the H⁵ stage). -/
theorem h4_step (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r)) (s : Nat) :
    Le K O.toCone (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a t p) (a t p))) l) (s + 1))
      (K.add (K.mul ν (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a s p) (a s p))) l)) (K.mul (K.mul h (K.mul (EnstH4.c4 K) (K.mul ι ι))) (K.mul (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a s p) (a s p))) l) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a s p) (a s p))) l)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hw3 : ∀ r, O.nn (w3 K kz r) := fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)
  have st := enst_stepV K O.toCone l h ν hh hν (wt K kz) (w3 K kz) hw hw3 (a (s + 1)) (a s) (N s) (hs s)
  have fh := force_h4 K O inv mul_inv h10 l kz hd h1 ι (a s) (a s)
  rw [EnstH4.B5form K kz l (a s), EnstH4.B4form K kz l (a s)] at fh
  have hS0 := EnstH4.S0f_le K O inv mul_inv h10 l kz hd h1 M hM
  have hS1 := EnstH4.S1f_le K O inv mul_inv h10 l kz hd h1 M hM
  have hZB := EnstH4.Z_le_B4 K O kz h1 l (a s)
  have nB4 : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a s p) (a s p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (hw3 p)) (dot3_nn K O.toCone _)) l
  have nB5 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a s p) (a s p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw3 p)) (dot3_nn K O.toCone _)) l
  have nS1 : O.nn (lsum K (fun p => K.mul (K.mul (q5 K (ForceTwoScale.ivn K inv kz p)) (q5 K (ForceTwoScale.ivn K inv kz p))) (w3 K kz p)) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (hw3 p)) l
  have i1 := TruncRate.mm K O _ _ _ _ nS1 nB4 hS1 hZB
  have i2 := ForceSob.le_mul_right' K O.toCone hS0 nB4
  have inner := le_mul_nn K O.toCone _ _ _ (nn32 K O) (le_add' K O.toCone _ _ _ _ i1 i2)
  have b1 := le_trans' K O.toCone _ _ _ (hN s) fh
  have b2 := le_trans' K O.toCone _ _ _ b1 (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (le_mul_nn K O.toCone _ _ _ nB5 inner))
  have hb := le_mul_nn K O.toCone h _ _ hh b2
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb)
  refine le_trans' K O.toCone _ _ _ st2 ⟨K.zero, O.nn_zero, ?_⟩
  unfold EnstH4.c4
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a s p) (a s p))) l = B4
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a s p) (a s p))) l = B5
  generalize castN K 135 = c
  generalize k32 K = e32
  generalize EnstH4.k27 K = e27
  lib_ring

include mul_inv h10 in
/-- **EventH4.event_h4 with a general smallness constant κ₄ ≥ c₄ι².** -/
theorem event_h4_k (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hh0 : h ≠ K.zero) (hν0 : ν ≠ K.zero) (hι0 : ι ≠ K.zero)
    (hEs : O.nn Es) (κ4 : R) (hκ4 : O.nn κ4) (hκle : Le K O.toCone (K.mul (EnstH4.c4 K) (K.mul ι ι)) κ4)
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
    (htime4 : Le K O.toCone (K.mul (K.add K.one K.one) κ4)
      (K.mul (K.mul (EnstH3.c3 K) (K.mul ι ι)) (K.mul (castN K (n4 + 1)) (K.mul h ν)))) :
    ∃ t4, Le K O.toCone (K.mul κ4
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
  rw [EventH4.B4form K kz l (a (t3 + j))] at hj0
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
      | inl e2 => exact EventH4.c3_ne K O h10 e2
      | inr e3 =>
        cases O.noZD _ _ e3 with
        | inl e4 => exact hι0 e4
        | inr e5 => exact hι0 e5
    | inr e2 => exact m40 e2
  have hBt : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (O.nn_mul _ _ (O.nn_sq _) (hw r))) (dot3_nn K O.toCone _)) l
  have hQ4 := alg_q K O ν h (cM K M) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) hν hh hBt (EventH4.B5_le K O l kz M hM (a (t3 + j))) hstepM
  have small4 := alg_cancel2 K O (K.mul (EnstH3.c3 K) (K.mul ι ι)) κ4
    (K.mul (castN K (n4 + 1)) (K.mul h ν)) ν (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) Q1 _
    hc3 hκ4 nm4 hν cm0
    (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ (le_trans' K O.toCone _ _ _ hj0 ⟨K.zero, O.nn_zero, by lib_ring⟩))
    hk' htime4 hQ4
  have nB5j : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a (t3 + j) p) (a (t3 + j) p))) l) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_mul _ _ (O.nn_sq _) (hw r))) (dot3_nn K O.toCone _)) l
  have nQ4 : O.nn (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a t p) (a t p))) l) (t3 + j)) :=
    O.nn_add _ _ (O.nn_mul _ _ hν hBt) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) nB5j)
  have small4c : Le K O.toCone (K.mul (K.mul (EnstH4.c4 K) (K.mul ι ι)) (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a t p) (a t p))) l) (t3 + j))) (K.mul ν (K.mul ν ν)) :=
    le_trans' K O.toCone _ _ _ (ForceSob.le_mul_right' K O.toCone hκle nQ4) small4
  refine ⟨t3 + j, small4, fun s => ?_⟩
  exact EnstH4.h4_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν0
    (fun s => a (t3 + j + s)) (fun s => N (t3 + j + s)) (fun s => hPw3 (t3 + j + s))
    (fun s r => hs (t3 + j + s) r) small4c s

include mul_inv h10 in
/-- **Eventual H⁵ size.** After the H⁴ event with constant 2c₄ι² (time t₄, Q₄ non-increasing afterwards), the
H⁴ step and EnstDiss give within n₅ + 1 further steps a time t₄ + j with c₄ι²·(n₅ + 1)·hν²·B₅ ≤ ν³. -/
theorem event_h5 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n n2 n3 n4 n5 : Nat)
    (htime1 : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν))))
    (htime2 : Le K O.toCone (K.mul (K.add K.one K.one) (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))))
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K (n2 + 1)) (K.mul h ν))))
    (htime3 : Le K O.toCone (K.mul (K.add K.one K.one) (K.add (K.mul (EnstH3.c3 K) (K.mul ι ι)) (K.mul (EnstH3.c3 K) (K.mul ι ι))))
      (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (castN K (n3 + 1)) (K.mul h ν))))
    (htime4 : Le K O.toCone (K.mul (K.add K.one K.one) (K.add (K.mul (EnstH4.c4 K) (K.mul ι ι)) (K.mul (EnstH4.c4 K) (K.mul ι ι))))
      (K.mul (K.mul (EnstH3.c3 K) (K.mul ι ι)) (K.mul (castN K (n4 + 1)) (K.mul h ν)))) :
    ∃ t4 j, j < n5 + 1 ∧
      Le K O.toCone (K.mul (K.add (K.mul (EnstH4.c4 K) (K.mul ι ι)) (K.mul (EnstH4.c4 K) (K.mul ι ι))) ((Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a t p) (a t p))) l) t4))) (K.mul ν (K.mul ν ν)) ∧
      (∀ s, Le K O.toCone ((Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a t p) (a t p))) l) (t4 + s))) ((Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a t p) (a t p))) l) t4))) ∧
      Le K O.toCone (K.mul (K.mul (EnstH4.c4 K) (K.mul ι ι)) (K.mul (castN K (n5 + 1)) (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l))))
        (K.mul ν (K.mul ν ν)) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hw3 : ∀ r, O.nn (w3 K kz r) := fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have hc4 : O.nn (K.mul (EnstH4.c4 K) (K.mul ι ι)) :=
    O.nn_mul _ _ (O.nn_mul _ _ (ForceH4.nn32 K O) (O.nn_add _ _ (O.nn_mul _ _ (EnstH4.nn27 K O) n135) n135)) (O.nn_sq ι)
  have ⟨t4, hk, hmono⟩ := event_h4_k K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hh0 hν0 hι0 hEs
    (K.add (K.mul (EnstH4.c4 K) (K.mul ι ι)) (K.mul (EnstH4.c4 K) (K.mul ι ι))) (O.nn_add _ _ hc4 hc4) ⟨(K.mul (EnstH4.c4 K) (K.mul ι ι)), hc4, rfl⟩
    hstepM a N hs hneut hP hPw hPw2 hPw3 hcfl h0 n n2 n3 n4 htime1 htime2 htime3 htime4
  have hZ : ∀ j, O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l) := fun j =>
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (hw3 p)) (dot3_nn K O.toCone _)) l
  have hB : ∀ j, O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l) := fun j =>
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw3 p)) (dot3_nn K O.toCone _)) l
  have dis := EnstDiss.enst_diss K O ν h (K.mul (EnstH4.c4 K) (K.mul ι ι)) (fun j => (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l)) (fun j => (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l))
    hν hν0 hh hc4 hZ hB
    (fun j => h4_step K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν a N hPw3 hs (t4 + j)) hk (n5 + 1)
  have nQ : ∀ j, O.nn (Q K ν h (fun j => (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l)) (fun j => (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l)) j) :=
    fun j => O.nn_add _ _ (O.nn_mul _ _ hν (hZ _)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hB _))
  have hsum : Le K O.toCone (sumN K (fun j => K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l)) (n5 + 1))
      (K.mul (K.add K.one K.one) (Q K ν h (fun j => (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l)) (fun j => (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l)) 0)) := by
    rw [NSChain.sumN_mul_left K _ _ (n5 + 1)]
    exact le_trans' K O.toCone _ _ _ ⟨K.mul (K.add K.one K.one) (Q K ν h _ _ (n5 + 1)), O.nn_mul _ _ two (nQ _), by lib_ring⟩ dis
  have ⟨j, hjlt, hj⟩ := pigeon K O _ _ n5 hsum
  have hj0 : Le K O.toCone (K.mul (castN K (n5 + 1)) (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l)))
      (K.mul (K.add K.one K.one) (Q K ν h (fun j => (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l)) (fun j => (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l)) 0)) := hj
  have hk' : Le K O.toCone (K.mul (K.add (K.mul (EnstH4.c4 K) (K.mul ι ι)) (K.mul (EnstH4.c4 K) (K.mul ι ι)))
      (Q K ν h (fun j => (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l)) (fun j => (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l)) 0)) (K.mul ν (K.mul ν ν)) := hk
  generalize Q K ν h (fun j => (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l)) (fun j => (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a (t4 + j) p) (a (t4 + j) p))) l)) 0 = Q1 at hj0 hk'
  refine ⟨t4, j, hjlt, hk, hmono, ?_⟩
  exact le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ hc4 hj0)
    (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ hk')

end Gen

end EventH5

#print axioms EventH5.h4_step
#print axioms EventH5.event_h4_k
#print axioms EventH5.event_h5
