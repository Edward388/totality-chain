/-
  ns/EventH2.lean — T37 cycle 1325 (goal G792b — done): discrete eventual H² regularity for arbitrary data, over an
  ordered field. Implicit Fourier–Galerkin scheme, Leray-projected energy-neutral force (Σ|N|² ≤ Σ|Nl|² and
  Σw|N|² ≤ Σw|Nl|²), cfl_global hypotheses, step bound hν·c_M ≤ 1, h, ν, ι ≠ 0, c = 135ι², W = E_0 + hν·Z_0.
  If T_1 = (n + 1)hν and T_2 = (n_2 + 1)hν satisfy
      2·(2c·W) ≤ ν²·T_1        and        2·1080ι² ≤ c·T_2       (i.e. T_2 ≥ 16, a pure number)
  then there is a time t_2 (≤ n + 1 + n_2) with, writing Q₂ = νA + hν²B (A = Σw²|a|², B = Σw³|a|²),
    h2_eventual   1080ι²·Q₂(t_2) ≤ ν³   and   Q₂(t_2 + s) ≤ Q₂(t_2) for every s,
  so from t_2 on the H² norm stays below ν²/(1080ι²). Waiting times and bounds do not depend on the truncation.
  Pieces: alg_q (Q ≤ 2νZ from A ≤ c_M Z, hνc_M ≤ 1), alg_cancel1/2 (cancel the time factor), B_le_A (B ≤ c_M A),
  proj_step (the enstrophy step for the projected force), good_time (κ·Q_{t+1} ≤ ν³ for a general κ).

  Lean 4 core plus ns/EventRegU, ns/EnstDiss, ns/EnstH2 (h2_global, cH), ns/EnstProj.
-/
import ns.EventRegU
import ns.EnstDiss
import ns.EnstH2

namespace EventH2
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- νZ + hν²A ≤ 2νZ when A ≤ c_M·Z and hν·c_M ≤ 1 -/
theorem alg_q (ν h cm Z A : R) (hν : O.nn ν) (hh : O.nn h) (hZ : O.nn Z)
    (hA : Le K O.toCone A (K.mul cm Z)) (hs : Le K O.toCone (K.mul (K.mul h ν) cm) K.one) :
    Le K O.toCone (K.add (K.mul ν Z) (K.mul (K.mul h (K.mul ν ν)) A)) (K.mul (K.add K.one K.one) (K.mul ν Z)) := by
  have m1 := le_mul_nn K O.toCone (K.mul h (K.mul ν ν)) _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hA
  have m2 := le_mul_right' K O.toCone hs (O.nn_mul _ _ hν hZ)
  have s := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν Z))
    (le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ m2))
  · refine le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.mul ν Z) (K.mul K.one (K.mul ν Z))) K.zero = _
    lib_ring
  · lib_ring

/-- m·Z ≤ W, Q ≤ 2νZ, 2κW ≤ ν²m, m ≠ 0  ⇒  κQ ≤ ν³ -/
theorem alg_cancel1 (κ ν m Z W Qv : R) (hκ : O.nn κ) (hν : O.nn ν) (hm : O.nn m) (hm0 : m ≠ K.zero)
    (hz : Le K O.toCone (K.mul m Z) W) (hQ : Le K O.toCone Qv (K.mul (K.add K.one K.one) (K.mul ν Z)))
    (ht : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul κ W)) (K.mul (K.mul ν ν) m)) :
    Le K O.toCone (K.mul κ Qv) (K.mul ν (K.mul ν ν)) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have k1 := le_mul_nn K O.toCone (K.mul m κ) _ _ (O.nn_mul _ _ hm hκ) hQ
  have k2 := le_mul_nn K O.toCone (K.mul (K.add K.one K.one) (K.mul κ ν)) _ _ (O.nn_mul _ _ two (O.nn_mul _ _ hκ hν)) hz
  have k3 := le_mul_nn K O.toCone ν _ _ hν ht
  have key : Le K O.toCone (K.mul m (K.mul κ Qv)) (K.mul m (K.mul ν (K.mul ν ν))) := by
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ k1
      (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ k2
        (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ k3 ⟨K.zero, O.nn_zero, ?_⟩)))))
    all_goals lib_ring
  exact le_of_mul_le K O _ _ _ hm hm0 key

/-- m·(νA) ≤ 2Q₁, 2cQ₁ ≤ ν³, 2d ≤ c·m, Q₂ ≤ 2νA, c·m ≠ 0  ⇒  d·Q₂ ≤ ν³ -/
theorem alg_cancel2 (c d m ν A Q1 Q2 : R) (hc : O.nn c) (hd : O.nn d) (hm : O.nn m) (hν : O.nn ν)
    (hcm0 : K.mul c m ≠ K.zero)
    (hP : Le K O.toCone (K.mul m (K.mul ν A)) (K.add Q1 Q1))
    (hS : Le K O.toCone (K.mul (K.add c c) Q1) (K.mul ν (K.mul ν ν)))
    (hT : Le K O.toCone (K.mul (K.add K.one K.one) d) (K.mul c m))
    (hQ : Le K O.toCone Q2 (K.mul (K.add K.one K.one) (K.mul ν A))) :
    Le K O.toCone (K.mul d Q2) (K.mul ν (K.mul ν ν)) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have k1 : Le K O.toCone (K.mul c (K.mul m (K.mul ν A))) (K.mul ν (K.mul ν ν)) :=
    le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone c _ _ hc hP)
      (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ hS)
  have k2 := le_mul_nn K O.toCone (K.mul (K.mul c m) d) _ _ (O.nn_mul _ _ (O.nn_mul _ _ hc hm) hd) hQ
  have k3 := le_mul_nn K O.toCone (K.mul (K.add K.one K.one) d) _ _ (O.nn_mul _ _ two hd) k1
  have k4 := le_mul_right' K O.toCone hT (O.nn_mul _ _ hν (O.nn_sq ν))
  have key : Le K O.toCone (K.mul (K.mul c m) (K.mul d Q2)) (K.mul (K.mul c m) (K.mul ν (K.mul ν ν))) := by
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ k2
      (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ k3
        (le_trans' K O.toCone _ _ _ k4 ⟨K.zero, O.nn_zero, ?_⟩))))
    all_goals lib_ring
  exact le_of_mul_le K O _ _ _ (O.nn_mul _ _ hc hm) hcm0 key

theorem B_le_A (l : List I) (kz : I → Mode) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun r => K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) (dot3 K (a r) (a r))) l)
      (K.mul (cM K M) (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (a r) (a r))) l)) := by
  rw [← lsum_mul_left]
  apply lsum_le_mem K O
  intro r hr
  have hwr : O.nn (wt K kz r) := dot3_nn K O.toCone _
  have m := ForceSob.le_mul_right' K O.toCone (wt_le K O kz M r (hM r hr)) (O.nn_mul _ _ (O.nn_sq (wt K kz r)) (dot3_nn K O.toCone (a r)))
  exact le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ (le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, by lib_ring⟩)

include mul_inv h10 in
/-- the enstrophy step for any force whose energy is at most that of the Galerkin force -/
theorem proj_step (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r)) (s : Nat) :
    Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) (s + 1))
      (K.add (K.mul ν (Zs K l kz a s)) (K.mul (K.mul h (K.mul (castN K 135) (K.mul ι ι))) (K.mul (As K l kz a s) (Zs K l kz a s)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZn : O.nn (Zs K l kz a s) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have st := enst_step K O.toCone l h ν hh hν (wt K kz) hw (a (s + 1)) (a s) _ (hs s)
  have fu := force_uniform K O inv mul_inv h10 l kz hd h1 M hM ι (kv K kz) (a s) (a s)
  have hH : Le K O.toCone (lsum K (fun p => K.mul (K.mul (mu K kz p) (mu K kz p)) (dot3 K (a s p) (a s p))) l)
      (As K l kz a s) :=
    lsum_le K O.toCone _ _ (fun p => le_mul_right' K O.toCone (nrm4_le K O.toCone (kz p)) (dot3_nn K O.toCone _)) l
  have hb : Le K O.toCone (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a s) (a s) r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a s) (a s) r)) l)
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (As K l kz a s) (Zs K l kz a s))) := by
    have m1 := le_mul_right' K O.toCone hH (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) hZn)
    have m2 := le_mul_nn K O.toCone (K.mul ι ι) _ _ (O.nn_sq ι) m1
    have t2 := le_trans' K O.toCone _ _ _ fu m2
    have e : K.mul (K.mul ι ι) (K.mul (As K l kz a s) (K.mul (castN K 135) (Zs K l kz a s)))
        = K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (As K l kz a s) (Zs K l kz a s)) := by lib_ring
    rw [e] at t2
    exact t2
  have hb := le_trans' K O.toCone _ _ _ (hN s) hb
  have hb2 := le_mul_nn K O.toCone h _ _ hh hb
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb2)
  have e2 : K.mul h (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (As K l kz a s) (Zs K l kz a s)))
      = K.mul (K.mul h (K.mul (castN K 135) (K.mul ι ι))) (K.mul (As K l kz a s) (Zs K l kz a s)) := by lib_ring
  rw [e2] at st2
  exact st2

include mul_inv h10 in
/-- a good time for a general constant κ: κ·Q_{t+1} ≤ ν³ -/
theorem good_time (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es κ : R) (hh : O.nn h) (hν : O.nn ν) (hh0 : h ≠ K.zero) (hν0 : ν ≠ K.zero) (hEs : O.nn Es) (hκ : O.nn κ)
    (hstepM : Le K O.toCone (K.mul (K.mul h ν) (cM K M)) K.one)
    (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n : Nat)
    (htime : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul κ
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν)))) :
    ∃ t, t < n + 1 ∧ Le K O.toCone (K.mul κ (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))) (K.mul ν (K.mul ν ν)) := by
  have ⟨t, ht, hz⟩ := event_small K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 n
  have nm : O.nn (K.mul (castN K (n + 1)) (K.mul h ν)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_mul _ _ hh hν)
  have m0 : K.mul (castN K (n + 1)) (K.mul h ν) ≠ K.zero := by
    intro e
    cases O.noZD _ _ e with
    | inl e1 => exact cast_succ_ne K O h10 n e1
    | inr e2 =>
      cases O.noZD _ _ e2 with
      | inl e3 => exact hh0 e3
      | inr e4 => exact hν0 e4
  have hZ : O.nn (Zs K l kz a (t + 1)) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
  have hQ := alg_q K O ν h (cM K M) (Zs K l kz a (t + 1)) (As K l kz a (t + 1)) hν hh hZ (A_le_Z K O l kz M hM (a (t + 1))) hstepM
  refine ⟨t, ht, alg_cancel1 K O κ ν _ (Zs K l kz a (t + 1)) _ _ hκ hν nm m0 ?_ hQ htime⟩
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ hz
  show K.add (K.mul (K.mul (castN K (n + 1)) (K.mul h ν)) (Zs K l kz a (t + 1))) K.zero
    = K.mul (castN K (n + 1)) (K.mul (K.mul h ν) (Zs K l kz a (t + 1)))
  lib_ring

include mul_inv h10 in
theorem h2_eventual (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n n2 : Nat)
    (htime1 : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν))))
    (htime2 : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (EnstH2.cH K) (K.mul ι ι)))
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K (n2 + 1)) (K.mul h ν)))) :
    ∃ t2, Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι))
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
  have ⟨t, _, hq1⟩ := good_time K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es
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
  have ⟨j, _, hj⟩ := pigeon K O _ _ n2 hsum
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
  have small2 := alg_cancel2 K O (K.mul (castN K 135) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))
    (K.mul (castN K (n2 + 1)) (K.mul h ν)) ν (As K l kz a (t + 1 + j)) Q1 _
    hc hdd nm2 hν cm0
    (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ (le_trans' K O.toCone _ _ _ hj' ⟨K.zero, O.nn_zero, by lib_ring⟩))
    hq1' htime2 hQ2
  refine ⟨t + 1 + j, small2, fun s => ?_⟩
  exact EnstH2.h2_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν0
    (fun s => a (t + 1 + j + s)) (fun s => N (t + 1 + j + s)) (fun s => hPw (t + 1 + j + s))
    (fun s r => hs (t + 1 + j + s) r) small2 s

end Gen

end EventH2

#print axioms EventH2.alg_q
#print axioms EventH2.alg_cancel1
#print axioms EventH2.alg_cancel2
#print axioms EventH2.B_le_A
#print axioms EventH2.proj_step
#print axioms EventH2.good_time
#print axioms EventH2.h2_eventual
