/-
  ns/WindowClose.lean — T37 (goal G795-C3L-3c-5): the window closeness of the full and the truncated Galerkin runs,
  with constants independent of the cutoff, over an ordered field. On the window of LocalFilter.local_filter
  (n·h·c₁Zb² ≤ Q₀, νZb = 2Q₀) the truncated run b has Z_t(b) ≤ Zb; H2Filter.h2_filter then gives
      νA_t + hεB_t ≤ νA_0 + hεB_0 + t·h·D   (t ≤ n),
  so A_t(b) ≤ Ab = ν⁻¹(νA_0 + hεB_0 + n·h·D) (level_of_en), and TailA.close_tail yields
      Q_n(a − b) ≤ gⁿ·(Q_0(a − b) + 2(κ₁·Zb + κ₃(R_b + 1)⁻²·Ab)·S_A).
  Zb, Ab and the window length depend on the data at t = 0, ν, h and the cutoff-free constants only.
    level_of_en   an energy bound at every t ≤ n gives the level A_t ≤ ν⁻¹(En₀ + n·h·D)
    window_close  the assembled closeness statement
  Lean 4 core plus ns/H2Filter, ns/TailA, ns/ShellBound, ns/VarChainS, ns/Riccati.
-/
import ns.H2Filter
import ns.TailA
import ns.ShellBound
import ns.VarChainS
import ns.Riccati

namespace WindowClose
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  RootYoung AgmonAbsorb AgmonCollapse EnstStep EnstStepV H2LocalUniform TruncError
  EnstGlobal ForceBilin EnstDiff ForceDiff EnstGronwall EnstLipschitz TruncDefect WeightSplit TruncCloseErr ErrEps
  EnstLocal EnstLocalGalerkin

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- **An energy bound at t gives the level of A_t.** -/
theorem level_of_en (ν νi h c D : R) (A B : Nat → R) (hνi : O.nn νi) (hm : K.mul νi ν = K.one)
    (hh : O.nn h) (hc : O.nn c) (hB : ∀ s, O.nn (B s)) (hD : O.nn D) (n t : Nat) (ht : t ≤ n)
    (hE : Le K O.toCone (H2Linear.En K ν h c A B t)
      (K.add (H2Linear.En K ν h c A B 0) (K.mul (castN K t) (K.mul h D)))) :
    Le K O.toCone (A t) (K.mul νi (K.add (H2Linear.En K ν h c A B 0) (K.mul (castN K n) (K.mul h D)))) := by
  have s1 : Le K O.toCone (K.mul ν (A t)) (H2Linear.En K ν h c A B t) :=
    ShellBound.le_add_nn K O.toCone _ _ _ (H2Linear.le_eq K O _ _ rfl) (O.nn_mul _ _ (O.nn_mul _ _ hh hc) (hB t))
  have hhD : O.nn (K.mul h D) := O.nn_mul _ _ hh hD
  have s3a : Le K O.toCone (K.mul (K.mul h D) (castN K t)) (K.mul (K.mul h D) (castN K n)) :=
    le_mul_nn K O.toCone _ _ _ hhD (VarChainS.castN_le K O t n ht)
  have e1 : K.mul (castN K t) (K.mul h D) = K.mul (K.mul h D) (castN K t) := by
    generalize castN K t = x
    generalize K.mul h D = y
    lib_ring
  have e2 : K.mul (K.mul h D) (castN K n) = K.mul (castN K n) (K.mul h D) := by
    generalize castN K n = x
    generalize K.mul h D = y
    lib_ring
  have s3b : Le K O.toCone (K.mul (castN K t) (K.mul h D)) (K.mul (castN K n) (K.mul h D)) := by
    rw [e1, ← e2]; exact s3a
  have s3 := Riccati.le_add K O.toCone _ _ _ _ (H2Linear.le_eq K O (H2Linear.En K ν h c A B 0) _ rfl) s3b
  have s4 := le_trans' K O.toCone _ _ _ (le_trans' K O.toCone _ _ _ s1 hE) s3
  have s5 := le_mul_nn K O.toCone _ _ _ hνi s4
  have e3 : K.mul νi (K.mul ν (A t)) = A t := by
    have e : K.mul νi (K.mul ν (A t)) = K.mul (K.mul νi ν) (A t) := by
      generalize A t = x
      lib_ring
    rw [e, hm]
    generalize A t = x
    lib_ring
  rw [e3] at s5
  exact s5

/-- The ε-coefficient of h2_filter. -/
def cE (ι e : R) : R :=
  K.mul (K.mul ι ι) (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) e)
    (K.mul (k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))

/-- The rate D of h2_filter. -/
def dD (ι Zb D1 D2 D3 : R) : R :=
  K.mul (K.mul ι ι)
    (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) (K.add D1 (K.mul (c3 K (castN K 2)) (K.mul Zb Zb))))
      (K.mul (k2 K (castN K 9) (castN K 108)) (K.add D2 (K.mul (castN K 2) D3))))

/-- The H² level Ab = ν⁻¹(νA_0 + hεB_0 + n·h·D) of the truncated run on the window. -/
def abLevel (l : List I) (kz : I → Mode) (b : Nat → I → V3 R) (ν νi h ι e Zb D1 D2 D3 : R) (n : Nat) : R :=
  K.mul νi (K.add (H2Linear.En K ν h (cE K ι e) (fun s => ForceAbsorb.As K kz l (b s))
      (fun s => ForceAbsorb.Bs K kz l (b s)) 0)
    (K.mul (castN K n) (K.mul h (dD K ι Zb D1 D2 D3))))

include mul_inv h10 in
/-- **Window closeness of the full and the truncated runs, with cutoff-independent constants.** -/
theorem window_close (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M Mm : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (hM2 : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (Rb R' t1 : Nat) (hR' : R' ≤ M)
    (ι h ν νi g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hνi : O.nn νi) (hm : K.mul νi ν = K.one)
    (a b : Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (hβ : ∀ t, Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    -- the window (LocalFilter)
    (Zb : R) (hZb : O.nn Zb)
    (choice : Le K O.toCone (K.mul (cc K ι (EnstLocalGalerkin.C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (hZ0 : K.mul ν Zb = K.add (Q K ν h (Zs K l kz b) (As K l kz b) 0) (Q K ν h (Zs K l kz b) (As K l kz b) 0))
    (n : Nat) (hn : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb))))
      (Q K ν h (Zs K l kz b) (As K l kz b) 0))
    -- the H² step (H2Filter)
    (e D1 D2 D3 : R) (he : O.nn e) (hD1 : O.nn D1) (hD2 : O.nn D2) (hD3 : O.nn D3)
    (H1 : Le K O.toCone (K.mul (c3 K (castN K 16)) (q5 K Zb)) (K.mul (c3 K (castN K 9)) (K.mul (four K) (K.mul (c3 K e) D1))))
    (H2 : Le K O.toCone (K.mul (castN K 16) (q5 K Zb)) (K.mul (castN K 9) (K.mul (four K) (K.mul (c3 K e) D2))))
    (H3 : Le K O.toCone (c3 K Zb) (K.mul (four K) (K.mul e D3)))
    (hε : Le K O.toCone (cE K ι e) (K.mul ν ν))
    (hcE : O.nn (cE K ι e)) (hdD : O.nn (dD K ι Zb D1 D2 D3))
    -- the closeness constants (TailA)
    (SA : R) (hk1 : O.nn (kap1 K inv ι Rb R' t1)) (hk3 : O.nn (kap3 K ι))
    (hSA : Le K O.toCone (sumN K (fun t => K.mul h (As K l kz b t)) n) SA)
    (hc : O.nn (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb)
      (K.mul (kap3 K ι) (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1)))
        (abLevel K l kz b ν νi h ι e Zb D1 D2 D3 n))))) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (K.mul (EnstLipschitz.two K) (K.mul (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb)
          (K.mul (kap3 K ι) (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1)))
            (abLevel K l kz b ν νi h ι e Zb D1 D2 D3 n)))) SA)))) := by
  have hloc : ∀ t, t ≤ n → Le K O.toCone (Zs K l kz b t) Zb := fun t ht =>
    LocalFilter.local_filter K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb (lowB Rb kz) b
      hb choice hZ0 n hn t ht
  have nB : ∀ s, O.nn (ForceAbsorb.Bs K kz l (b s)) := fun s =>
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) (dot3_nn K O.toCone _)) l
  have hlev : ∀ t, t < n → Le K O.toCone (As K l kz b t) (abLevel K l kz b ν νi h ι e Zb D1 D2 D3 n) := fun t ht =>
    level_of_en K O ν νi h (cE K ι e) (dD K ι Zb D1 D2 D3) (fun s => ForceAbsorb.As K kz l (b s))
      (fun s => ForceAbsorb.Bs K kz l (b s)) hνi hm hh hcE nB hdD n t (Nat.le_of_lt ht)
      (H2Filter.h2_filter K O inv mul_inv h10 l kz hd h1 Mm hM2 ι h ν hh hν (lowB Rb kz) b hb Zb e D1 D2 D3
        hZb he hD1 hD2 hD3 H1 H2 H3 hε t (fun s hs => hloc s (Nat.le_of_lt (Nat.lt_trans hs ht))))
  exact TailA.close_tail K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM Rb R' t1 hR' ι h ν g hh hν hν0 a b ha hb hβ
    hg hαg Zb _ SA n hk1 hk3 (fun t ht => hloc t (Nat.le_of_lt ht)) hlev hSA hc

end Gen

end WindowClose

#print axioms WindowClose.level_of_en
#print axioms WindowClose.window_close
