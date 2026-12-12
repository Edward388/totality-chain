/-
  ns/CloseAssemble.lean — T37 goal G795-C3L-3d-4 (first half): ns/WindowClose with the cutoff-free inputs of
  ns/StartSame and ns/AlphaBar put in. If the truncated run starts at the datum of the full run (b₀ = a₀), the
  levels Z_t(a) ≤ Za and A_t(b) ≤ Ab hold for every t, and g = 1 + ν⁻¹·h·ᾱ(Za, Ab), then
      Q_n(a − b) ≤ κ₁(R_b, R′, t₁)·X + (R_b + 1)⁻²·W,
      X = gⁿ·2·(Zb·S),  W = gⁿ·2·(κ₃·(L·S)),  S = n·(h·Ab),  L = abLevel(b),
  so that ns/EpsChoose can make both terms small by one choice of R′, t₁, R_b.
    abLevel_same, close_split
  Lean 4 core plus ns/StartSame, ns/AlphaBar, ns/ForceAgmon.
-/
import ns.StartSame
import ns.AlphaBar
import ns.ForceAgmon

namespace CloseAssemble
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  RootYoung AgmonAbsorb AgmonCollapse EnstStep EnstStepV H2LocalUniform TruncError
  EnstGlobal ForceBilin EnstDiff ForceDiff EnstGronwall EnstLipschitz TruncDefect WeightSplit TruncCloseErr ErrEps
  EnstLocal EnstLocalGalerkin WindowClose AlphaBar

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- **The level L = abLevel(b) is that of the full run when b₀ = a₀.** -/
theorem abLevel_same (l : List I) (kz : I → Mode) (a b : Nat → I → V3 R) (h0 : ∀ p, b 0 p = a 0 p)
    (ν νi h ι e Zb D1 D2 D3 : R) (n : Nat) :
    abLevel K l kz b ν νi h ι e Zb D1 D2 D3 n = abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n := by
  have hA : ForceAbsorb.As K kz l (b 0) = ForceAbsorb.As K kz l (a 0) :=
    ForceAgmon.lsum_congr_mem K _ _ l (fun x _ => by
      show K.mul (K.mul (wt K kz x) (wt K kz x)) (dot3 K (b 0 x) (b 0 x))
        = K.mul (K.mul (wt K kz x) (wt K kz x)) (dot3 K (a 0 x) (a 0 x))
      rw [h0 x])
  have hB : ForceAbsorb.Bs K kz l (b 0) = ForceAbsorb.Bs K kz l (a 0) :=
    ForceAgmon.lsum_congr_mem K _ _ l (fun x _ => by
      show K.mul (K.mul (K.mul (wt K kz x) (wt K kz x)) (wt K kz x)) (dot3 K (b 0 x) (b 0 x))
        = K.mul (K.mul (K.mul (wt K kz x) (wt K kz x)) (wt K kz x)) (dot3 K (a 0 x) (a 0 x))
      rw [h0 x])
  show K.mul νi (K.add (K.add (K.mul ν (ForceAbsorb.As K kz l (b 0))) (K.mul (K.mul h (cE K ι e))
      (ForceAbsorb.Bs K kz l (b 0)))) (K.mul (castN K n) (K.mul h (dD K ι Zb D1 D2 D3))))
    = K.mul νi (K.add (K.add (K.mul ν (ForceAbsorb.As K kz l (a 0))) (K.mul (K.mul h (cE K ι e))
      (ForceAbsorb.Bs K kz l (a 0)))) (K.mul (castN K n) (K.mul h (dD K ι Zb D1 D2 D3))))
  rw [hA, hB]

include mul_inv h10 in
/-- **Window closeness split into the two cutoff terms, with Q₀ = 0, S = n·h·Ab and g from ᾱ.** -/
theorem close_split (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M Mm : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (hM2 : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (Rb R' t1 : Nat) (hR' : R' ≤ M)
    (ι h ν νi : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hνi : O.nn νi) (hm : K.mul νi ν = K.one)
    (a b : Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (hβ : ∀ t, Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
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
    (hk1 : O.nn (kap1 K inv ι Rb R' t1)) (hk3 : O.nn (kap3 K ι))
    (hc : O.nn (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb)
      (K.mul (kap3 K ι) (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1)))
        (abLevel K l kz b ν νi h ι e Zb D1 D2 D3 n)))))
    -- the cutoff-free inputs
    (h0 : ∀ p, b 0 p = a 0 p) (Za Ab : R) (hZa : ∀ t, Le K O.toCone (Zs K l kz a t) Za)
    (hAb : ∀ t, Le K O.toCone (As K l kz b t) Ab)
    (hgα : O.nn (K.mul νi (K.mul h (alphaBar K inv ι Rc Za Ab)))) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.add (K.mul (kap1 K inv ι Rb R' t1)
          (K.mul (GoodGron.gprod K (fun _ => K.add K.one (K.mul νi (K.mul h (alphaBar K inv ι Rc Za Ab)))) n)
            (K.mul (EnstLipschitz.two K) (K.mul Zb (K.mul (castN K n) (K.mul h Ab))))))
        (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1)))
          (K.mul (GoodGron.gprod K (fun _ => K.add K.one (K.mul νi (K.mul h (alphaBar K inv ι Rc Za Ab)))) n)
            (K.mul (EnstLipschitz.two K) (K.mul (kap3 K ι)
              (K.mul (abLevel K l kz b ν νi h ι e Zb D1 D2 D3 n) (K.mul (castN K n) (K.mul h Ab)))))))) := by
  have hg1 : Le K O.toCone K.one (K.add K.one (K.mul νi (K.mul h (alphaBar K inv ι Rc Za Ab)))) :=
    ⟨_, hgα, rfl⟩
  have hαg1 : ∀ t, Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t)))
      (K.mul ν (K.add K.one (K.mul νi (K.mul h (alphaBar K inv ι Rc Za Ab))))) := fun t =>
    g_of_alpha K O ν νi h _ _ hm hh (alpha_le K O inv mul_inv h10 ι Rc l kz a b t Za Ab (hZa t) (hAb t))
  have hSA1 := StartSame.sa_level K O l kz h Ab hh b n (fun t _ => hAb t)
  have w := window_close K O inv mul_inv h10 l kz hd h1 M Mm hM hM2 Rc t0 hRM Rb R' t1 hR' ι h ν νi (K.add K.one (K.mul νi (K.mul h (alphaBar K inv ι Rc Za Ab)))) hh hν hν0 hνi hm a b ha hb hβ hg1 hαg1 Zb hZb choice hZ0 n hn e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε hcE hdD (K.mul (castN K n) (K.mul h Ab)) hk1 hk3 hSA1 hc
  rw [StartSame.q0_same K l kz ν h a b h0] at w
  refine le_trans' K O.toCone _ _ _ w ⟨K.zero, O.nn_zero, ?_⟩
  lib_ring

end Gen

end CloseAssemble

#print axioms CloseAssemble.abLevel_same
#print axioms CloseAssemble.close_split
