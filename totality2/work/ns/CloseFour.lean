/-
  ns/CloseFour.lean — T37 goal G795-C3L-3d-4 (second half): the window closeness of ns/CloseAssemble with the two
  cutoff terms made small. X = gⁿ·2·(Zb·S) and W = gⁿ·2·(κ₃·(L·S)) depend only on the full run a (L = abLevel(a),
  S = n·h·Ab), so ns/EpsChoose gives R′, t₁, R_b with κ₁·X ≤ 3Y and (R_b+1)⁻²·W ≤ Y; then Q_n(a − b) ≤ 4Y.
    le_add4, close_four, close_eps4
  Lean 4 core plus ns/CloseAssemble, ns/EpsChoose.
-/
import ns.CloseAssemble
import ns.EpsChoose

namespace CloseFour
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  RootYoung AgmonAbsorb AgmonCollapse EnstStep EnstStepV H2LocalUniform TruncError
  EnstGlobal ForceBilin EnstDiff ForceDiff EnstGronwall EnstLipschitz TruncDefect WeightSplit TruncCloseErr ErrEps
  EnstLocal EnstLocalGalerkin WindowClose AlphaBar CloseAssemble

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)


theorem le_add4 {x y u v : R} (hxy : Le K O.toCone x y) (huv : Le K O.toCone u v) :
    Le K O.toCone (K.add x u) (K.add y v) := by
  obtain ⟨d1, hd1, e1⟩ := hxy
  obtain ⟨d2, hd2, e2⟩ := huv
  refine ⟨K.add d1 d2, O.toCone.nn_add _ _ hd1 hd2, ?_⟩
  rw [← e1, ← e2]
  lib_ring

include mul_inv h10 in
/-- **Q_n(a − b) ≤ 4Y once κ₁·X ≤ 3Y and (R_b+1)⁻²·W ≤ Y (X, W from the full run a).** -/
theorem close_four (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
    (hgα : O.nn (K.mul νi (K.mul h (alphaBar K inv ι Rc Za Ab))))
    (Y : R) (hX3 : Le K O.toCone (K.mul (kap1 K inv ι Rb R' t1)
          (K.mul (GoodGron.gprod K (fun _ => K.add K.one (K.mul νi (K.mul h (alphaBar K inv ι Rc Za Ab)))) n)
            (K.mul (EnstLipschitz.two K) (K.mul Zb (K.mul (castN K n) (K.mul h Ab)))))) (K.add Y (K.add Y Y)))
    (hW1 : Le K O.toCone (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1)))
          (K.mul (GoodGron.gprod K (fun _ => K.add K.one (K.mul νi (K.mul h (alphaBar K inv ι Rc Za Ab)))) n)
            (K.mul (EnstLipschitz.two K) (K.mul (kap3 K ι)
              (K.mul (abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n) (K.mul (castN K n) (K.mul h Ab))))))) Y) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n) (K.add (K.add Y (K.add Y Y)) Y) := by
  have w := close_split K O inv mul_inv h10 l kz hd h1 M Mm hM hM2 Rc t0 hRM Rb R' t1 hR' ι h ν νi hh hν hν0 hνi hm
    a b ha hb hβ Zb hZb choice hZ0 n hn e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε hcE hdD hk1 hk3 hc h0 Za Ab hZa hAb hgα
  rw [abLevel_same K l kz a b h0 ν νi h ι e Zb D1 D2 D3 n] at w
  exact le_trans' K O.toCone _ _ _ w (le_add4 K O hX3 hW1)

include mul_inv h10 in
/-- **For every Y > 0 the cutoffs R′, t₁, R_b of close_four exist (X, W ≥ 0 independent of the cutoffs).** -/
theorem close_eps4 (arch : ∀ x : R, ∃ n : Nat, Le K O.toCone x (castN K n)) (ι X W Y iY : R) (hX : O.nn X)
    (hW : O.nn W) (hY : O.nn Y) (hYi : K.mul Y iY = K.one) :
    ∃ R' t1 Rb : Nat, Le K O.toCone (K.mul (kap1 K inv ι Rb R' t1) X) (K.add Y (K.add Y Y)) ∧
      Le K O.toCone (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1))) W) Y :=
  EpsChoose.eps_choose K O inv mul_inv h10 arch ι X W Y iY hX hW hY hYi

end Gen

end CloseFour

#print axioms CloseFour.le_add4
#print axioms CloseFour.close_four
#print axioms CloseFour.close_eps4
