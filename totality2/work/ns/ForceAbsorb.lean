/-
  ns/ForceAbsorb.lean — T37 (goal G859c2b2, piece d3): the H¹-weighted Galerkin force absorbed into the H³ norm,
  uniform in the truncation, over an ordered field. For integer modes (nonzero, distinct on l, |k|_∞ ≤ Mm + 2) and
  any e₁, D₁, e₂, D₂, e₃, D₃ ≥ 0 with 16³Z⁵ ≤ 9³·4e₁³D₁, 16Z⁵ ≤ 9·4e₂³D₂, Z³ ≤ 4e₃D₃:
    force_absorb   Σ_r w_r|N_r(a,a)|² ≤ ι²·(k₁(e₁B + D₁ + 8Z²) + k₂(e₂B + D₂ + 2(e₃B + D₃))),
  Z = Σw|a|², B = Σw³|a|². The cut Kc is chosen by CutChoose (B ≤ 9(Kc+2)⁴Z, and Kc = 0 or 9(Kc+1)⁴Z ≤ B);
  ForceAgmonW and AgmonCollapse give ι²(k₁x³Z² + k₂xZA); AgmonAbsorb bounds both terms (A² ≤ ZB by WeightedJensen).
  With e's small this is Σw|N|² ≤ εB + C(ε)(Z⁵ + Z³ + Z²): the H² step closes with an additive constant (G859c2c).

  Lean 4 core plus ns/ForceAgmonW, ns/CutChoose, ns/AgmonCollapse, ns/WeightedJensen.
-/
import ns.ForceAgmonW
import ns.CutChoose
import ns.AgmonCollapse
import ns.WeightedJensen

namespace ForceAbsorb
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4 ForceAgmon ForceAgmonW AbelCount
  RootYoung AgmonAbsorb AgmonCollapse CutChoose

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def Zs (kz : I → Mode) (l : List I) (a : I → V3 R) : R := lsum K (fun p => K.mul (wt K kz p) (dot3 K (a p) (a p))) l
def As (kz : I → Mode) (l : List I) (a : I → V3 R) : R :=
  lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a p) (a p))) l
def Bs (kz : I → Mode) (l : List I) (a : I → V3 R) : R :=
  lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a p) (a p))) l

include O in
theorem ne_c3 (y : R) (hy : y ≠ K.zero) : c3 K y ≠ K.zero := by
  intro h
  cases O.noZD _ _ h with
  | inl h2 => cases O.noZD _ _ h2 with
    | inl h3 => exact hy h3
    | inr h3 => exact hy h3
  | inr h2 => exact hy h2

theorem e16 : castN K 16 = q4 K (K.add K.one K.one) := by
  have e : castN K 16 = K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one
      (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one
      (K.add K.one (K.zero)))))))))))))))) := rfl
  rw [e]; unfold q4; lib_ring

include h10 in
/-- A² ≤ ZB (weighted Cauchy–Schwarz) -/
theorem a_sq (kz : I → Mode) (l : List I) (a : I → V3 R) :
    Le K O.toCone (K.mul (As K kz l a) (As K kz l a)) (K.mul (Zs K kz l a) (Bs K kz l a)) := by
  have W : Le K O.toCone
      (K.add (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (dot3 K (a p) (a p))) (wt K kz p)) l)
          (lsum K (fun p => K.mul (K.mul (wt K kz p) (dot3 K (a p) (a p))) (wt K kz p)) l))
        (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (dot3 K (a p) (a p))) (wt K kz p)) l)
          (lsum K (fun p => K.mul (K.mul (wt K kz p) (dot3 K (a p) (a p))) (wt K kz p)) l)))
      (K.add (K.mul (Zs K kz l a)
          (lsum K (fun p => K.mul (K.mul (wt K kz p) (dot3 K (a p) (a p))) (K.mul (wt K kz p) (wt K kz p))) l))
        (K.mul (Zs K kz l a)
          (lsum K (fun p => K.mul (K.mul (wt K kz p) (dot3 K (a p) (a p))) (K.mul (wt K kz p) (wt K kz p))) l))) :=
    WeightedJensen.wcs2 K O.toCone (fun p => K.mul (wt K kz p) (dot3 K (a p) (a p))) (wt K kz) l
      (fun p => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _))
  have eA : lsum K (fun p => K.mul (K.mul (wt K kz p) (dot3 K (a p) (a p))) (wt K kz p)) l = As K kz l a :=
    lsum_ext K _ _ (fun p => by lib_ring) l
  have eB : lsum K (fun p => K.mul (K.mul (wt K kz p) (dot3 K (a p) (a p))) (K.mul (wt K kz p) (wt K kz p))) l
      = Bs K kz l a := lsum_ext K _ _ (fun p => by lib_ring) l
  rw [eA, eB] at W
  have e2 : castN K 2 = K.add K.one K.one := by show K.add K.one (K.add K.one K.zero) = _; lib_ring
  have W' : Le K O.toCone (K.mul (castN K 2) (K.mul (As K kz l a) (As K kz l a)))
      (K.mul (castN K 2) (K.mul (Zs K kz l a) (Bs K kz l a))) := by
    rw [e2]
    have x1 : K.mul (K.add K.one K.one) (K.mul (As K kz l a) (As K kz l a))
        = K.add (K.mul (As K kz l a) (As K kz l a)) (K.mul (As K kz l a) (As K kz l a)) := by lib_ring
    have x2 : K.mul (K.add K.one K.one) (K.mul (Zs K kz l a) (Bs K kz l a))
        = K.add (K.mul (Zs K kz l a) (Bs K kz l a)) (K.mul (Zs K kz l a) (Bs K kz l a)) := by unfold Zs Bs; lib_ring
    rw [x1, x2]; exact W
  exact EnstGlobal.le_of_mul_le K O _ _ _ (RatModel.nn_cast K O.toCone 2) (GoodModesQ.cast_succ_ne K O h10 1) W'

/-- B ≤ 9(Mm+2)⁴Z for |k|_∞ ≤ Mm + 2 -/
theorem b_le (kz : I → Mode) (l : List I) (a : I → V3 R) (Mm : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2) :
    Pc K O (Zs K kz l a) (Bs K kz l a) Mm := by
  unfold Pc Bs Zs
  rw [← lsum_mul_left, ← lsum_mul_left]
  apply lsum_le_on K O
  intro p hp
  have hw := dot_le_3nrm K O (kz p)
  have c := RatModel.cast_mono K O.toCone _ _ (hM p hp)
  have s := EnstLocal.sq_mono K O _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_cast K O.toCone _) c
  have s3 := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ s s) s
  have w3 := le_trans' K O.toCone _ _ _ hw s3
  have hwn : O.nn (wt K kz p) := dot3_nn K O.toCone _
  have n3 : O.nn (K.add (K.add (K.mul (castN K (Mm + 2)) (castN K (Mm + 2))) (K.mul (castN K (Mm + 2)) (castN K (Mm + 2))))
      (K.mul (castN K (Mm + 2)) (castN K (Mm + 2)))) :=
    O.nn_add _ _ (O.nn_add _ _ (O.nn_sq _) (O.nn_sq _)) (O.nn_sq _)
  have w2 := EnstLocal.sq_mono K O _ _ hwn n3 w3
  have hd : O.nn (K.mul (wt K kz p) (dot3 K (a p) (a p))) := O.nn_mul _ _ hwn (dot3_nn K O.toCone _)
  have w4 := ForceSob.le_mul_right' K O.toCone w2 hd
  have e9 : castN K 9 = K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one
      (K.add K.one (K.add K.one K.zero)))))))) := rfl
  refine le_trans' K O.toCone _ _ _ ?_ (le_trans' K O.toCone _ _ _ w4 ?_)
  · apply ForceAgmonW.le_eq K O
    show K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a p) (a p)) = _
    lib_ring
  · apply ForceAgmonW.le_eq K O
    show _ = K.mul (castN K 9) (K.mul (p4 K (castN K (Mm + 2))) (K.mul (wt K kz p) (dot3 K (a p) (a p))))
    rw [e9]; unfold p4; lib_ring

include mul_inv h10 in
/-- **The H¹-weighted force absorbed into B.** -/
theorem force_absorb (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (a : I → V3 R) (Mm : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2)
    (e1 D1 e2 D2 e3 D3 : R) (he1 : O.nn e1) (hD1 : O.nn D1) (he2 : O.nn e2) (hD2 : O.nn D2)
    (he3 : O.nn e3) (hD3 : O.nn D3)
    (H1 : Le K O.toCone (K.mul (c3 K (castN K 16)) (q5 K (Zs K kz l a)))
      (K.mul (c3 K (castN K 9)) (K.mul (four K) (K.mul (c3 K e1) D1))))
    (H2 : Le K O.toCone (K.mul (castN K 16) (q5 K (Zs K kz l a)))
      (K.mul (castN K 9) (K.mul (four K) (K.mul (c3 K e2) D2))))
    (H3 : Le K O.toCone (c3 K (Zs K kz l a)) (K.mul (four K) (K.mul e3 D3))) :
    Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r))) l)
      (K.mul (K.mul ι ι)
        (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) (K.add (K.add (K.mul e1 (Bs K kz l a)) D1) (K.mul (c3 K (castN K 2)) (K.mul (Zs K kz l a) (Zs K kz l a)))))
          (K.mul (k2 K (castN K 9) (castN K 108)) (K.add (K.add (K.mul e2 (Bs K kz l a)) D2) (K.mul (castN K 2) (K.add (K.mul e3 (Bs K kz l a)) D3)))))) := by
  have nZ : O.nn (Zs K kz l a) := lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
  have nA : O.nn (As K kz l a) := lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have nB : O.nn (Bs K kz l a) :=
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) (dot3_nn K O.toCone _)) l
  have hAZB := a_sq K O h10 kz l a
  have ⟨Kc, hKc, hP, hQ⟩ := cut_choose K O (Zs K kz l a) (Bs K kz l a) Mm (b_le K O kz l a Mm hM)
  have F := force_agmonW K O inv mul_inv h10 l kz hd h1 ι a a Kc (Mm + 1) (Nat.succ_le_succ hKc) hM
  have Cl := collapse K O (castN K 3) (castN K 9) (castN K 108) (RatModel.nn_cast K O.toCone 3)
    (RatModel.nn_cast K O.toCone 9) (RatModel.nn_cast K O.toCone 108) ι (Zs K kz l a) (As K kz l a) (Bs K kz l a) (castN K (Kc + 2)) (castN K (Kc + 1))
    (iv K inv (Kc + 2)) nZ nA nB (RatModel.nn_cast K O.toCone _) (RatModel.nn_cast K O.toCone _)
    (RatModel.cast_mono K O.toCone _ _ (Nat.le_succ _)) (iv_mul K O inv mul_inv h10 (Kc + 1)) hP
  have F2 := le_trans' K O.toCone _ _ _ F Cl
  have nE1 : O.nn (K.add (K.mul e1 (Bs K kz l a)) D1) := O.nn_add _ _ (O.nn_mul _ _ he1 nB) hD1
  have nE2 : O.nn (K.add (K.mul e2 (Bs K kz l a)) D2) := O.nn_add _ _ (O.nn_mul _ _ he2 nB) hD2
  have n2 : O.nn (castN K 2) := RatModel.nn_cast K O.toCone 2
  have n9 : castN K 9 ≠ K.zero := GoodModesQ.cast_succ_ne K O h10 8
  -- the term x·Z·A at x = 2 and the bound of Z·A
  have za := absorb2 K O (K.mul (Zs K kz l a) (As K kz l a)) (Zs K kz l a) (Bs K kz l a) e3 D3 nB he3 hD3
    (za_sq K O (Zs K kz l a) (As K kz l a) (Bs K kz l a) hAZB) H3
  have hT : Le K O.toCone (K.mul (c3 K (castN K (Kc + 2))) (K.mul (Zs K kz l a) (Zs K kz l a)))
        (K.add (K.add (K.mul e1 (Bs K kz l a)) D1) (K.mul (c3 K (castN K 2)) (K.mul (Zs K kz l a) (Zs K kz l a))))
      ∧ Le K O.toCone (K.mul (castN K (Kc + 2)) (K.mul (Zs K kz l a) (As K kz l a)))
        (K.add (K.add (K.mul e2 (Bs K kz l a)) D2) (K.mul (castN K 2) (K.add (K.mul e3 (Bs K kz l a)) D3))) := by
    cases hQ with
    | inl h0 =>
      subst h0
      have nT := O.nn_mul _ _ n2 (O.nn_add _ _ (O.nn_mul _ _ he3 nB) hD3)
      refine ⟨⟨K.add (K.mul e1 (Bs K kz l a)) D1, nE1, ?_⟩, ?_⟩
      · show K.add (K.mul (c3 K (castN K 2)) (K.mul (Zs K kz l a) (Zs K kz l a))) (K.add (K.mul e1 (Bs K kz l a)) D1) = _
        lib_ring
      · have m := le_mul_nn K O.toCone _ _ _ n2 za
        exact le_trans' K O.toCone _ _ _ m ⟨K.add (K.mul e2 (Bs K kz l a)) D2, nE2, by lib_ring⟩
    | inr hq =>
      -- 9x⁴Z ≤ 16B
      have r := cut_ratio K O Kc
      have r9 := le_mul_nn K O.toCone (castN K 9) _ _ (RatModel.nn_cast K O.toCone 9)
        (ForceSob.le_mul_right' K O.toCone r nZ)
      have q16 := le_mul_nn K O.toCone (castN K 16) _ _ (RatModel.nn_cast K O.toCone 16) hq
      have e : K.mul (castN K 9) (K.mul (p4 K (K.add (castN K (Kc + 1)) (castN K (Kc + 1)))) (Zs K kz l a))
          = K.mul (castN K 16) (K.mul (castN K 9) (K.mul (p4 K (castN K (Kc + 1))) (Zs K kz l a))) := by
        rw [e16 K]; unfold p4 q4; lib_ring
      rw [e] at r9
      have h16 : Le K O.toCone (K.mul (castN K 9) (K.mul (q4 K (castN K (Kc + 2))) (Zs K kz l a)))
          (K.mul (castN K 16) (Bs K kz l a)) := le_trans' K O.toCone _ _ _ r9 q16
      have t1 := t1_quart K O (castN K (Kc + 2)) (Zs K kz l a) (Bs K kz l a) nZ nB h16
      have t2 := t2_quart K O (castN K (Kc + 2)) (Zs K kz l a) (As K kz l a) (Bs K kz l a) nZ nB h16 hAZB
      have T1 := absorb K O _ (Zs K kz l a) (Bs K kz l a) _ _ e1 D1
        (O.nn_mul _ _ (O.nn_sq _) (RatModel.nn_cast K O.toCone 9)) (ne_c3 K O _ n9) nB he1 hD1 t1 H1
      have T2 := absorb K O _ (Zs K kz l a) (Bs K kz l a) _ _ e2 D2
        (RatModel.nn_cast K O.toCone 9) n9 nB he2 hD2 t2 H2
      have nX : O.nn (K.mul (c3 K (castN K 2)) (K.mul (Zs K kz l a) (Zs K kz l a))) :=
        O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) n2) (O.nn_sq _)
      have nY : O.nn (K.mul (castN K 2) (K.add (K.mul e3 (Bs K kz l a)) D3)) :=
        O.nn_mul _ _ n2 (O.nn_add _ _ (O.nn_mul _ _ he3 nB) hD3)
      exact ⟨le_trans' K O.toCone _ _ _ T1 ⟨_, nX, rfl⟩, le_trans' K O.toCone _ _ _ T2 ⟨_, nY, rfl⟩⟩
  have nk1 : O.nn (k1 K (castN K 3) (castN K 9) (castN K 108)) := by
    unfold k1 two
    exact O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_cast K O.toCone 9))
      (O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 3)
          (O.nn_add _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone 108))))
  have nk2 : O.nn (k2 K (castN K 9) (castN K 108)) := by
    unfold k2 two
    exact O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_cast K O.toCone 9))
      (O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
        (O.nn_add _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone 108)))
  have G := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ nk1 hT.1) (le_mul_nn K O.toCone _ _ _ nk2 hT.2)
  exact le_trans' K O.toCone _ _ _ F2 (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) G)

end Gen

end ForceAbsorb

#print axioms ForceAbsorb.ne_c3
#print axioms ForceAbsorb.e16
#print axioms ForceAbsorb.a_sq
#print axioms ForceAbsorb.b_le
#print axioms ForceAbsorb.force_absorb
