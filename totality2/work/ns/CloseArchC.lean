/-
  ns/CloseArchC.lean — T37 goal G795-C3L-3e: the window closeness with R_c and t_0 also chosen. Over an Archimedean
  ordered field: given the level Zb of the datum and a β-budget Yβ with 2·2·(Yβ + Yβ) ≤ ν², there is R_c (with a
  time t_0 chosen inside the proof) such that for every mode bound M_0 ≥ R_c, every window length n allowed by the level (hn with C_1(R_c)) and every
  Y > 0 some cutoff R_b gives Q_n(a − b_{R_b}) ≤ 4Y. The nonnegativity of ᾱ and of the level abLevel is proved
  here from the data (alphaBar_nn, abLevel_nn), so no hypothesis on them remains.
    alphaBar_nn, abLevel_nn, close_archC
  Lean 4 core plus ns/CloseArch, ns/C2Choose.
-/
import ns.CloseArch
import ns.C2Choose

namespace CloseArchC
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  RootYoung AgmonAbsorb AgmonCollapse EnstStep EnstStepV H2LocalUniform TruncError
  EnstGlobal ForceBilin EnstDiff ForceDiff EnstGronwall EnstLipschitz TruncDefect WeightSplit TruncCloseErr ErrEps
  EnstLocal EnstLocalGalerkin WindowClose AlphaBar CloseAssemble CloseFour H2Filter LocalFilter

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem alphaBar_nn (ι : R) (Rc : Nat) (Za Ab : R) (hZa : O.nn Za) (hAb : O.nn Ab) :
    O.nn (alphaBar K inv ι Rc Za Ab) := by
  have n1 : O.nn K.one := RatModel.nn_one' K O.toCone
  have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ n1 n1
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have nC1 : O.nn (K.add (K.mul (castN K (cube Rc)) K.one) (K.mul (castN K 135) (iv K inv (Rc + 1)))) :=
    O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) n1) (O.nn_mul _ _ n135 (iv_nn K O inv mul_inv h10 Rc))
  exact O.nn_mul _ _ n2 (O.nn_add _ _
    (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_sq ι)) (O.nn_mul _ _ nC1 hZa)))
    (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ n135 hAb))))

theorem abLevel_nn (l : List I) (kz : I → Mode) (a : Nat → I → V3 R) (ν νi h ι e Zb D1 D2 D3 : R) (n : Nat)
    (hν : O.nn ν) (hνi : O.nn νi) (hh : O.nn h) (hcE : O.nn (cE K ι e)) (hdD : O.nn (dD K ι Zb D1 D2 D3)) :
    O.nn (abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n) := by
  have nw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have nA : O.nn (ForceAbsorb.As K kz l (a 0)) :=
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (O.nn_mul _ _ (nw q) (nw q)) (dot3_nn K O.toCone _)) l
  have nB : O.nn (ForceAbsorb.Bs K kz l (a 0)) :=
    lsum_nn K O.toCone _
      (fun q => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ (nw q) (nw q)) (nw q)) (dot3_nn K O.toCone _)) l
  exact O.nn_mul _ _ hνi (O.nn_add _ _ (O.nn_add _ _ (O.nn_mul _ _ hν nA) (O.nn_mul _ _ (O.nn_mul _ _ hh hcE) nB))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone n) (O.nn_mul _ _ hh hdD)))

include mul_inv h10 in
/-- **R_c, t_0 chosen first; then every window and every tolerance has a cutoff.** -/
theorem close_archC (arch : ∀ x : R, ∃ n : Nat, Le K O.toCone x (castN K n))
    (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (Mm : Nat) (hM2 : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2)
    (ι h ν νi : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hνi : O.nn νi) (hm : K.mul νi ν = K.one)
    (a : Nat → I → V3 R) (b : Nat → Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ Rb t r, Step K h ν (wt K kz r) (b Rb (t + 1) r) (b Rb t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b Rb t) (b Rb t) r))
    (h0 : ∀ Rb p, b Rb 0 p = a 0 p)
    (Zb : R) (hZb : O.nn Zb)
    (hZ0 : K.mul ν Zb = K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0))
    (e D1 D2 D3 : R) (he : O.nn e) (hD1 : O.nn D1) (hD2 : O.nn D2) (hD3 : O.nn D3)
    (H1 : Le K O.toCone (K.mul (c3 K (castN K 16)) (q5 K Zb)) (K.mul (c3 K (castN K 9)) (K.mul (four K) (K.mul (c3 K e) D1))))
    (H2 : Le K O.toCone (K.mul (castN K 16) (q5 K Zb)) (K.mul (castN K 9) (K.mul (four K) (K.mul (c3 K e) D2))))
    (H3 : Le K O.toCone (c3 K Zb) (K.mul (four K) (K.mul e D3)))
    (hε : Le K O.toCone (cE K ι e) (K.mul ν ν))
    (hcE : O.nn (cE K ι e)) (hdD : O.nn (dD K ι Zb D1 D2 D3))
    (Yb iYb : R) (hYb : O.nn Yb) (hYbi : K.mul Yb iYb = K.one)
    (hY8 : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.add Yb Yb))) (K.mul ν ν)) :
    ∃ Rc : Nat, ∀ (M0 : Nat), (∀ p, p ∈ l → nrm (kz p) ≤ M0 + 1) → Rc ≤ M0 → ∀ n : Nat,
      Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb))))
        (Q K ν h (Zs K l kz a) (As K l kz a) 0) →
      ∀ Y iY : R, O.nn Y → K.mul Y iY = K.one →
        ∃ Rb : Nat, Le K O.toCone (Q K ν h (Zs K l kz (dS K a (b Rb))) (As K l kz (dS K a (b Rb))) n)
          (K.add (K.add Y (K.add Y Y)) Y) := by
  obtain ⟨Rc, t0, hβ4, choice⟩ := C2Choose.c2_window K O inv mul_inv h10 arch ι Zb Yb iYb ν hZb hYb hYbi hY8
  refine ⟨Rc, fun M0 hM hRM n hn Y iY hY hYi => ?_⟩
  have hL := abLevel_nn K O l kz a ν νi h ι e Zb D1 D2 D3 n hν hνi hh hcE hdD
  have hgα : O.nn (K.mul νi (K.mul h (alphaBar K inv ι Rc Zb (abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n)))) :=
    O.nn_mul _ _ hνi (O.nn_mul _ _ hh (alphaBar_nn K O inv mul_inv h10 ι Rc Zb _ hZb hL))
  exact CloseArch.close_arch K O inv mul_inv h10 arch l kz hd h1 M0 Mm hM hM2 Rc t0 hRM ι h ν νi hh hν hν0 hνi hm
    a b n ha hb h0 Zb hZb hβ4 choice hZ0 hn e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε hcE hdD hL hgα Y iY hY hYi

end Gen
end CloseArchC

#print axioms CloseArchC.alphaBar_nn
#print axioms CloseArchC.abLevel_nn
#print axioms CloseArchC.close_archC
