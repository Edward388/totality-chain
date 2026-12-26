/-
  ns/MidSBd.lean — T37 goal G795cnB-S6e5, step (i): the size of the nonlinearity at the midpoint mid a a is bounded by
  the step quantity Z_a = X_a + h (nu/2) D_a:
      (nu/2) · (h · S(mid a a)) <= 48 Z_a^2,      S(u) = Σ_k |N(u)_k| over the box,
  from WienerImp.nonlin_sum (S(u) <= 48 X_u D_u), mid a a = a pointwise, X_a <= Z_a and h (nu/2) D_a <= Z_a.
    half_dbl   (1/2)(r + r) = r
    mid_pt     mid a a q = a q
    wX_mid, wD_mid_self   X and D of mid a a are those of a
    s_mid      the bound above
  Lean 4 core plus ns/MidOne. Proofs by hand.
-/
import ns.MidOne

namespace MidSBd
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidIter

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem half_dbl (r : Q) : mulQ GalerkinCN.halfQ (addQ r r) = r := by
  have e : M GalerkinCN.halfQ (A r r) = M (A GalerkinCN.halfQ GalerkinCN.halfQ) r := by lib_ring
  show M GalerkinCN.halfQ (A r r) = r
  rw [e, MidChain.half_two]
  lib_ring

/-- **The midpoint of a and a is a.** -/
theorem mid_pt (a : K3 → V) (q : K3) : GalerkinCN.mid a a q = a q := by
  show vsc GalerkinCN.halfQ (vadd (a q) (a q)) = a q
  generalize a q = v
  cases v with
  | mk x y z =>
    cases x with
    | mk xr xi =>
      cases y with
      | mk yr yi =>
        cases z with
        | mk zr zi =>
          show (⟨⟨mulQ GalerkinCN.halfQ (addQ xr xr), mulQ GalerkinCN.halfQ (addQ xi xi)⟩,
              ⟨mulQ GalerkinCN.halfQ (addQ yr yr), mulQ GalerkinCN.halfQ (addQ yi yi)⟩,
              ⟨mulQ GalerkinCN.halfQ (addQ zr zr), mulQ GalerkinCN.halfQ (addQ zi zi)⟩⟩ : V)
            = ⟨⟨xr, xi⟩, ⟨yr, yi⟩, ⟨zr, zi⟩⟩
          rw [half_dbl xr, half_dbl xi, half_dbl yr, half_dbl yi, half_dbl zr, half_dbl zi]

theorem wX_mid (R : Nat) (a : K3 → V) :
    lsumK (fun q => vabs (GalerkinCN.mid a a q)) (box R) = wX R a :=
  FlatV.lsum_congr _ _ (fun q => by rw [mid_pt]) (box R)

theorem wD_mid_self (R : Nat) (a : K3 → V) :
    lsumK (fun q => M (k2 q) (vabs (GalerkinCN.mid a a q))) (box R) = wD R a :=
  FlatV.lsum_congr _ _ (fun q => by rw [mid_pt]) (box R)

/-- **The nonlinearity at the midpoint: (nu/2) h S(mid a a) <= 48 Z_a^2.** -/
theorem s_mid (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a : K3 → V)
    (ha : ∀ q, inBox R q = false → a q = vz) :
    ratPos.nn (A (M c48 (M (Zm R h nu a) (Zm R h nu a)))
      (N (M (M nu GalerkinCN.halfQ) (M h (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a a) k)) (box R)))))) := by
  have hs : ∀ q, inBox R q = false → vabs (GalerkinCN.mid a a q) = ratR.zero := fun q hq => by
    rw [mid_pt, ha q hq, PicardNext.vabs_vz]
  have ns := WienerImp.nonlin_sum R (GalerkinCN.mid a a) hs
  rw [wX_mid R a, wD_mid_self R a] at ns
  have hX := MidKeep.wX_nn R a
  have hD := MidKeep.wD_nn R a
  have hZ := Zm_nn R h nu hh hnu a
  have hc : ratPos.nn c48 := c48_nn'
  have hY : ratPos.nn (M (M h (M nu GalerkinCN.halfQ)) (wD R a)) :=
    ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh (ratPos.nn_mul _ _ hnu hf_nn)) hD
  have hZX : ratPos.nn (A (Zm R h nu a) (N (wX R a))) :=
    ShiftSum.nn_eq _ _ (by show A (A (wX R a) (M (M h (M nu GalerkinCN.halfQ)) (wD R a))) (N (wX R a)) = _
                           generalize wX R a = X; generalize wD R a = D; lib_ring) hY
  have hZY : ratPos.nn (A (Zm R h nu a) (N (M (M h (M nu GalerkinCN.halfQ)) (wD R a)))) :=
    ShiftSum.nn_eq _ _ (by show A (A (wX R a) (M (M h (M nu GalerkinCN.halfQ)) (wD R a)))
                             (N (M (M h (M nu GalerkinCN.halfQ)) (wD R a))) = _
                           generalize wX R a = X; generalize wD R a = D; lib_ring) hX
  have key := ratPos.nn_add _ _
    (ratPos.nn_mul _ _ hc (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hZX hZ) (ratPos.nn_mul _ _ hX hZY)))
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hnu hf_nn) hh) ns)
  refine ShiftSum.nn_eq _ _ ?_ key
  generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a a) k)) (box R) = S
  generalize Zm R h nu a = Z
  generalize wX R a = X
  generalize wD R a = D
  generalize c48 = c
  generalize GalerkinCN.halfQ = t
  lib_ring

end MidSBd

#print axioms MidSBd.half_dbl
#print axioms MidSBd.mid_pt
#print axioms MidSBd.wX_mid
#print axioms MidSBd.wD_mid_self
#print axioms MidSBd.s_mid
