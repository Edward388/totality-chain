/-
  lib/acc/AccFieldCost40.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F40: the counted table in
  closed form. With the layer conditions ShJ J Gm (AccFieldCost37) and U = (a+1)^(3^J), V = 3^J·W, X = (V+1)^L:
      FT a W (shL …) 1 1 ≤ U^X,   FC a W (shL …) 1 1 ≤ L·bnd Gm (J·kk a W J) V (U^X) X          (ft_closed, fc_closed)
  and so the static cost bound lfC_stat' (AccFieldCost36) becomes the closed form lf_closed, with a = gAu'·2^gWu',
  W = gWu', L the number of layers and S the copy count.
    len_shL, ft_closed, fc_closed, lf_closed
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost39

namespace LibAccFieldCost40
open LibAccGateI LibAccSatCostB1 LibAccSatCostB11 LibAccSatCostB12 LibAccSatCostB14 LibAccSatCostB15 LibAccSatCostB16
  LibAccSatCostB18 LibAccSatCostB19 LibAccSatCostB20 LibAccLayerC LibAccDepthBd LibAccDepthSeed LibAccTopMajC LibAccTopMajS
  LibAccFold2 LibAccProdBad LibAccMixedField LibAccMixedMaj LibAccMajFinal LibAccGoodSeed LibAccLayerDeg LibAccGatePolL
  LibAccSatCostB7 LibAccSatCostB8 LibAccLucasB LibAccFieldCost34 LibAccFieldCost35 LibAccFieldCost36
  LibAccSatCostB9 LibAccDepth2 LibAccFoldI LibAccFieldCost30 LibAccFieldCost31 LibAccFieldCost32 LibAccFieldCost33
  LibAccFieldCost37 LibAccLayerNorm

theorem len_shL : ∀ (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat), (shL Gl Bd D N).length = Gl.length
  | [], _, _, _ => rfl
  | (_, _, _, _) :: Gl, _, _, _ => congrArg (· + 1) (len_shL Gl _ _ _)

theorem ft_closed (a W J Gm : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat) (h : ShJ J Gm Gl Bd D N) :
    FT a W (shL Gl Bd D N) 1 1 ≤ cb J (a + 1) ^ ((3 ^ J * W + 1) ^ Gl.length) := by
  have hU : 1 ≤ cb J (a + 1) := cb_pos (Nat.le_add_left 1 a) J
  have h1 := ft_le a W (cb J (a + 1)) (3 ^ J * W) hU (shL Gl Bd D N)
    (lay_of (shJ_lay a W J Gm Gl Bd D N h)) 1 1
  have h2 := fs_le (3 ^ J * W) (shL Gl Bd D N) 1
  rw [len_shL, Nat.one_mul] at h2
  rw [Nat.one_mul] at h1
  exact Nat.le_trans h1 (pow_le_exp' hU h2)
where
  lay_of {a W Gm C U V : Nat} : ∀ {Ls : List Layer}, LayOK2 a W Gm C U V Ls → LayOK a W U V Ls
    | [], _ => trivial
    | (_, _, _) :: _, ⟨_, _, hT, hW, hL⟩ => ⟨hT, hW, lay_of hL⟩

theorem fc_closed (a W J Gm : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat) (h : ShJ J Gm Gl Bd D N) :
    FC a W (shL Gl Bd D N) 1 1 ≤ Gl.length * bnd Gm (J * kk a W J) (3 ^ J * W)
      (cb J (a + 1) ^ ((3 ^ J * W + 1) ^ Gl.length)) ((3 ^ J * W + 1) ^ Gl.length) := by
  have hU : 1 ≤ cb J (a + 1) := cb_pos (Nat.le_add_left 1 a) J
  have h1 := fc_le a W Gm (J * kk a W J) (cb J (a + 1)) (3 ^ J * W) hU (shL Gl Bd D N)
    (shJ_lay a W J Gm Gl Bd D N h) 1 1
  have h2 := fs_le (3 ^ J * W) (shL Gl Bd D N) 1
  rw [len_shL, Nat.one_mul] at h2
  rw [len_shL, Nat.one_mul, Nat.one_mul] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (bnd_mono _ _ _ (pow_le_exp' hU h2) (Nat.le_refl _)))

/-- **The counted table in closed form.** -/
theorem lf_closed (K B T E J Gm : Nat) (Fs : Nat → List (List (List Nat))) (gs : List LG) (k n t : Nat) (Gl : GL) (w : Nat)
    (hS : GLStat E ((gs, k, n, t) :: Gl)) (hK : GLK K B T ((gs, k, n, t) :: Gl)) (hR : RangeOK Fs ((gs, k, n, t) :: Gl))
    (hV : AllPos (vecsOf Fs ((gs, k, n, t) :: Gl)))
    (hJ : ShJ J Gm ((gs, k, n, t) :: Gl) (bdOf E ((gs, k, n, t) :: Gl)) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))))) :
    (lfC gs k n t Gl (bdOf E ((gs, k, n, t) :: Gl)) w (vecsOf Fs ((gs, k, n, t) :: Gl))).2 ≤
      2 * ((vecsOf Fs ((gs, k, n, t) :: Gl)).length + 1) * prodN (vecsOf Fs ((gs, k, n, t) :: Gl)) +
      (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))) *
          (((gs, k, n, t) :: Gl).length * bnd Gm (J * kk (gAu' K B T E * 2 ^ gWu' K T E) (gWu' K T E) J) (3 ^ J * (gWu' K T E)) ((cb J ((gAu' K B T E * 2 ^ gWu' K T E) + 1)) ^ (((3 ^ J * (gWu' K T E)) + 1) ^ ((gs, k, n, t) :: Gl).length)) (((3 ^ J * (gWu' K T E)) + 1) ^ ((gs, k, n, t) :: Gl).length)) +
        LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))) *
          (cb J ((gAu' K B T E * 2 ^ gWu' K T E) + 1)) ^ (((3 ^ J * (gWu' K T E)) + 1) ^ ((gs, k, n, t) :: Gl).length) +
        (3 * (topQ Gl (bdOf E ((gs, k, n, t) :: Gl)) k (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))) - 1) + 5) *
          (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))) *
            (DNfun2 (layT ((gs, k, n, t) :: Gl) []) (bdOf E ((gs, k, n, t) :: Gl)) 1
              (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))))).2)) := by
  have h0 := lfC_stat' K B T E Fs gs k n t Gl w hS hK hR hV
  refine Nat.le_trans h0 (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (fc_closed _ _ J Gm _ _ 1 _ hJ)) (Nat.mul_le_mul_left _ (ft_closed _ _ J Gm _ _ 1 _ hJ))) _) _)

end LibAccFieldCost40

#print axioms LibAccFieldCost40.len_shL
#print axioms LibAccFieldCost40.ft_closed
#print axioms LibAccFieldCost40.fc_closed
#print axioms LibAccFieldCost40.lf_closed
