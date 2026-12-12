/-
  ns/ForceY.lean — T37 (goal G859c2-s3k, piece e1): the Galerkin force of a truncation satisfies Y² ≤ A·(C·Z³),
  uniformly in the truncation, over an ordered field. For integer modes (nonzero, distinct on l, |k|_∞ ≤ M + 1, 1 ≤ M):
      (Σ_r |N_r(u,u)|²)² ≤ A·(C·Z³),   C = (ι²·5·216)²·4,
  Z = Σ w|u|², A = Σ w²|u|² (w = |k|²): ForceAgmon.force_agmon at the cut of CutChoice.cut_exists (Z ≤ A ≤ 3(M+1)²Z
  from WtBound), then AgmonCut.y_sq with r = Kc + 2, S = 108(Kc+1) + 108(Kc+2) ≤ 216·r, F = G = 4.
    s_le216, force_y
  Lean 4 core plus ns/ForceAgmon, ns/AgmonCut, ns/CutChoice, ns/WtBound.
-/
import ns.ForceAgmon
import ns.AgmonCut
import ns.CutChoice
import ns.WtBound

namespace ForceY
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- 108(Kc+1) + 108(Kc+2) ≤ (108 + 108)·(Kc+2) -/
theorem s_le216 (Kc : Nat) :
    Le K O.toCone (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))
      (K.mul (K.add (castN K 108) (castN K 108)) (castN K (Kc + 2))) := by
  have m := le_mul_nn K O.toCone (castN K 108) _ _ (NS3DScheme.castN_nn K O 108)
    (VarChainS.castN_le K O (Kc + 1) (Kc + 2) (Nat.le_succ _))
  have s := le_add' K O.toCone _ _ _ _ m (le_refl' K O.toCone (K.mul (castN K 108) (castN K (Kc + 2))))
  exact le_trans' K O.toCone _ _ _ s (le_of_eq3 K O _ _ (by lib_ring))

include mul_inv h10 in
/-- **(Σ|N(u,u)|²)² ≤ A·(C·Z³).** -/
theorem force_y (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u : I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) :
    Le K O.toCone
      (K.mul (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u u r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u u r)) l)
        (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u u r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u u r)) l))
      (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))) l)
        (K.mul (K.mul (K.mul (K.mul (K.mul ι ι) (K.mul (K.add K.one (K.add (K.add K.one K.one) (K.add K.one K.one)))
            (K.add (castN K 108) (castN K 108))))
          (K.mul (K.mul ι ι) (K.mul (K.add K.one (K.add (K.add K.one K.one) (K.add K.one K.one)))
            (K.add (castN K 108) (castN K 108))))) (K.add (K.add K.one K.one) (K.add K.one K.one)))
          (K.mul (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l)
            (K.mul (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l)
              (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l))))) := by
  have hZn : O.nn (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
  have hZA : Le K O.toCone (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l)
      (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))) l) :=
    WtBound.z_le_a K O l kz h1 u
  have hA3 : Le K O.toCone (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))) l)
      (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1))))
        (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l)) :=
    WtBound.a_le_z K O l kz M hM u
  have hAM : Le K O.toCone (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))) l)
      (K.mul (K.add (K.add K.one K.one) K.one)
        (AgmonRadius.s K (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l) (M + 1))) :=
    le_trans' K O.toCone _ _ _ hA3 (le_of_eq3 K O _ _ (by
      show _ = K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (castN K (M + 1)) (castN K (M + 1)))
        (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l))
      lib_ring))
  obtain ⟨Kc, hKM, hup, hlow⟩ := CutChoice.cut_exists K O _ _ hZn M hM1 hZA hAM
  have hF := ForceAgmon.force_agmon K O inv mul_inv h10 l kz hd h1 ι u u Kc M hKM hM
  have hir : K.mul (iv K inv (Kc + 2)) (castN K (Kc + 2)) = K.one := by
    show K.mul (inv (castN K (Kc + 2))) (castN K (Kc + 2)) = K.one
    rw [K.mul_comm]
    exact inv_cast K O inv mul_inv h10 (Kc + 2) (Nat.succ_le_succ (Nat.zero_le _))
  have h108 := NS3DScheme.castN_nn K O 108
  have h4 : O.nn (K.add (K.add K.one K.one) (K.add K.one K.one)) :=
    O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
  have hY : O.nn (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u u r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u u r)) l) :=
    lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone _) l
  exact AgmonCut.y_sq K O _ ι _ _ (iv K inv (Kc + 2)) (castN K (Kc + 2)) _ (K.add (castN K 108) (castN K 108))
    (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))
    hY hZn (O.nn_add _ _ (O.nn_mul _ _ h108 (NS3DScheme.castN_nn K O _)) (O.nn_mul _ _ h108 (NS3DScheme.castN_nn K O _)))
    h4 (O.nn_add _ _ h108 h108) (NS3DScheme.castN_nn K O _) hF (s_le216 K O Kc) hir hup hlow

end Gen

end ForceY

#print axioms ForceY.s_le216
#print axioms ForceY.force_y
