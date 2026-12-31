/-
  T330 piece 3422. found/Pnp3422 -- chain 3, step 18t-11h-20x(b5c): the caps of the cons step.
  The cons step consT on two fold values encC S1 W1 d1 and encC S2 W2 d2 gives
  encC (S1 ++ S2 shifted by |S1|) (W1 ++ W2 shifted by |S1|) (max d1 d2), for any wire list W1 (den_consG; Pnp3336 has
  the case of a single wire). On values within the caps CapV T G B1 K Sc1 Kw1 D and CapV T G B2 K Sc2 Kw2 D the result
  is within CapV T G B' K (Sc1 + Sc2) (Kw1 + Kw2) D when B1 and Sc1 + B2 are at most B' (cons_cap): a shifted wire
  points at most |S1| higher (shW_idx).
    * den_consG, shW_idx, cons_cap.
  CIC dependence: none.
-/
import found.Pnp3421
import found.Pnp337
import found.Pnp379
namespace Found.Pnp3422
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren wk1 agree_wk1 den_wk1)
open Found.Pnp2986 (addT den_add)
open Found.Pnp2989 (appT den_app lenT den_len)
open Found.Pnp3042 (maxT den_maxT)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3150 (mapGT den_mapGT)
open Found.Pnp3310 (nthG nthGT den_nthGT)
open Found.Pnp3304 (gkTy encGK)
open Found.Pnp3306 (wk2 agree_wk2)
open Found.Pnp3025 (Ops alOf)
open Found.Pnp3023 (semA semL)
open Found.Pnp815 (AF AFL dpA dpL)
open Found.Pnp3332 (WR SR shW shS piecesR pwiresR compRF compRL)
open Found.Pnp3334 (wrTy srTy encSR idxT shWT den_shWT shST den_shST negWT den_negWT pwiresRT den_pwiresRT piecesRT den_piecesRT)
open LibAccFqRounds (mapL)
open LibAccLayerC (GK)
open LibAccToLC (tMain nPieces)
open LibAccPrimeList (ModsOK ModsOKL)
open Found.Pnp3336 (crTy encC consT shS_list shW_list mapL_len)
open Found.Pnp3383 (GKle)
open Found.Pnp3388 (allQ)
open Found.Pnp3402 (CapV CapW CapS)

variable {G : List Ty}

/-- the cons step on any two fold values. -/
theorem den_consG (r : Env G) (S1 S2 : List SR) (W1 W2 : List WR) (d1 d2 : Nat) :
    den (consT (G := G)) (Env.cons (encC S1 W1 d1) (Env.cons (encC S2 W2 d2) r)) =
      encC (S1 ++ S2.map (shS S1.length)) (List.append W1 (W2.map (shW S1.length))) (Nat.max d1 d2) := by
  have hk1 : forall x, den (ren (lenT (G := crTy :: crTy :: G) (.fst (.var .z))) (wk1 srTy))
      (Env.cons x (Env.cons (encC S1 W1 d1) (Env.cons (encC S2 W2 d2) r))) = S1.length :=
    fun x => (den_wk1 srTy _ _ x).trans ((den_len _ _).trans (mapL_len encSR S1))
  have hk2 : forall x, den (ren (lenT (G := crTy :: crTy :: G) (.fst (.var .z))) (wk1 wrTy))
      (Env.cons x (Env.cons (encC S1 W1 d1) (Env.cons (encC S2 W2 d2) r))) = S1.length :=
    fun x => (den_wk1 wrTy _ _ x).trans ((den_len _ _).trans (mapL_len encSR S1))
  have eA : den (appT (G := crTy :: crTy :: G) (.fst (.var .z)) (mapGT (shST (ren (lenT (.fst (.var .z))) (wk1 srTy)) (.var .z)) (.fst (.var (.s .z)))))
      (Env.cons (encC S1 W1 d1) (Env.cons (encC S2 W2 d2) r)) = mapL encSR (S1 ++ S2.map (shS S1.length)) :=
    (den_app _ _ _).trans ((congrArg (List.append (mapL encSR S1)) ((den_mapGT _ _ _).trans (shS_list _ _ S1.length hk1 S2))).trans
      (Found.Pnp3146.map_app encSR S1 _).symm)
  have eB : den (appT (G := crTy :: crTy :: G) (.fst (.snd (.var .z))) (mapGT (shWT (ren (lenT (.fst (.var .z))) (wk1 wrTy)) (.var .z)) (.fst (.snd (.var (.s .z))))))
      (Env.cons (encC S1 W1 d1) (Env.cons (encC S2 W2 d2) r)) = List.append W1 (W2.map (shW S1.length)) :=
    (den_app _ _ _).trans (congrArg (List.append W1) ((den_mapGT _ _ _).trans (shW_list _ _ S1.length hk2 W2)))
  have eC : den (maxT (H := crTy :: crTy :: G) (.snd (.snd (.var .z))) (.snd (.snd (.var (.s .z)))))
      (Env.cons (encC S1 W1 d1) (Env.cons (encC S2 W2 d2) r)) = Nat.max d1 d2 := den_maxT _ _ _
  exact congr (congrArg Prod.mk eA) (congr (congrArg Prod.mk eB) eC)

/-- a shifted wire points at most k higher. -/
theorem shW_idx (k : Nat) (w : WR) : (shW k w).1.1 <= k + w.1.1 := by
  cases w with
  | mk p t =>
    cases t with
    | true => exact Nat.le_refl _
    | false => exact Nat.le_add_left _ _

/-- **the caps of the cons step.** -/
theorem cons_cap (T G1 B1 B2 B' K Sc1 Sc2 Kw1 Kw2 D : Nat) (r : Env G) (v1 v2 : Ty.D crTy)
    (h1 : CapV T G1 B1 K Sc1 Kw1 D v1) (h2 : CapV T G1 B2 K Sc2 Kw2 D v2) (hB1 : B1 <= B') (hB2 : Sc1 + B2 <= B') :
    CapV T G1 B' K (Sc1 + Sc2) (Kw1 + Kw2) D (den (consT (G := G)) (Env.cons v1 (Env.cons v2 r))) := by
  have ⟨S1, W1, d1, e1, hS1, hW1, hd1⟩ := h1
  have ⟨S2, W2, d2, e2, hS2, hW2, hd2⟩ := h2
  rw [e1, e2, den_consG r S1 S2 W1 W2 d1 d2]
  have a1 := hS1.1
  have b1 := hS1.2.1
  have c1 := hS1.2.2
  have a2 := hS2.1
  have b2 := hS2.2.1
  have c2 := hS2.2.2
  have hsh : forall w0 : WR, w0.1.1 <= B2 -> (shW S1.length w0).1.1 <= B' := fun w0 hw0 =>
    Nat.le_trans (shW_idx S1.length w0) (Nat.le_trans (Nat.add_le_add c1 hw0) hB2)
  refine ⟨_, _, _, rfl, ⟨Found.Pnp3388.allQ_app T G1 K S1 _ a1 (Found.Pnp3388.allQ_sh T G1 K S1.length S2 a2),
    fun s hs w hw => ?_, ?_⟩, ⟨fun w hw => ?_, ?_⟩, Found.Pnp379.max_le' d1 d2 D hd1 hd2⟩
  · cases Found.Pnp3420.mem_app_or s S1 _ hs with
    | inl a => exact Nat.le_trans (b1 s a w hw) hB1
    | inr a =>
      have ⟨s0, hs0, es⟩ := Found.Pnp337.mem_map' (shS S1.length) S2 s a
      rw [es] at hw
      have ⟨w0, hw0, ew⟩ := Found.Pnp337.mem_map' (shW S1.length) s0.2.2 w hw
      rw [ew]
      exact hsh w0 (b2 s0 hs0 w0 hw0)
  · rw [Found.Pnp2467.len_app]
    exact Nat.add_le_add c1 (Nat.le_trans (Nat.le_of_eq (Found.Pnp3088.map_len (shS S1.length) S2)) c2)
  · cases Found.Pnp3420.mem_app_or w W1 _ hw with
    | inl a => exact Nat.le_trans (hW1.1 w a) hB1
    | inr a =>
      have ⟨w0, hw0, ew⟩ := Found.Pnp337.mem_map' (shW S1.length) W2 w a
      rw [ew]
      exact hsh w0 (hW2.1 w0 hw0)
  · show (W1 ++ W2.map (shW S1.length)).length <= Kw1 + Kw2
    rw [Found.Pnp2467.len_app]
    exact Nat.add_le_add hW1.2 (Nat.le_trans (Nat.le_of_eq (Found.Pnp3088.map_len (shW S1.length) W2)) hW2.2)

end Found.Pnp3422

#print axioms Found.Pnp3422.den_consG
#print axioms Found.Pnp3422.shW_idx
#print axioms Found.Pnp3422.cons_cap
