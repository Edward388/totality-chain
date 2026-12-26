/-
  T330 piece 3015. found/Pnp3015 -- cell 3, step C3-7 (s3, TL6r): value bounds for insT.
  insT L k starts from zlT k and zips in, for each block ms of L, the indicator list indT (maskT ms k). After the
  blocks tl the accumulator is insLL tl K (accI), whose entries are at most |tl| (insLL_allB) and whose length is at
  most 2^K (insLL_len). So insT satisfies VB W when the blocks are bounded by (M', B), K <= M', |L| <= Lc and W covers
  the code bounds cB K, cL 1 (2^K), cL M' B, cP Lc (2^K) and 6M'+2, 6Lc+2 (vb_ins).
    * insLL_allB, insLL_len, hsN, accI, stepIns, vb_ins.
  CIC dependence: none.
-/
import found.Pnp3014
namespace Found.Pnp3015
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986
open Found.Pnp2987
open Found.Pnp2988
open Found.Pnp2989
open Found.Pnp2992
open Found.Pnp2995
open Found.Pnp2996
open LibAccZetaTree (maskOf)
open Found.Pnp3001 (VB)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP cL_le vb_zip)
open Found.Pnp3007 (allBB zipS_len zipS_allB)
open Found.Pnp3009 (cL_mono)
open Found.Pnp3011 (vb_ren)
open Found.Pnp3012 (zl_allB vb_zl)
open Found.Pnp3013 (cB vb_mask)
open Found.Pnp3014 (ind_allB vb_ind)

theorem insLL_allB (K : Nat) : forall L : List (List Nat), allB L.length (insLL L K)
  | [] => allB_mono 0 0 (Nat.le_refl 0) _ (zl_allB K)
  | _ :: L => zipS_allB L.length 1 _ _ (insLL_allB K L) (ind_allB _)

theorem insLL_len (K : Nat) : forall L : List (List Nat), (insLL L K).length <= 2 ^ K
  | [] => Nat.le_of_eq (len_zl K)
  | _ :: L => Nat.le_trans (zipS_len _ _) (insLL_len K L)

theorem hsN {G : List Ty} (k : Tm G .nat) (r : Env G) (ms : List Nat) (tl : List (List Nat)) (acc : List Nat) :
    den (zipT (.var .z) (indT (maskT (.var (.s .z)) (ren k (w3 (.list .nat) (.list .nat) (.list (.list .nat)))))))
      (Env.cons (t := Ty.list Ty.nat) acc (Env.cons (t := Ty.list Ty.nat) ms (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r)))
    = zipS acc (indL (maskOf ms (den k r))) := by
  rw [den_zip, den_ind, den_mask, den_ren k _ r _ (agree_w3 (Ty.list Ty.nat) (Ty.list Ty.nat) (Ty.list (Ty.list Ty.nat)) r acc ms tl)]
  rfl

theorem accI {G : List Ty} (K : Nat) (k : Tm G .nat) (r : Env G) (hk : den k r = K) (tl : List (List Nat)) :
    lrec (den (zlT k) r) (fun ms tl acc => den (zipT (.var .z) (indT (maskT (.var (.s .z)) (ren k (w3 (.list .nat) (.list .nat) (.list (.list .nat)))))))
      (Env.cons (t := Ty.list Ty.nat) acc (Env.cons (t := Ty.list Ty.nat) ms (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r)))) tl
    = insLL tl K := by
  refine (lrec_congr (den (zlT k) r) _ _ (hsN k r) tl).trans ?_
  rw [den_zl, hk]
  exact lrec_ins K tl

theorem stepIns {G : List Ty} (Lc K M' B W : Nat) (h8 : 8 <= W) (hM' : 6 * M' + 2 <= W) (hKM' : K <= M') (hcB : cB K <= W)
    (hL1 : cL 1 (2 ^ K) <= W) (hP : cP Lc (2 ^ K) <= W) (h6 : 6 * Lc + 2 <= W) (hbl : cL M' B <= W)
    (k : Tm G .nat) (r : Env G) (hkV : VB W k r) (hk : den k r = K) (acc ms : List Nat) (tl : List (List Nat))
    (he : acc = insLL tl K) (hms : allB M' ms /\ ms.length <= B) (htl : tl.length + 1 <= Lc) :
    VB W (G := Ty.list Ty.nat :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G) (zipT (.var .z) (indT (maskT (.var (.s .z)) (ren k (w3 (.list .nat) (.list .nat) (.list (.list .nat)))))))
      (Env.cons (t := Ty.list Ty.nat) acc (Env.cons (t := Ty.list Ty.nat) ms (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r))) := by
  subst he
  have hA := agree_w3 (Ty.list Ty.nat) (Ty.list Ty.nat) (Ty.list (Ty.list Ty.nat)) r (insLL tl K) ms tl
  have hkr : den (G := Ty.list Ty.nat :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G) (ren k (w3 (.list .nat) (.list .nat) (.list (.list .nat)))) (Env.cons (t := Ty.list Ty.nat) (insLL tl K) (Env.cons (t := Ty.list Ty.nat) ms (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r))) = K := (den_ren k _ r _ hA).trans hk
  have hmsc : VB W (G := Ty.list Ty.nat :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G) (.var (.s .z)) (Env.cons (t := Ty.list Ty.nat) (insLL tl K) (Env.cons (t := Ty.list Ty.nat) ms (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r))) := Nat.le_trans (codeL M' B ms hms.1 hms.2) hbl
  have hmask := vb_mask M' K W h8 hM' hKM' hcB (.var (.s .z)) (ren k (w3 (.list .nat) (.list .nat) (.list (.list .nat)))) (Env.cons (t := Ty.list Ty.nat) (insLL tl K) (Env.cons (t := Ty.list Ty.nat) ms (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r))) hmsc (vb_ren W k _ r _ hA hkV) hkr hms.1
  have dm : den (G := Ty.list Ty.nat :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G) (maskT (.var (.s .z)) (ren k (w3 (.list .nat) (.list .nat) (.list (.list .nat))))) (Env.cons (t := Ty.list Ty.nat) (insLL tl K) (Env.cons (t := Ty.list Ty.nat) ms (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r))) = maskOf ms K :=
    (den_mask _ _ _).trans (congrArg (maskOf ms) hkr)
  have hind := vb_ind K W h8 hL1 _ _ hmask (Nat.le_of_eq ((congrArg List.length dm).trans (len_mask ms K)))
  have di : den (G := Ty.list Ty.nat :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G) (indT (maskT (.var (.s .z)) (ren k (w3 (.list .nat) (.list .nat) (.list (.list .nat)))))) (Env.cons (t := Ty.list Ty.nat) (insLL tl K) (Env.cons (t := Ty.list Ty.nat) ms (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r))) = indL (maskOf ms K) :=
    (den_ind _ _).trans (congrArg indL dm)
  have h1 : 1 <= Lc := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) htl
  have hacc : VB W (G := Ty.list Ty.nat :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G) (.var .z) (Env.cons (t := Ty.list Ty.nat) (insLL tl K) (Env.cons (t := Ty.list Ty.nat) ms (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r))) :=
    Nat.le_trans (codeL Lc (2 ^ K) _ (allB_mono _ Lc (Nat.le_of_succ_le htl) _ (insLL_allB K tl)) (insLL_len K tl)) (Nat.le_trans (cL_le _ _) hP)
  exact vb_zip tl.length 1 Lc (2 ^ K) W htl h1 hP h6 (.var .z) _ _ hacc hind (insLL_allB K tl)
    (Eq.mpr (congrArg (allB 1) di) (ind_allB _)) (insLL_len K tl)
    (Eq.mpr (congrArg (fun v => v.length <= 2 ^ K) di) (Nat.le_of_eq ((len_ind _).trans (congrArg (fun m => 2 ^ m) (len_mask ms K)))))

/-- **value bound for insT.** -/
theorem vb_ins {G : List Ty} (Lc K M' B W : Nat) (h8 : 8 <= W) (hM' : 6 * M' + 2 <= W) (hKM' : K <= M') (hcB : cB K <= W)
    (hL1 : cL 1 (2 ^ K) <= W) (hP : cP Lc (2 ^ K) <= W) (h6 : 6 * Lc + 2 <= W) (hbl : cL M' B <= W)
    (L : Tm G (.list (.list .nat))) (k : Tm G .nat) (r : Env G) (hLV : VB W L r) (hkV : VB W k r) (hk : den k r = K)
    (hLB : allBB M' B (den L r)) (hLn : (den L r).length <= Lc) : VB W (insT L k) r := by
  have hL0 : cL 0 (2 ^ K) <= W := Nat.le_trans (cL_mono 0 1 _ _ (Nat.zero_le 1) (Nat.le_refl _)) hL1
  refine ⟨?_, hLV, vb_zl K W hL0 k r hk hkV, ?_⟩
  · exact Eq.mpr (congrArg (fun v => (cV (vcL (vc .nat) v)).length <= W) ((den_ins L k r).trans (congrArg (insLL (den L r)) hk)))
      (Nat.le_trans (codeL Lc (2 ^ K) _ (allB_mono _ Lc hLn _ (insLL_allB K _)) (insLL_len K _)) (Nat.le_trans (cL_le _ _) hP))
  · exact rec_inv _ (fun u => allBB M' B u /\ u.length <= Lc)
      (fun ms tl hq => stepIns Lc K M' B W h8 hM' hKM' hcB hL1 hP h6 hbl k r hkV hk _ ms tl (accI K k r hk tl) hq.1.1 hq.2)
      (fun _ _ hq => ⟨hq.1.2, Nat.le_trans (Nat.le_succ _) hq.2⟩) _ ⟨hLB, hLn⟩

end Found.Pnp3015

#print axioms Found.Pnp3015.insLL_allB
#print axioms Found.Pnp3015.insLL_len
#print axioms Found.Pnp3015.hsN
#print axioms Found.Pnp3015.accI
#print axioms Found.Pnp3015.stepIns
#print axioms Found.Pnp3015.vb_ins
