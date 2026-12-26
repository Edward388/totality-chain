/-
  T330 piece 3181. found/Pnp3181 -- chain 3, step C3-7 s4 (TLA9f-16z2, route R2): the value bound of one multiplication
  step. A step stepM of mulLT on the state (acc, (b, q+1)) with the coefficient x scales b by x (vb_scalT), reduces mod
  q+1 (vb_mapMT), puts md 0 in front of acc (vb_modT), takes the ragged sum (vb_addRT, Pnp3179) and reduces again. With
  the entries of acc and b and x at most q, q q <= M, q + q <= M, q + 1 < M, |acc| + 1 <= N, |b| <= N and W covering the
  code bounds, every value met by the step codes in at most W bits (vb_stepM).
    * eX_step, eY_step, vb_stepM.
  CIC dependence: none.
-/
import found.Pnp3179
namespace Found.Pnp3181
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3053 (modT cnt cnt_md)
open Found.Pnp3055 (mapMT den_mapMT mapMod_md mapMd den_modC)
open Found.Pnp3057 (scalT den_scalT mulL len_mulL)
open Found.Pnp3134 (SM stepM stepM_val addRT addRS den_addRT)
open Found.Pnp3159 (le3 vb_modT)
open Found.Pnp3161 (prodLN vb_mapMT)
open Found.Pnp3163 (vb_scalT allB_mulL)
open Found.Pnp3169 (allB_mapMd len_mapMd)
open Found.Pnp3171 (cS codeSR)
open Found.Pnp3179 (cPP vb_addRT allB_addRS len_addRS)
open LibMod (md)

section
variable {G : List Ty}

theorem eX_step (q x : Nat) (tl acc b : List Nat) (r : Env G) :
    den (G := SM :: .nat :: .list .nat :: G) (mapMT (scalT (.fst (.snd (.var .z))) (.var (.s .z))) (.snd (.snd (.var .z))))
      (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) =
      mapMd (q + 1) (mulL x b) := by
  rw [den_mapMT, den_scalT]
  exact mapMod_md (q + 1) (Nat.zero_lt_succ q) _

theorem eY_step (q x : Nat) (tl acc b : List Nat) (r : Env G) :
    den (G := SM :: .nat :: .list .nat :: G) (.cons (modT .zero (.snd (.snd (.var .z)))) (.fst (.var .z)))
      (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) =
      md (q + 1) 0 :: acc :=
  congrArg (fun z => z :: acc) ((den_modC _ _ _).trans (cnt_md (q + 1) (Nat.zero_lt_succ q) 0))

/-- **one multiplication step satisfies the value bound.** -/
theorem vb_stepM (q M N W : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hqq : Nat.mul q q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (r : Env G) (x : Nat) (tl acc b : List Nat) (hx : x <= q) (haB : allB q acc) (haN : acc.length + 1 <= N)
    (hbB : allB q b) (hbN : b.length <= N) :
    VB W stepM (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hp0 : Nat.lt 0 (q + 1) := Nat.zero_lt_succ q
  have hP1M : q + 1 <= M := Nat.le_of_lt hq1
  have hL : cL M N <= W := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hW))
  have hcl : forall u : List Nat, allB M u -> u.length <= N -> (cV (vc (.list .nat) u)).length <= W := fun u hu hn =>
    Nat.le_trans (codeL M N u hu hn) hL
  have haN0 : acc.length <= N := Nat.le_trans (Nat.le_succ _) haN
  have v0 : VB W (G := SM :: .nat :: .list .nat :: G) (.var .z)
      (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) :=
    Nat.le_trans (codeSR M N acc b (q + 1) (allB_mono q M hqM acc haB) haN0 (allB_mono q M hqM b hbB) hbN hP1M) hS
  have vsnd : VB W (G := SM :: .nat :: .list .nat :: G) (.snd (.var .z))
      (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) :=
    ⟨Nat.le_trans (prodLN M N b (q + 1) (allB_mono q M hqM b hbB) hbN hP1M) hW, v0⟩
  have vB : VB W (G := SM :: .nat :: .list .nat :: G) (.fst (.snd (.var .z)))
      (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) :=
    ⟨hcl b (allB_mono q M hqM b hbB) hbN, vsnd⟩
  have vP : VB W (G := SM :: .nat :: .list .nat :: G) (.snd (.snd (.var .z)))
      (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) :=
    ⟨nb M W hM (q + 1) hP1M, vsnd⟩
  have vA : VB W (G := SM :: .nat :: .list .nat :: G) (.fst (.var .z))
      (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) :=
    ⟨hcl acc (allB_mono q M hqM acc haB) haN0, v0⟩
  have hxc : forall y, List.Mem y b -> Nat.mul y x <= M := fun y hy =>
    Nat.le_trans (Nat.mul_le_mul (Found.Pnp3167.allB_mem q b hbB y hy) hx) hqq
  have vSc := vb_scalT M N W h3 hW (G := SM :: .nat :: .list .nat :: G) (.fst (.snd (.var .z))) (.var (.s .z))
    (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r)))
    vB (nb M W hM x (Nat.le_trans hx hqM)) (Nat.le_trans hx hqM) (allB_mono q M hqM b hbB) hxc hbN
  have vX := vb_mapMT M N W h8 h3 hW (G := SM :: .nat :: .list .nat :: G) (scalT (.fst (.snd (.var .z))) (.var (.s .z)))
    (.snd (.snd (.var .z)))
    (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r)))
    vSc vP hp0 hq1 (Eq.mpr (congrArg (allB M) (den_scalT _ _ _)) (allB_mulL M x b hxc))
    (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) (den_scalT _ _ _)) (Nat.le_trans (Nat.le_of_eq (len_mulL x b)) hbN))
  have vMod := vb_modT M W h8 h3 (G := SM :: .nat :: .list .nat :: G) .zero (.snd (.snd (.var .z)))
    (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r)))
    (nb M W hM 0 (Nat.zero_le M)) vP hp0 hq1
  have eX := eX_step q x tl acc b r
  have eY := eY_step q x tl acc b r
  have hXB : allB q (mapMd (q + 1) (mulL x b)) := allB_mapMd q _
  have hXN : (mapMd (q + 1) (mulL x b)).length <= N :=
    Nat.le_trans (Nat.le_of_eq ((len_mapMd _ _).trans (len_mulL x b))) hbN
  have hYB : allB q (md (q + 1) 0 :: acc) := ⟨Nat.le_of_lt_succ (LibMod.md_lt hp0 0), haB⟩
  have vY : VB W (G := SM :: .nat :: .list .nat :: G) (.cons (modT .zero (.snd (.snd (.var .z)))) (.fst (.var .z)))
      (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) :=
    ⟨Eq.mpr (congrArg (fun l : List Nat => (cV (vc (.list .nat) l)).length <= W) eY)
      (hcl _ (allB_mono q M hqM _ hYB) haN), vMod, vA⟩
  have vAdd := vb_addRT q M N W hM hPP hq2 _ _ _ vX vY
    (Eq.mpr (congrArg (allB q) eX) hXB) (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eX) hXN)
    (Eq.mpr (congrArg (allB q) eY) hYB) (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eY) haN)
  have eS : den (G := SM :: .nat :: .list .nat :: G) (addRT (mapMT (scalT (.fst (.snd (.var .z))) (.var (.s .z))) (.snd (.snd (.var .z))))
      (.cons (modT .zero (.snd (.snd (.var .z)))) (.fst (.var .z))))
      (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r))) =
      addRS (mapMd (q + 1) (mulL x b)) (md (q + 1) 0 :: acc) := by
    rw [den_addRT, eX, eY]
  have hSB : allB M (addRS (mapMd (q + 1) (mulL x b)) (md (q + 1) 0 :: acc)) := allB_addRS q M hq2 _ _ hXB hYB
  have hSN : (addRS (mapMd (q + 1) (mulL x b)) (md (q + 1) 0 :: acc)).length <= N := len_addRS N _ _ hXN haN
  have vNew := vb_mapMT M N W h8 h3 hW _ (.snd (.snd (.var .z)))
    (Env.cons (t := SM) ((acc, (b, q + 1)) : Ty.D SM) (Env.cons (t := .nat) x (Env.cons (t := .list .nat) tl r)))
    vAdd vP hp0 hq1 (Eq.mpr (congrArg (allB M) eS) hSB) (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eS) hSN)
  refine ⟨?_, vNew, vsnd⟩
  refine Eq.mpr (congrArg (fun s : Ty.D SM => (cV (vc SM s)).length <= W) (stepM_val r q x tl acc b)) ?_
  exact Nat.le_trans (codeSR M N _ b (q + 1) (allB_mono q M hqM _ (allB_mapMd q _))
    (Nat.le_trans (Nat.le_of_eq (len_mapMd _ _)) hSN) (allB_mono q M hqM b hbB) hbN hP1M) hS

end

end Found.Pnp3181

#print axioms Found.Pnp3181.eX_step
#print axioms Found.Pnp3181.eY_step
#print axioms Found.Pnp3181.vb_stepM
