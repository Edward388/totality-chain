/-
  T330 piece 3197. found/Pnp3197 -- chain 3, step C3-7 s4 (TLA9f-18e, route R2): the value bound of idxT. The index
  search idxN q g tv n is at most n (idx_le). Its state (answer, (tv, (ng, (p, d)))) codes in at most cI M N bits
  (codeI). One step stepI tests eqLT (castT … j) tv (vb_castT of Pnp3194, vb_eqLT of Pnp3196) and keeps j or the old
  answer (vb_stepI, stepI_val from idx_run of Pnp3143), so idxT satisfies the value bound when the bound n is at most M
  and tv has entries at most M and length at most N (vb_idxT).
    * cond_le, bite_le, idx_le, cI, codeI, stepI_val, vb_stepI, vb_idxT.
  CIC dependence: none.
-/
import found.Pnp3196
namespace Found.Pnp3197
set_option autoImplicit false
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2999 (cvN_le)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3142 (idxN castVN)
open Found.Pnp3143 (SI stepI idxT idx_run castT den_castT)
open Found.Pnp3159 (le3)
open Found.Pnp3169 (allB_mapMd)
open Found.Pnp3171 (cS)
open Found.Pnp3179 (cPP)
open Found.Pnp3188 (cNN codeNN c3 code3 c4 code4)
open Found.Pnp3189 (leT leH len_NG)
open Found.Pnp3194 (vb_castT allB_castVN len_castVN)
open Found.Pnp3196 (cE vb_eqLT)

theorem cond_le (m x y : Nat) (hx : x <= m) (hy : y <= m) : forall b : Bool, cond b x y <= m
  | true => hx
  | false => hy

theorem bite_le (m x y : Nat) (hx : x <= m) (hy : y <= m) : forall b : Bool, bite x y b <= m
  | true => hx
  | false => hy

theorem idx_le (q : Nat) (g tv : List Nat) : forall n : Nat, idxN q g tv n <= n
  | 0 => Nat.le_refl 0
  | n + 1 => cond_le (n + 1) n (idxN q g tv n) (Nat.le_succ n) (Nat.le_trans (idx_le q g tv n) (Nat.le_succ n)) _

/-- the code bound of an index search state. -/
def cI (M N : Nat) : Nat := (6 * M + 2) + (6 * M + 2) + 2 + c4 M N

theorem codeI (M N : Nat) (k : Nat) (tv ng : List Nat) (p d : Nat) (hk : k <= M) (ht : allB M tv) (htn : tv.length <= N)
    (hg : allB M ng) (hgn : ng.length <= N) (hp : p <= M) (hd : d <= M) :
    (cV (vc SI ((k, (tv, (ng, (p, d)))) : Ty.D SI))).length <= cI M N := by
  show (Found.Pnp4.enc (cV (vcN k)) (cV (vc (.prod (.list .nat) (.prod (.list .nat) (.prod .nat .nat)))
    ((tv, (ng, (p, d))) : Ty.D (.prod (.list .nat) (.prod (.list .nat) (.prod .nat .nat))))))).length <= _
  rw [enc_len]
  have h1 := cvN_le k M hk
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1) (Nat.le_refl 2)) (code4 M N tv ng p d ht htn hg hgn hp hd)

section
variable {G : List Ty}

theorem stepI_val (r : Env G) (q g0 : Nat) (g TV : List Nat) (j : Nat) :
    den (G := SI :: .nat :: G) stepI (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) =
      ((idxN q (g0 :: g) TV (j + 1), (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) :=
  (congrArg (fun s : Ty.D SI => den (G := SI :: .nat :: G) stepI (Env.cons (t := SI) s (Env.cons (t := .nat) j r)))
    (idx_run r q g0 g TV _ _ rfl rfl j)).symm.trans (idx_run r q g0 g TV _ _ rfl rfl (j + 1))

/-- **one index search step satisfies the value bound.** -/
theorem vb_stepI (q g0 M N W : Nat) (g : List Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hcI : cI M N <= W) (hE : cE M N <= W) (hNM : N <= M) (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hDN : g.length + 1 + 1 <= N)
    (r : Env G) (TV : List Nat) (j : Nat) (hTB : allB M TV) (hTN : TV.length <= N) (hj : j + 1 <= M) :
    VB W stepI (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hP1M : q + 1 <= M := Nat.le_of_lt hq1
  have hc4 : c4 M N <= W := Nat.le_trans (leT _ _) hcI
  have hc3 : c3 M N <= W := Nat.le_trans (leT _ _) hc4
  have hcNN : cNN M <= W := Nat.le_trans (leT _ _) hc3
  have hL : cL M N <= W := Nat.le_trans (leH _ _) hc4
  have hcl : forall u : List Nat, allB M u -> u.length <= N -> (cV (vc (.list .nat) u)).length <= W := fun u hu hn =>
    Nat.le_trans (codeL M N u hu hn) hL
  have hG1N : g.length + 1 <= N := Nat.le_trans (Nat.le_succ _) hDN
  have hNG : allB q (mapMd (q + 1) (mulL q (g0 :: g))) := allB_mapMd q _
  have hNGN : (mapMd (q + 1) (mulL q (g0 :: g))).length <= N := Nat.le_trans (Nat.le_of_eq (len_NG q g0 g)) hG1N
  have hjM : j <= M := Nat.le_trans (Nat.le_succ j) hj
  have hiM : idxN q (g0 :: g) TV j <= M := Nat.le_trans (idx_le q _ TV j) hjM
  have v0 : VB W (G := SI :: .nat :: G) (.var .z) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) :=
    Nat.le_trans (codeI M N _ TV _ (q + 1) (g.length + 1) hiM hTB hTN (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hcI
  have v1 : VB W (G := SI :: .nat :: G) (.snd (.var .z)) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) :=
    ⟨Nat.le_trans (code4 M N TV _ (q + 1) (g.length + 1) hTB hTN (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc4, v0⟩
  have v2 : VB W (G := SI :: .nat :: G) (.snd (.snd (.var .z))) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) :=
    ⟨Nat.le_trans (code3 M N _ (q + 1) (g.length + 1) (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc3, v1⟩
  have v3 : VB W (G := SI :: .nat :: G) (.snd (.snd (.snd (.var .z)))) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) :=
    ⟨Nat.le_trans (codeNN M (q + 1) (g.length + 1) hP1M hDM) hcNN, v2⟩
  have vX : VB W (G := SI :: .nat :: G) (.fst (.snd (.snd (.var .z)))) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) :=
    ⟨by exact hcl _ (allB_mono q M hqM _ hNG) hNGN, v2⟩
  have vY : VB W (G := SI :: .nat :: G) (.fst (.snd (.snd (.snd (.var .z))))) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) :=
    ⟨by exact nb M W hM (q + 1) hP1M, v3⟩
  have vZ : VB W (G := SI :: .nat :: G) (.snd (.snd (.snd (.snd (.var .z))))) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) :=
    ⟨by exact nb M W hM (g.length + 1) hDM, v3⟩
  have vT : VB W (G := SI :: .nat :: G) (.fst (.snd (.var .z))) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) := ⟨by exact hcl TV hTB hTN, v1⟩
  have vJ : VB W (G := SI :: .nat :: G) (.var (.s .z)) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) := by exact nb M W hM j hjM
  have vA : VB W (G := SI :: .nat :: G) (.fst (.var .z)) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) := ⟨by exact nb M W hM _ hiM, v0⟩
  have vC := vb_castT q g0 M N W g h8 h3 hW hP hPP hS hc4 hAA hq2 hq1 hDM hDN
    (G := SI :: .nat :: G) (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z)))))
    (.var (.s .z)) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) vX vY vZ vJ rfl rfl rfl
  have eC := den_castT (G := SI :: .nat :: G) q g0 g (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z)))))
    (.snd (.snd (.snd (.snd (.var .z))))) (.var (.s .z)) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) rfl rfl rfl
  have vE := vb_eqLT M N W h8 hM hL hE hNM
    (G := SI :: .nat :: G) (castT (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z)))))
      (.var (.s .z))) (.fst (.snd (.var .z))) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) vC vT
    (Eq.mpr (congrArg (allB M) eC) (allB_mono q M hqM _ (allB_castVN q g0 g j)))
    (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eC) (Nat.le_trans (len_castVN q g0 g j) hG1N))
    (by exact hTB) (by exact hTN)
  have vIte : VB W (G := SI :: .nat :: G) (.ite (Found.Pnp3066.eqLT (castT (.fst (.snd (.snd (.var .z))))
      (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z))))) (.var (.s .z))) (.fst (.snd (.var .z))))
      (.var (.s .z)) (.fst (.var .z))) (Env.cons (t := SI) ((idxN q (g0 :: g) TV j, (TV, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) (Env.cons (t := .nat) j r)) :=
    ⟨by exact nb M W hM _ (bite_le M j _ hjM hiM _), vE, vJ, vA⟩
  refine ⟨?_, vIte, v1⟩
  refine Eq.mpr (congrArg (fun s : Ty.D SI => (cV (vc SI s)).length <= W) (stepI_val r q g0 g TV j)) ?_
  exact Nat.le_trans (codeI M N _ TV _ (q + 1) (g.length + 1) (Nat.le_trans (idx_le q _ TV (j + 1)) hj) hTB hTN
    (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hcI

/-- **the value bound of idxT.** -/
theorem vb_idxT (q g0 M N W : Nat) (g : List Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hcI : cI M N <= W) (hE : cE M N <= W) (hNM : N <= M) (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hDN : g.length + 1 + 1 <= N)
    (tv ng : Tm G (.list .nat)) (p d n : Tm G .nat) (r : Env G)
    (vtv : VB W tv r) (vng : VB W ng r) (vp : VB W p r) (vd : VB W d r) (vn : VB W n r)
    (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hp : den p r = q + 1) (hd : den d r = g.length + 1)
    (hTB : allB M (den tv r)) (hTN : (den tv r).length <= N) (hnM : Nat.le (den n r) M) :
    VB W (idxT tv ng p d n) r := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hP1M : q + 1 <= M := Nat.le_of_lt hq1
  have hc4 : c4 M N <= W := Nat.le_trans (leT _ _) hcI
  have hc3 : c3 M N <= W := Nat.le_trans (leT _ _) hc4
  have hcNN : cNN M <= W := Nat.le_trans (leT _ _) hc3
  have hG1N : g.length + 1 <= N := Nat.le_trans (Nat.le_succ _) hDN
  have hNG : allB q (mapMd (q + 1) (mulL q (g0 :: g))) := allB_mapMd q _
  have hNGN : (mapMd (q + 1) (mulL q (g0 :: g))).length <= N := Nat.le_trans (Nat.le_of_eq (len_NG q g0 g)) hG1N
  have hst : forall j : Nat, j <= M -> (cV (vc SI ((idxN q (g0 :: g) (den tv r) j, (den tv r, (mapMd (q + 1) (mulL q (g0 :: g)),
      (q + 1, g.length + 1)))) : Ty.D SI))).length <= W :=
    fun j hj => Nat.le_trans (codeI M N _ _ _ (q + 1) (g.length + 1) (Nat.le_trans (idx_le q _ _ j) hj) hTB hTN
      (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hcI
  have vNN : VB W (G := G) (.pair p d) r := by
    refine ⟨?_, vp, vd⟩
    show (cV (vc (.prod .nat .nat) ((den p r, den d r) : Ty.D (.prod .nat .nat)))).length <= W
    rw [hp, hd]
    exact Nat.le_trans (codeNN M (q + 1) (g.length + 1) hP1M hDM) hcNN
  have v3 : VB W (G := G) (.pair ng (.pair p d)) r := by
    refine ⟨?_, vng, vNN⟩
    show (cV (vc (.prod (.list .nat) (.prod .nat .nat)) ((den ng r, (den p r, den d r)) : Ty.D (.prod (.list .nat) (.prod .nat .nat))))).length <= W
    rw [hng, hp, hd]
    exact Nat.le_trans (code3 M N _ (q + 1) (g.length + 1) (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc3
  have v4 : VB W (G := G) (.pair tv (.pair ng (.pair p d))) r := by
    refine ⟨?_, vtv, v3⟩
    show (cV (vc (.prod (.list .nat) (.prod (.list .nat) (.prod .nat .nat)))
      ((den tv r, (den ng r, (den p r, den d r))) : Ty.D (.prod (.list .nat) (.prod (.list .nat) (.prod .nat .nat)))))).length <= W
    rw [hng, hp, hd]
    exact Nat.le_trans (code4 M N _ _ (q + 1) (g.length + 1) hTB hTN (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc4
  have ez : den (G := G) (.pair .zero (.pair tv (.pair ng (.pair p d)))) r =
      (((0 : Nat), (den tv r, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) := by
    show (((0 : Nat), (den tv r, (den ng r, (den p r, den d r)))) : Ty.D SI) = _
    rw [hng, hp, hd]
  have ej : forall j : Nat, nrec (den (G := G) (.pair .zero (.pair tv (.pair ng (.pair p d)))) r)
      (fun i acc => den (G := SI :: .nat :: G) stepI (Env.cons acc (Env.cons i r))) j =
      ((idxN q (g0 :: g) (den tv r) j, (den tv r, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SI) :=
    fun j => (congrArg (fun s : Ty.D SI => nrec s (fun i acc => den (G := SI :: .nat :: G) stepI (Env.cons acc (Env.cons i r))) j) ez).trans
      (idx_run r q g0 g (den tv r) _ _ rfl rfl j)
  have vZ : VB W (G := G) (.pair .zero (.pair tv (.pair ng (.pair p d)))) r := by
    refine ⟨?_, by exact nb M W hM 0 (Nat.zero_le M), v4⟩
    refine Eq.mpr (congrArg (fun s : Ty.D SI => (cV (vc SI s)).length <= W) ez) ?_
    exact hst 0 (Nat.zero_le M)
  have vR : VB W (G := G) (.natrec n (.pair .zero (.pair tv (.pair ng (.pair p d)))) stepI) r := by
    refine ⟨?_, vn, vZ, fun j hj => ?_⟩
    · refine Eq.mpr (congrArg (fun s : Ty.D SI => (cV (vc SI s)).length <= W) (ej (den n r))) ?_
      exact hst (den n r) hnM
    · refine Eq.mpr (congrArg (fun s : Ty.D SI => VB W stepI (Env.cons (t := SI) s (Env.cons (t := .nat) j r))) (ej j)) ?_
      exact vb_stepI q g0 M N W g h8 h3 hW hP hPP hS hcI hE hNM hAA hq2 hq1 hDM hDN r (den tv r) j hTB hTN
        (Nat.le_trans hj hnM)
  refine ⟨?_, vR⟩
  show (cV (vc .nat (nrec (den (G := G) (.pair .zero (.pair tv (.pair ng (.pair p d)))) r)
    (fun i acc => den (G := SI :: .nat :: G) stepI (Env.cons acc (Env.cons i r))) (den n r)).1)).length <= W
  rw [ej (den n r)]
  exact nb M W hM _ (Nat.le_trans (idx_le q _ _ (den n r)) hnM)

end

end Found.Pnp3197

#print axioms Found.Pnp3197.cond_le
#print axioms Found.Pnp3197.bite_le
#print axioms Found.Pnp3197.idx_le
#print axioms Found.Pnp3197.codeI
#print axioms Found.Pnp3197.stepI_val
#print axioms Found.Pnp3197.vb_stepI
#print axioms Found.Pnp3197.vb_idxT
