/-
  T330 piece 3194. found/Pnp3194 -- chain 3, step C3-7 s4 (TLA9f-18b, route R2): the value bound of castT. The seed-field
  sum, one and zero are trimmed remainders (qadd_rem, qone_rem, qzero_rem, from rem_divN), so their entries are at most q
  and their lengths at most |g| + 1; hence so is every cast castVN q (g0 :: g) n (allB_castVN, len_castVN). One step stepC
  of castT replaces acc by qaddN (qoneN) acc (stepC_val) and satisfies the value bound (vb_stepC, from vb_qoneT and
  vb_qaddT of Pnp3193), and so castT satisfies the value bound (vb_castT).
    * qadd_rem, qone_rem, qzero_rem, allB_qaddN, len_qaddN, allB_qoneN, len_qoneN, allB_qzeroN, len_qzeroN,
      allB_castVN, len_castVN, stepC_val, vb_stepC, vb_castT.
  CIC dependence: none.
-/
import found.Pnp3193
import found.Pnp3143
namespace Found.Pnp3194
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3120 (remF rem_divN)
open Found.Pnp3132 (trimN)
open Found.Pnp3140 (addMN qaddN qoneN qzeroN)
open Found.Pnp3141 (qaddT qoneT qzeroT den_qaddT den_qoneT den_qzeroT)
open Found.Pnp3142 (castVN)
open Found.Pnp3143 (SC stepC castT cast_run)
open Found.Pnp3159 (le3)
open Found.Pnp3169 (allB_remF len_remF allB_mapMd)
open Found.Pnp3171 (cS)
open Found.Pnp3177 (allB_trimN len_trimN)
open Found.Pnp3179 (cPP)
open Found.Pnp3188 (cNN codeNN c3 code3 c4 code4)
open Found.Pnp3189 (leT leH len_NG)
open Found.Pnp3193 (vb_qaddT vb_qoneT vb_qzeroT)
open LibMod (md)

theorem qadd_rem (q g0 : Nat) (g a b : List Nat) :
    qaddN q (g0 :: g) a b = trimN (remF q (mapMd (q + 1) (mulL q (g0 :: g))) (g.length + 1) (trimN (addMN q a b))) :=
  congrArg trimN (rem_divN q g0 g (trimN (addMN q a b)))

theorem qone_rem (q g0 : Nat) (g : List Nat) :
    qoneN q (g0 :: g) = trimN (remF q (mapMd (q + 1) (mulL q (g0 :: g))) (g.length + 1) (trimN [md (q + 1) 1])) :=
  congrArg trimN (rem_divN q g0 g (trimN [md (q + 1) 1]))

theorem qzero_rem (q g0 : Nat) (g : List Nat) :
    qzeroN q (g0 :: g) = trimN (remF q (mapMd (q + 1) (mulL q (g0 :: g))) (g.length + 1) []) :=
  congrArg trimN (rem_divN q g0 g [])

theorem h1g (g : List Nat) : 1 <= g.length + 1 := Nat.succ_le_succ (Nat.zero_le _)

theorem allB_qaddN (q g0 : Nat) (g a b : List Nat) : allB q (qaddN q (g0 :: g) a b) :=
  Eq.mpr (congrArg (allB q) (qadd_rem q g0 g a b)) (allB_trimN q _ (allB_remF q _ _ _))

theorem len_qaddN (q g0 : Nat) (g a b : List Nat) : (qaddN q (g0 :: g) a b).length <= g.length + 1 :=
  Eq.mpr (congrArg (fun l : List Nat => l.length <= g.length + 1) (qadd_rem q g0 g a b))
    (Nat.le_trans (len_trimN _) (len_remF q _ _ (h1g g) _))

theorem allB_qoneN (q g0 : Nat) (g : List Nat) : allB q (qoneN q (g0 :: g)) :=
  Eq.mpr (congrArg (allB q) (qone_rem q g0 g)) (allB_trimN q _ (allB_remF q _ _ _))

theorem len_qoneN (q g0 : Nat) (g : List Nat) : (qoneN q (g0 :: g)).length <= g.length + 1 :=
  Eq.mpr (congrArg (fun l : List Nat => l.length <= g.length + 1) (qone_rem q g0 g))
    (Nat.le_trans (len_trimN _) (len_remF q _ _ (h1g g) _))

theorem allB_qzeroN (q g0 : Nat) (g : List Nat) : allB q (qzeroN q (g0 :: g)) :=
  Eq.mpr (congrArg (allB q) (qzero_rem q g0 g)) (allB_trimN q _ (allB_remF q _ _ _))

theorem len_qzeroN (q g0 : Nat) (g : List Nat) : (qzeroN q (g0 :: g)).length <= g.length + 1 :=
  Eq.mpr (congrArg (fun l : List Nat => l.length <= g.length + 1) (qzero_rem q g0 g))
    (Nat.le_trans (len_trimN _) (len_remF q _ _ (h1g g) _))

theorem allB_castVN (q g0 : Nat) (g : List Nat) : forall n : Nat, allB q (castVN q (g0 :: g) n)
  | 0 => allB_qzeroN q g0 g
  | n + 1 => allB_qaddN q g0 g (qoneN q (g0 :: g)) (castVN q (g0 :: g) n)

theorem len_castVN (q g0 : Nat) (g : List Nat) : forall n : Nat, (castVN q (g0 :: g) n).length <= g.length + 1
  | 0 => len_qzeroN q g0 g
  | n + 1 => len_qaddN q g0 g (qoneN q (g0 :: g)) (castVN q (g0 :: g) n)

section
variable {G : List Ty}

theorem stepC_val (r : Env G) (q g0 : Nat) (g acc : List Nat) (j : Nat) :
    den (G := SC :: .nat :: G) stepC (Env.cons (t := SC)
      ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) (Env.cons (t := .nat) j r)) =
      ((qaddN q (g0 :: g) (qoneN q (g0 :: g)) acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) := by
  have h := den_qaddT (G := SC :: .nat :: G) q g0 g
    (qoneT (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.var .z)))))
    (.fst (.var .z)) (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.var .z))))
    (Env.cons (t := SC) ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) (Env.cons (t := .nat) j r))
    rfl rfl rfl
  have h1 := den_qoneT (G := SC :: .nat :: G) q g0 g (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z))))
    (.snd (.snd (.snd (.var .z))))
    (Env.cons (t := SC) ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) (Env.cons (t := .nat) j r))
    rfl rfl rfl
  rw [h1] at h
  exact congrArg (fun z => ((z, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC)) h

/-- **one cast step satisfies the value bound.** -/
theorem vb_stepC (q g0 M N W : Nat) (g : List Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hc4 : c4 M N <= W) (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hDN : g.length + 1 + 1 <= N)
    (r : Env G) (acc : List Nat) (j : Nat) (hcB : allB q acc) (hcN : acc.length <= N) :
    VB W stepC (Env.cons (t := SC) ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC)
      (Env.cons (t := .nat) j r)) := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hP1M : q + 1 <= M := Nat.le_of_lt hq1
  have hc3 : c3 M N <= W := Nat.le_trans (leT _ _) hc4
  have hcNN : cNN M <= W := Nat.le_trans (leT _ _) hc3
  have hL : cL M N <= W := Nat.le_trans (leH _ _) hc4
  have hcl : forall u : List Nat, allB M u -> u.length <= N -> (cV (vc (.list .nat) u)).length <= W := fun u hu hn =>
    Nat.le_trans (codeL M N u hu hn) hL
  have hNG : allB q (mapMd (q + 1) (mulL q (g0 :: g))) := allB_mapMd q _
  have hNGN : (mapMd (q + 1) (mulL q (g0 :: g))).length <= N :=
    Nat.le_trans (Nat.le_of_eq (len_NG q g0 g)) (Nat.le_trans (Nat.le_succ _) hDN)
  have hG1N : g.length + 1 <= N := Nat.le_trans (Nat.le_succ _) hDN
  have v0 : VB W (G := SC :: .nat :: G) (.var .z) (Env.cons (t := SC)
      ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) (Env.cons (t := .nat) j r)) :=
    Nat.le_trans (code4 M N acc _ (q + 1) (g.length + 1) (allB_mono q M hqM _ hcB) hcN (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc4
  have v1 : VB W (G := SC :: .nat :: G) (.snd (.var .z)) (Env.cons (t := SC)
      ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) (Env.cons (t := .nat) j r)) :=
    ⟨Nat.le_trans (code3 M N _ (q + 1) (g.length + 1) (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc3, v0⟩
  have v2 : VB W (G := SC :: .nat :: G) (.snd (.snd (.var .z))) (Env.cons (t := SC)
      ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) (Env.cons (t := .nat) j r)) :=
    ⟨Nat.le_trans (codeNN M (q + 1) (g.length + 1) hP1M hDM) hcNN, v1⟩
  have vX : VB W (G := SC :: .nat :: G) (.fst (.snd (.var .z))) (Env.cons (t := SC)
      ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) (Env.cons (t := .nat) j r)) :=
    ⟨by exact hcl _ (allB_mono q M hqM _ hNG) hNGN, v1⟩
  have vY : VB W (G := SC :: .nat :: G) (.fst (.snd (.snd (.var .z)))) (Env.cons (t := SC)
      ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) (Env.cons (t := .nat) j r)) :=
    ⟨by exact nb M W hM (q + 1) hP1M, v2⟩
  have vZ : VB W (G := SC :: .nat :: G) (.snd (.snd (.snd (.var .z)))) (Env.cons (t := SC)
      ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) (Env.cons (t := .nat) j r)) :=
    ⟨by exact nb M W hM (g.length + 1) hDM, v2⟩
  have vA : VB W (G := SC :: .nat :: G) (.fst (.var .z)) (Env.cons (t := SC)
      ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) (Env.cons (t := .nat) j r)) :=
    ⟨by exact hcl acc (allB_mono q M hqM _ hcB) hcN, v0⟩
  have vO := vb_qoneT q M N W (g.length + 1) h8 h3 hW hP hS hAA hq2 hq1 (h1g g) hDN
    (G := SC :: .nat :: G) (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.var .z))))
    (Env.cons (t := SC) ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) (Env.cons (t := .nat) j r))
    vX vY vZ rfl rfl (by exact hNG) (by exact hNGN)
  have eO := den_qoneT (G := SC :: .nat :: G) q g0 g (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z))))
    (.snd (.snd (.snd (.var .z))))
    (Env.cons (t := SC) ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) (Env.cons (t := .nat) j r))
    rfl rfl rfl
  have vQ := vb_qaddT q M N W (g.length + 1) h8 h3 hW hP hPP hS hAA hq2 hq1 (h1g g) hDN
    (G := SC :: .nat :: G) (qoneT (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.var .z)))))
    (.fst (.var .z)) (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.var .z))))
    (Env.cons (t := SC) ((acc, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) (Env.cons (t := .nat) j r))
    vO vA vX vY vZ rfl rfl
    (Eq.mpr (congrArg (allB q) eO) (allB_qoneN q g0 g))
    (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eO) (Nat.le_trans (len_qoneN q g0 g) hG1N))
    (by exact hcB) (by exact hcN) (by exact hNG) (by exact hNGN)
  refine ⟨?_, vQ, v1⟩
  refine Eq.mpr (congrArg (fun s : Ty.D SC => (cV (vc SC s)).length <= W) (stepC_val r q g0 g acc j)) ?_
  exact Nat.le_trans (code4 M N _ _ (q + 1) (g.length + 1) (allB_mono q M hqM _ (allB_qaddN q g0 g _ acc))
    (Nat.le_trans (len_qaddN q g0 g _ acc) hG1N) (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc4

/-- **the value bound of castT.** -/
theorem vb_castT (q g0 M N W : Nat) (g : List Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hc4 : c4 M N <= W) (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hDN : g.length + 1 + 1 <= N)
    (ng : Tm G (.list .nat)) (p d n : Tm G .nat) (r : Env G)
    (vng : VB W ng r) (vp : VB W p r) (vd : VB W d r) (vn : VB W n r)
    (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hp : den p r = q + 1) (hd : den d r = g.length + 1) :
    VB W (castT ng p d n) r := by
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hP1M : q + 1 <= M := Nat.le_of_lt hq1
  have hc3 : c3 M N <= W := Nat.le_trans (leT _ _) hc4
  have hcNN : cNN M <= W := Nat.le_trans (leT _ _) hc3
  have hL : cL M N <= W := Nat.le_trans (leH _ _) hc4
  have hNG : allB q (mapMd (q + 1) (mulL q (g0 :: g))) := allB_mapMd q _
  have hNGN : (mapMd (q + 1) (mulL q (g0 :: g))).length <= N :=
    Nat.le_trans (Nat.le_of_eq (len_NG q g0 g)) (Nat.le_trans (Nat.le_succ _) hDN)
  have hG1N : g.length + 1 <= N := Nat.le_trans (Nat.le_succ _) hDN
  have hst : forall j : Nat, (cV (vc SC ((castVN q (g0 :: g) j, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC))).length <= W :=
    fun j => Nat.le_trans (code4 M N _ _ (q + 1) (g.length + 1) (allB_mono q M hqM _ (allB_castVN q g0 g j))
      (Nat.le_trans (len_castVN q g0 g j) hG1N) (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc4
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
  have vz := vb_qzeroT q M N W (g.length + 1) h8 h3 hW hP hS hAA hq2 hq1 (h1g g) hDN ng p d r vng vp vd hp hd
    (Eq.mpr (congrArg (allB q) hng) hNG) (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) hng) hNGN)
  have ez : den (G := G) (.pair (qzeroT ng p d) (.pair ng (.pair p d))) r =
      ((qzeroN q (g0 :: g), (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) := by
    show ((den (qzeroT ng p d) r, (den ng r, (den p r, den d r))) : Ty.D SC) = _
    rw [den_qzeroT q g0 g ng p d r hp hng hd, hng, hp, hd]
  have ej : forall j : Nat, nrec (den (G := G) (.pair (qzeroT ng p d) (.pair ng (.pair p d))) r)
      (fun i acc => den (G := SC :: .nat :: G) stepC (Env.cons acc (Env.cons i r))) j =
      ((castVN q (g0 :: g) j, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1))) : Ty.D SC) :=
    fun j => (congrArg (fun s : Ty.D SC => nrec s (fun i acc => den (G := SC :: .nat :: G) stepC (Env.cons acc (Env.cons i r))) j) ez).trans
      (cast_run r q g0 g _ _ rfl rfl j)
  have vZ : VB W (G := G) (.pair (qzeroT ng p d) (.pair ng (.pair p d))) r := by
    refine ⟨?_, vz, v3⟩
    refine Eq.mpr (congrArg (fun s : Ty.D SC => (cV (vc SC s)).length <= W) ez) ?_
    exact hst 0
  have vR : VB W (G := G) (.natrec n (.pair (qzeroT ng p d) (.pair ng (.pair p d))) stepC) r := by
    refine ⟨?_, vn, vZ, fun j _ => ?_⟩
    · refine Eq.mpr (congrArg (fun s : Ty.D SC => (cV (vc SC s)).length <= W) (ej (den n r))) ?_
      exact hst (den n r)
    · refine Eq.mpr (congrArg (fun s : Ty.D SC => VB W stepC (Env.cons (t := SC) s (Env.cons (t := .nat) j r))) (ej j)) ?_
      exact vb_stepC q g0 M N W g h8 h3 hW hP hPP hS hc4 hAA hq2 hq1 hDM hDN r _ j (allB_castVN q g0 g j)
        (Nat.le_trans (len_castVN q g0 g j) hG1N)
  refine ⟨?_, vR⟩
  show (cV (vc (.list .nat) (nrec (den (G := G) (.pair (qzeroT ng p d) (.pair ng (.pair p d))) r)
    (fun i acc => den (G := SC :: .nat :: G) stepC (Env.cons acc (Env.cons i r))) (den n r)).1)).length <= W
  rw [ej (den n r)]
  exact Nat.le_trans (codeL M N _ (allB_mono q M hqM _ (allB_castVN q g0 g (den n r))) (Nat.le_trans (len_castVN q g0 g (den n r)) hG1N)) hL

end

end Found.Pnp3194

#print axioms Found.Pnp3194.qadd_rem
#print axioms Found.Pnp3194.qone_rem
#print axioms Found.Pnp3194.qzero_rem
#print axioms Found.Pnp3194.h1g
#print axioms Found.Pnp3194.allB_qaddN
#print axioms Found.Pnp3194.len_qaddN
#print axioms Found.Pnp3194.allB_qoneN
#print axioms Found.Pnp3194.len_qoneN
#print axioms Found.Pnp3194.allB_qzeroN
#print axioms Found.Pnp3194.len_qzeroN
#print axioms Found.Pnp3194.allB_castVN
#print axioms Found.Pnp3194.len_castVN
#print axioms Found.Pnp3194.stepC_val
#print axioms Found.Pnp3194.vb_stepC
#print axioms Found.Pnp3194.vb_castT
