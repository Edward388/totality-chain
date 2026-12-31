/-
  T330 piece 3201. found/Pnp3201 -- chain 3, step C3-7 s4 (TLA9f-18i, route R2): the value bound of vcatT. vcat V E puts
  every c of E in front of every vector of V, so it has |E| * |V| vectors (len_vcat), each one entry longer (allBB_vcat).
  The listrec of vcatT has states (vcat V tl, V) (vcat_run of Pnp3128); one step is a preT (vb_preT of Pnp3200) followed
  by an append (vb_app), so vcatT satisfies the value bound when |E| * |V| <= K and the codes fit in W (vb_vcatT).
    * len_kapp, allBB_kapp, len_vcat, allBB_vcat, cQQ, codeQQ, vb_vcatT.
  CIC dependence: none.
-/
import found.Pnp3200
namespace Found.Pnp3201
set_option autoImplicit false
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (appT den_app)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3003 (vb_app)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL)
open Found.Pnp3007 (allBB cLL codeLL len_app')
open Found.Pnp3128 (preT vcatT vcat_run app_eq)
open Found.Pnp3200 (allBB_mono allBB_pre len_preL cPN vb_preT)
open LibAccQElems (pre vcat)

theorem len_kapp (a b : List (List Nat)) : (LibKumUnits.app a b).length = a.length + b.length :=
  (congrArg List.length (app_eq a b)).trans (len_app' a b)

theorem allBB_kapp (M B : Nat) : forall a b : List (List Nat), allBB M B a -> allBB M B b -> allBB M B (LibKumUnits.app a b) := by
  intro a b ha hb
  refine Eq.mpr (congrArg (allBB M B) (app_eq a b)) ?_
  induction a with
  | nil => exact hb
  | cons x a ih => exact ⟨ha.1, ih ha.2⟩

theorem len_vcat (V : List (List Nat)) : forall E : List Nat, (vcat V E).length = E.length * V.length
  | [] => (Nat.zero_mul _).symm
  | c :: E => ((len_kapp (pre c V) (vcat V E)).trans (congrArg (fun k => (pre c V).length + k) (len_vcat V E))).trans
      (((congrArg (fun k => k + E.length * V.length) (len_preL c V)).trans (Nat.add_comm _ _)).trans (Nat.succ_mul _ _).symm)

theorem allBB_vcat (M B0 B : Nat) (V : List (List Nat)) (hV : allBB M B0 V) (hB : B0 + 1 <= B) :
    forall E : List Nat, allB M E -> allBB M B (vcat V E)
  | [], _ => True.intro
  | c :: E, h => allBB_kapp M B _ _ (allBB_pre M B0 B c h.1 hB V hV) (allBB_vcat M B0 B V hV hB E h.2)

/-- the code bound of a (vector list, vector list) state. -/
def cQQ (M B K : Nat) : Nat := cLL M B K + cLL M B K + 2 + cLL M B K

theorem codeQQ (M B K : Nat) (L L' : List (List Nat)) (hL : allBB M B L) (hn : L.length <= K) (hL' : allBB M B L')
    (hn' : L'.length <= K) : (cV (vc (.prod (.list (.list .nat)) (.list (.list .nat))) ((L, L') : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))))).length <= cQQ M B K := by
  show (Found.Pnp4.enc (cV (vcL (vc (.list .nat)) L)) (cV (vcL (vc (.list .nat)) L'))).length <= _
  rw [enc_len]
  have h1 := codeLL M B K L hL hn
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1) (Nat.le_refl 2)) (codeLL M B K L' hL' hn')

section
variable {G : List Ty}

/-- **the value bound of vcatT.** -/
theorem vb_vcatT (M B0 B K W : Nat) (hM : 6 * M + 2 <= W) (hL : cL M B <= W) (hLL : cLL M B K <= W)
    (hPN : cPN M B K <= W) (hQQ : cQQ M B K <= W) (hB : B0 + 1 <= B)
    (V : Tm G (.list (.list .nat))) (E : Tm G (.list .nat)) (r : Env G) (vV : VB W V r) (vE : VB W E r)
    (hVB : allBB M B0 (den V r)) (hVK : (den V r).length <= K) (hEB : allB M (den E r))
    (hEK : (den E r).length * (den V r).length <= K) :
    VB W (vcatT V E) r := by
  have hB0 : B0 <= B := Nat.le_trans (Nat.le_succ B0) hB
  generalize hVv : den V r = Vv at hVB hVK hEK
  have hVB' : allBB M B Vv := allBB_mono M B0 B hB0 Vv hVB
  have hfin := vcat_run r Vv (den E r)
  have step : forall (c : Nat) (tl : List Nat), (allB M (c :: tl) /\ (c :: tl).length * Vv.length <= K) ->
      VB W (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (.pair (appT (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z))) (Env.cons (t := (.prod (.list (.list .nat)) (.list (.list .nat)))) ((vcat Vv tl, Vv) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) := by
    intro c tl h
    have hc : c <= M := h.1.1
    have htK : tl.length * Vv.length <= K :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul _ _).symm) h.2)
    have hstep : den (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (.pair (appT (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z))) (Env.cons (t := (.prod (.list (.list .nat)) (.list (.list .nat)))) ((vcat Vv tl, Vv) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) = ((vcat Vv (c :: tl), Vv) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) :=
      (congrArg (fun s : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat))) => den (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (.pair (appT (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z))) (Env.cons (t := (.prod (.list (.list .nat)) (.list (.list .nat)))) s (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r)))) (vcat_run r Vv tl)).symm.trans
        (vcat_run r Vv (c :: tl))
    have hTB : allBB M B (vcat Vv tl) := allBB_vcat M B0 B Vv hVB hB tl h.1.2
    have hTK : (vcat Vv tl).length <= K := Nat.le_trans (Nat.le_of_eq (len_vcat Vv tl)) htK
    have hNB : allBB M B (vcat Vv (c :: tl)) := allBB_vcat M B0 B Vv hVB hB (c :: tl) h.1
    have hNK : (vcat Vv (c :: tl)).length <= K := Nat.le_trans (Nat.le_of_eq (len_vcat Vv (c :: tl))) h.2
    have v0 : VB W (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (.var .z) (Env.cons (t := (.prod (.list (.list .nat)) (.list (.list .nat)))) ((vcat Vv tl, Vv) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) :=
      Nat.le_trans (codeQQ M B K _ _ hTB hTK hVB' hVK) hQQ
    have vS : VB W (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (.snd (.var .z)) (Env.cons (t := (.prod (.list (.list .nat)) (.list (.list .nat)))) ((vcat Vv tl, Vv) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) :=
      ⟨by exact Nat.le_trans (codeLL M B K Vv hVB' hVK) hLL, v0⟩
    have vF : VB W (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (.fst (.var .z)) (Env.cons (t := (.prod (.list (.list .nat)) (.list (.list .nat)))) ((vcat Vv tl, Vv) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) :=
      ⟨by exact Nat.le_trans (codeLL M B K _ hTB hTK) hLL, v0⟩
    have vC : VB W (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (.var (.s .z)) (Env.cons (t := (.prod (.list (.list .nat)) (.list (.list .nat)))) ((vcat Vv tl, Vv) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) := by exact nb M W hM c hc
    have vP := vb_preT M B0 B K W hM hL hLL hPN hB (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (.var (.s .z)) (.snd (.var .z)) (Env.cons (t := (.prod (.list (.list .nat)) (.list (.list .nat)))) ((vcat Vv tl, Vv) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) vC vS
      hc hVB hVK
    have hap := (den_app (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z)) (Env.cons (t := (.prod (.list (.list .nat)) (.list (.list .nat)))) ((vcat Vv tl, Vv) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r)))).symm.trans
      (congrArg Prod.fst hstep)
    have vA : VB W (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (appT (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (Env.cons (t := (.prod (.list (.list .nat)) (.list (.list .nat)))) ((vcat Vv tl, Vv) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) :=
      vb_app W _ _ (Env.cons (t := (.prod (.list (.list .nat)) (.list (.list .nat)))) ((vcat Vv tl, Vv) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) vP vF
        (Eq.mpr (congrArg (fun l : List (List Nat) => (cV (vcL (vc (.list .nat)) l)).length <= W) hap)
          (Nat.le_trans (codeLL M B K _ hNB hNK) hLL))
    refine ⟨?_, vA, vS⟩
    exact Eq.mpr (congrArg (fun s : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat))) => (cV (vc (.prod (.list (.list .nat)) (.list (.list .nat))) s)).length <= W) hstep)
      (Nat.le_trans (codeQQ M B K _ _ hNB hNK hVB' hVK) hQQ)
  have hRB : allBB M B (vcat Vv (den E r)) := allBB_vcat M B0 B Vv hVB hB _ hEB
  have hRK : (vcat Vv (den E r)).length <= K := Nat.le_trans (Nat.le_of_eq (len_vcat Vv _)) hEK
  have vZ : VB W (G := G) (.pair (Tm.nil (t := .list .nat)) V) r :=
    ⟨by
      show (cV (vc (.prod (.list (.list .nat)) (.list (.list .nat))) ((([] : List (List Nat)), den V r) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))))).length <= W
      rw [hVv]
      exact Nat.le_trans (codeQQ M B K [] Vv True.intro (Nat.zero_le K) hVB' hVK) hQQ,
      by exact Nat.le_trans (codeLL M B K [] True.intro (Nat.zero_le K)) hLL, vV⟩
  have vR : VB W (G := G) (.listrec E (.pair (Tm.nil (t := .list .nat)) V) (.pair (appT (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z)))) r := by
    refine ⟨?_, vE, vZ, ?_⟩
    · show (cV (vc (.prod (.list (.list .nat)) (.list (.list .nat))) (lrec ((([] : List (List Nat)), den V r) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) (fun c tl s =>
        den (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (.pair (appT (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z))) (Env.cons s (Env.cons c (Env.cons tl r)))) (den E r)))).length <= W
      rw [hVv]
      exact Eq.mpr (congrArg (fun s : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat))) => (cV (vc (.prod (.list (.list .nat)) (.list (.list .nat))) s)).length <= W) hfin)
        (Nat.le_trans (codeQQ M B K _ _ hRB hRK hVB' hVK) hQQ)
    · show lrec True (fun x tl q => q /\ VB W (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (.pair (appT (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z)))
        (Env.cons (lrec ((([] : List (List Nat)), den V r) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) (fun c tl s =>
          den (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (.pair (appT (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z))) (Env.cons s (Env.cons c (Env.cons tl r)))) tl) (Env.cons x (Env.cons tl r))))
        (den E r)
      rw [hVv]
      exact rec_inv _ (fun l : List Nat => allB M l /\ l.length * Vv.length <= K)
        (fun c tl h => Eq.mpr (congrArg (fun s : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat))) => VB W (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (.pair (appT (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z))) (Env.cons (t := (.prod (.list (.list .nat)) (.list (.list .nat)))) s (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))))
            (vcat_run r Vv tl)) (step c tl h))
        (fun _ _ h => ⟨h.1.2, Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul _ _).symm) h.2)⟩) (den E r) ⟨hEB, hEK⟩
  refine ⟨?_, vR⟩
  show (cV (vc (.list (.list .nat)) (lrec ((([] : List (List Nat)), den V r) : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat)))) (fun c tl s =>
    den (G := (.prod (.list (.list .nat)) (.list (.list .nat)) :: .nat :: .list .nat :: G)) (.pair (appT (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z))) (Env.cons s (Env.cons c (Env.cons tl r)))) (den E r)).1)).length <= W
  rw [hVv]
  exact Eq.mpr (congrArg (fun s : Ty.D (.prod (.list (.list .nat)) (.list (.list .nat))) => (cV (vc (.list (.list .nat)) s.1)).length <= W) hfin)
    (Nat.le_trans (codeLL M B K _ hRB hRK) hLL)

end

end Found.Pnp3201

#print axioms Found.Pnp3201.len_kapp
#print axioms Found.Pnp3201.allBB_kapp
#print axioms Found.Pnp3201.len_vcat
#print axioms Found.Pnp3201.allBB_vcat
#print axioms Found.Pnp3201.codeQQ
#print axioms Found.Pnp3201.vb_vcatT
