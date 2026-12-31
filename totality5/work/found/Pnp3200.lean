/-
  T330 piece 3200. found/Pnp3200 -- chain 3, step C3-7 s4 (TLA9f-18h, route R2): value bounds of qvT and preT. The reduced
  class qvT v ng p d is the reduction step of Pnp3193 (vb_qvT). The prefix map pre c V puts c in front of every vector,
  so vectors of length at most B0 with entries at most M become vectors of length at most B >= B0 + 1 (allBB_pre) and the
  count stays (len_preL). The listrec of preT has states (pre c tl, c) (pre_run of Pnp3128); each step adds one vector
  (vb_preB), so preT satisfies the value bound when the codes cL M B, cLL M B K and cPN M B K fit in W (vb_preT).
    * vb_qvT, allBB_mono, allBB_pre, len_preL, cPN, codePN, vb_preB, vb_preT.
  CIC dependence: none.
-/
import found.Pnp3199
import found.Pnp3152
namespace Found.Pnp3200
set_option autoImplicit false
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2999 (cvN_le)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3007 (allBB cLL codeLL)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3128 (preT pre_run)
open Found.Pnp3152 (qvT)
open Found.Pnp3171 (cS)
open Found.Pnp3193 (vb_qred)
open LibAccQElems (pre)

section
variable {G : List Ty}

/-- **the value bound of the reduced class.** -/
theorem vb_qvT (q M N W D : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hS : cS M N <= W)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M) (h1 : 1 <= D) (hDN : D + 1 <= N)
    (v ng : Tm G (.list .nat)) (p d : Tm G .nat) (r : Env G)
    (hv : VB W v r) (hng : VB W ng r) (hpv : VB W p r) (hdv : VB W d r)
    (hp : den p r = q + 1) (hD : den d r = D)
    (hvB : allB q (den v r)) (hvN : (den v r).length <= N) (hgB : allB q (den ng r)) (hgN : (den ng r).length <= N) :
    VB W (qvT v ng p d) r :=
  vb_qred q M N W D h8 h3 hW hP hS hAA hq2 hq1 h1 hDN v ng p d r hv hng hpv hdv hp hD hvB hvN hgB hgN

end

theorem allBB_mono (M B0 B : Nat) (hB : B0 <= B) : forall V : List (List Nat), allBB M B0 V -> allBB M B V
  | [], _ => True.intro
  | _ :: V, h => ⟨⟨h.1.1, Nat.le_trans h.1.2 hB⟩, allBB_mono M B0 B hB V h.2⟩

theorem allBB_pre (M B0 B c : Nat) (hc : c <= M) (hB : B0 + 1 <= B) :
    forall V : List (List Nat), allBB M B0 V -> allBB M B (pre c V)
  | [], _ => True.intro
  | _ :: V, h => ⟨⟨⟨hc, h.1.1⟩, Nat.le_trans (Nat.succ_le_succ h.1.2) hB⟩, allBB_pre M B0 B c hc hB V h.2⟩

theorem len_preL (c : Nat) : forall V : List (List Nat), (pre c V).length = V.length
  | [] => rfl
  | _ :: V => congrArg Nat.succ (len_preL c V)

/-- the code bound of a (vector list, number) state. -/
def cPN (M B K : Nat) : Nat := cLL M B K + cLL M B K + 2 + (6 * M + 2)

theorem codePN (M B K : Nat) (L : List (List Nat)) (c : Nat) (hL : allBB M B L) (hn : L.length <= K) (hc : c <= M) :
    (cV (vc (.prod (.list (.list .nat)) .nat) ((L, c) : Ty.D (.prod (.list (.list .nat)) .nat)))).length <= cPN M B K := by
  show (Found.Pnp4.enc (cV (vcL (vc (.list .nat)) L)) (cV (vcN c))).length <= _
  rw [enc_len]
  have h1 := codeLL M B K L hL hn
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1) (Nat.le_refl 2)) (cvN_le c M hc)

section
variable {G : List Ty}

/-- **one prefix step satisfies the value bound.** -/
theorem vb_preB (M B0 B K W : Nat) (hM : 6 * M + 2 <= W) (hL : cL M B <= W) (hLL : cLL M B K <= W) (hPN : cPN M B K <= W)
    (hB : B0 + 1 <= B) (r : Env G) (c : Nat) (v : List Nat) (tl : List (List Nat)) (hc : c <= M)
    (hvt : allBB M B0 (v :: tl)) (hK : (v :: tl).length <= K) :
    VB W (G := .prod (.list (.list .nat)) .nat :: .list .nat :: .list (.list .nat) :: G) (.pair (.cons (.cons (.snd (.var .z)) (.var (.s .z))) (.fst (.var .z))) (.snd (.var .z))) (Env.cons (t := .prod (.list (.list .nat)) .nat) ((LibAccQElems.pre c tl, c) : Ty.D (.prod (.list (.list .nat)) .nat)) (Env.cons (t := .list .nat) v (Env.cons (t := .list (.list .nat)) tl r))) := by
  have hB0 : B0 <= B := Nat.le_trans (Nat.le_succ B0) hB
  have htB : allBB M B (pre c tl) := allBB_pre M B0 B c hc hB tl hvt.2
  have htK : (pre c tl).length <= K := Nat.le_trans (Nat.le_of_eq (len_preL c tl)) (Nat.le_trans (Nat.le_succ _) hK)
  have v0 : VB W (G := .prod (.list (.list .nat)) .nat :: .list .nat :: .list (.list .nat) :: G) (.var .z) (Env.cons (t := .prod (.list (.list .nat)) .nat) ((LibAccQElems.pre c tl, c) : Ty.D (.prod (.list (.list .nat)) .nat)) (Env.cons (t := .list .nat) v (Env.cons (t := .list (.list .nat)) tl r))) :=
    Nat.le_trans (codePN M B K _ c htB htK hc) hPN
  have vS : VB W (G := .prod (.list (.list .nat)) .nat :: .list .nat :: .list (.list .nat) :: G) (.snd (.var .z)) (Env.cons (t := .prod (.list (.list .nat)) .nat) ((LibAccQElems.pre c tl, c) : Ty.D (.prod (.list (.list .nat)) .nat)) (Env.cons (t := .list .nat) v (Env.cons (t := .list (.list .nat)) tl r))) :=
    ⟨by exact nb M W hM c hc, v0⟩
  have vV : VB W (G := .prod (.list (.list .nat)) .nat :: .list .nat :: .list (.list .nat) :: G) (.var (.s .z)) (Env.cons (t := .prod (.list (.list .nat)) .nat) ((LibAccQElems.pre c tl, c) : Ty.D (.prod (.list (.list .nat)) .nat)) (Env.cons (t := .list .nat) v (Env.cons (t := .list (.list .nat)) tl r))) :=
    by exact Nat.le_trans (codeL M B v hvt.1.1 (Nat.le_trans hvt.1.2 hB0)) hL
  have vCv : VB W (G := .prod (.list (.list .nat)) .nat :: .list .nat :: .list (.list .nat) :: G)
      (.cons (.snd (.var .z)) (.var (.s .z))) (Env.cons (t := .prod (.list (.list .nat)) .nat) ((LibAccQElems.pre c tl, c) : Ty.D (.prod (.list (.list .nat)) .nat)) (Env.cons (t := .list .nat) v (Env.cons (t := .list (.list .nat)) tl r))) :=
    ⟨by exact Nat.le_trans (codeL M B (c :: v) ⟨hc, hvt.1.1⟩ (Nat.le_trans (Nat.succ_le_succ hvt.1.2) hB)) hL, vS, vV⟩
  have vF : VB W (G := .prod (.list (.list .nat)) .nat :: .list .nat :: .list (.list .nat) :: G) (.fst (.var .z)) (Env.cons (t := .prod (.list (.list .nat)) .nat) ((LibAccQElems.pre c tl, c) : Ty.D (.prod (.list (.list .nat)) .nat)) (Env.cons (t := .list .nat) v (Env.cons (t := .list (.list .nat)) tl r))) :=
    ⟨by exact Nat.le_trans (codeLL M B K _ htB htK) hLL, v0⟩
  have hnew : allBB M B ((c :: v) :: pre c tl) := ⟨⟨⟨hc, hvt.1.1⟩, Nat.le_trans (Nat.succ_le_succ hvt.1.2) hB⟩, htB⟩
  have hnK : ((c :: v) :: pre c tl).length <= K := Nat.le_trans (Nat.succ_le_succ (Nat.le_of_eq (len_preL c tl))) hK
  have vO : VB W (G := .prod (.list (.list .nat)) .nat :: .list .nat :: .list (.list .nat) :: G)
      (.cons (.cons (.snd (.var .z)) (.var (.s .z))) (.fst (.var .z))) (Env.cons (t := .prod (.list (.list .nat)) .nat) ((LibAccQElems.pre c tl, c) : Ty.D (.prod (.list (.list .nat)) .nat)) (Env.cons (t := .list .nat) v (Env.cons (t := .list (.list .nat)) tl r))) :=
    ⟨by exact Nat.le_trans (codeLL M B K _ hnew hnK) hLL, vCv, vF⟩
  exact ⟨by exact Nat.le_trans (codePN M B K _ c hnew hnK hc) hPN, vO, vS⟩

/-- **the value bound of preT.** -/
theorem vb_preT (M B0 B K W : Nat) (hM : 6 * M + 2 <= W) (hL : cL M B <= W) (hLL : cLL M B K <= W) (hPN : cPN M B K <= W)
    (hB : B0 + 1 <= B) (c : Tm G .nat) (V : Tm G (.list (.list .nat))) (r : Env G) (vc0 : VB W c r) (vV : VB W V r)
    (hc : Nat.le (den c r) M) (hVB : allBB M B0 (den V r)) (hVK : (den V r).length <= K) :
    VB W (preT c V) r := by
  have hB0 : B0 <= B := Nat.le_trans (Nat.le_succ B0) hB
  have hfin := pre_run r (den c r) (den V r)
  have hPB : allBB M B (pre (den c r) (den V r)) := allBB_pre M B0 B _ hc hB _ hVB
  have hPK : (pre (den c r) (den V r)).length <= K := Nat.le_trans (Nat.le_of_eq (len_preL _ _)) hVK
  have vZ : VB W (G := G) (.pair (Tm.nil (t := .list .nat)) c) r :=
    ⟨Nat.le_trans (codePN M B K [] (den c r) True.intro (Nat.zero_le K) hc) hPN,
      by exact Nat.le_trans (codeLL M B K [] True.intro (Nat.zero_le K)) hLL, vc0⟩
  have vR : VB W (G := G) (.listrec V (.pair (Tm.nil (t := .list .nat)) c) (.pair (.cons (.cons (.snd (.var .z)) (.var (.s .z))) (.fst (.var .z))) (.snd (.var .z)))) r := by
    refine ⟨?_, vV, vZ, ?_⟩
    · refine Eq.mpr (congrArg (fun s : Ty.D (.prod (.list (.list .nat)) .nat) =>
        (cV (vc (.prod (.list (.list .nat)) .nat) s)).length <= W) hfin) ?_
      exact Nat.le_trans (codePN M B K _ _ hPB hPK hc) hPN
    · exact rec_inv _ (fun l : List (List Nat) => allBB M B0 l /\ l.length <= K)
        (fun v tl h => Eq.mpr (congrArg (fun s : Ty.D (.prod (.list (.list .nat)) .nat) =>
            VB W (G := .prod (.list (.list .nat)) .nat :: .list .nat :: .list (.list .nat) :: G) (.pair (.cons (.cons (.snd (.var .z)) (.var (.s .z))) (.fst (.var .z))) (.snd (.var .z)))
              (Env.cons (t := .prod (.list (.list .nat)) .nat) s (Env.cons (t := .list .nat) v (Env.cons (t := .list (.list .nat)) tl r))))
            (pre_run r (den c r) tl))
          (vb_preB M B0 B K W hM hL hLL hPN hB r (den c r) v tl hc h.1 h.2))
        (fun _ _ h => ⟨h.1.2, Nat.le_trans (Nat.le_succ _) h.2⟩) (den V r) ⟨hVB, hVK⟩
  refine ⟨?_, vR⟩
  refine Eq.mpr (congrArg (fun s : Ty.D (.prod (.list (.list .nat)) .nat) =>
    (cV (vc (.list (.list .nat)) s.1)).length <= W) hfin) ?_
  exact Nat.le_trans (codeLL M B K _ hPB hPK) hLL

end

end Found.Pnp3200

#print axioms Found.Pnp3200.vb_qvT
#print axioms Found.Pnp3200.allBB_mono
#print axioms Found.Pnp3200.allBB_pre
#print axioms Found.Pnp3200.len_preL
#print axioms Found.Pnp3200.codePN
#print axioms Found.Pnp3200.vb_preB
#print axioms Found.Pnp3200.vb_preT
