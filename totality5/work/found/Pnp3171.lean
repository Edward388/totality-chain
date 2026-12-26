/-
  T330 piece 3171. found/Pnp3171 -- chain 3, step C3-7 s4 (TLA9f-16w, route R2): the value bound of one remainder step.
  The state (acc, (ng, p)) codes in at most cS M N = 2 cL M N + 2 + (2 cL M N + 2 + (6M+2)) bits when the lists have
  at most N entries at most M and p <= M (codeSR). One step stepR multiplies acc by x mod (p, g) (vb_xmulPT) and adds the
  coefficient c in place 0 mod p (a listcase with modT (addT c x)). With p = A + 1, acc of length at most d with entries
  at most A, ng of length at most N with entries at most A, c <= A, 1 <= d, d + 1 <= N, A + A A <= M, A + A <= M,
  A + 1 < M and W covering the code bounds, every value met by the step codes in at most W bits (vb_stepRem).
    * codeSR, vb_stepRem.
  CIC dependence: none.
-/
import found.Pnp3169
namespace Found.Pnp3171
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (addT)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb vb_add)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3053 (modT)
open Found.Pnp3059 (xmulS xmulPT den_xmulPT)
open Found.Pnp3120 (addC0)
open Found.Pnp3124 (SR GR addC0B den_addC0B stepR)
open Found.Pnp3154 (code_tail)
open Found.Pnp3159 (le3 vb_modT)
open Found.Pnp3161 (prodLN)
open Found.Pnp3167 (vb_xmulPT)
open Found.Pnp3169 (allB_addC0 allB_xmulS len_addC0 len_xmulS)

/-- the code bound of a remainder state. -/
def cS (M N : Nat) : Nat := cL M N + cL M N + 2 + (cL M N + cL M N + 2 + (6 * M + 2))

theorem codeSR (M N : Nat) (acc ng : List Nat) (P : Nat) (ha : allB M acc) (han : acc.length <= N)
    (hg : allB M ng) (hgn : ng.length <= N) (hP : P <= M) :
    (cV (vc SR ((acc, (ng, P)) : Ty.D SR))).length <= cS M N := by
  show (enc (cV (vcL (vc .nat) acc)) (cV (vc (.prod (.list .nat) .nat) ((ng, P) : Ty.D (.prod (.list .nat) .nat))))).length <= _
  rw [enc_len]
  have h1 := codeL M N acc ha han
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1) (Nat.le_refl 2)) (prodLN M N ng P hg hgn hP)

section
variable {G : List Ty}

/-- **the value bound of one remainder step.** -/
theorem vb_stepRem (A M N W d : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hS : cS M N <= W)
    (hAA : A + A * A <= M) (hA2 : A + A <= M) (hA1 : Nat.lt (A + 1) M) (h1 : 1 <= d) (hdN : d + 1 <= N)
    (acc ng : List Nat) (c : Nat) (tl : List Nat) (r : Env G)
    (haB : allB A acc) (had : acc.length <= d) (hgB : allB A ng) (hgN : ng.length <= N) (hc : c <= A) :
    VB W (G := GR G) stepR
      (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hAM : A <= M := Nat.le_trans (Nat.le_add_right A (A * A)) hAA
  have hP1M : A + 1 <= M := Nat.le_of_lt hA1
  have hp0 : Nat.lt 0 (A + 1) := Nat.zero_lt_succ A
  have hdN' : d <= N := Nat.le_trans (Nat.le_succ d) hdN
  have hcl : forall l : List Nat, allB A l -> l.length <= N -> (cV (vc (.list .nat) l)).length <= W := fun l hl hn =>
    Nat.le_trans (codeL M N l (allB_mono A M hAM l hl) hn) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) hW)))
  have hpr : (cV (vc (.prod (.list .nat) .nat) ((ng, A + 1) : Ty.D (.prod (.list .nat) .nat)))).length <= W :=
    Nat.le_trans (prodLN M N ng (A + 1) (allB_mono A M hAM ng hgB) hgN hP1M) hW
  have hst : (cV (vc SR ((acc, (ng, A + 1)) : Ty.D SR))).length <= W :=
    Nat.le_trans (codeSR M N acc ng (A + 1) (allB_mono A M hAM acc haB) (Nat.le_trans had hdN') (allB_mono A M hAM ng hgB) hgN hP1M) hS
  have v0 : VB W (G := GR G) (.var .z)
      (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) := hst
  have vsnd : VB W (G := GR G) (.snd (.var .z))
      (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) := ⟨hpr, v0⟩
  have vfst : VB W (G := GR G) (.fst (.var .z))
      (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) :=
    ⟨hcl acc haB (Nat.le_trans had hdN'), v0⟩
  have vng : VB W (G := GR G) (.fst (.snd (.var .z)))
      (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) :=
    ⟨hcl ng hgB hgN, vsnd⟩
  have vp : VB W (G := GR G) (.snd (.snd (.var .z)))
      (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) :=
    ⟨nb M W hM (A + 1) hP1M, vsnd⟩
  have hX := vb_xmulPT A M N W h8 h3 hW hP hAA (.fst (.var .z)) (.fst (.snd (.var .z))) (.snd (.snd (.var .z)))
    (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r)))
    vfst vng vp hp0 hA1 haB hgB (Nat.le_trans (Nat.succ_le_succ had) hdN) hgN
  have eX := den_xmulPT (G := GR G) (.fst (.var .z)) (.fst (.snd (.var .z))) (.snd (.snd (.var .z)))
    (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) (by exact hp0)
  have hXB : allB A (xmulS (A + 1) ng acc) := allB_xmulS A ng acc
  have hXB2 : allB A (den (xmulPT (G := GR G) (.fst (.var .z)) (.fst (.snd (.var .z))) (.snd (.snd (.var .z))))
      (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r)))) :=
    Eq.mpr (congrArg (fun L : List Nat => allB A L) eX) hXB
  have hXN : (xmulS (A + 1) ng acc).length <= d := len_xmulS (A + 1) ng acc d h1 had
  have eA := den_addC0B (G := G) (xmulPT (.fst (.var .z)) (.fst (.snd (.var .z))) (.snd (.snd (.var .z)))) acc ng (A + 1) c tl r hp0
  have hRB : allB A (addC0 (A + 1) c (xmulS (A + 1) ng acc)) := allB_addC0 A c _ hXB
  have hRN : (addC0 (A + 1) c (xmulS (A + 1) ng acc)).length <= d :=
    Nat.le_trans (Nat.le_of_eq (len_addC0 (A + 1) c _)) hXN
  have hRes : (cV (vc (.list .nat) (den (addC0B (G := G) (xmulPT (.fst (.var .z)) (.fst (.snd (.var .z))) (.snd (.snd (.var .z)))))
      (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r)))))).length <= W := by
    exact Eq.mpr (congrArg (fun L : List Nat => (cV (vc (.list .nat) L)).length <= W) (eA.trans (congrArg (addC0 (A + 1) c) eX)))
      (hcl _ hRB (Nat.le_trans hRN hdN'))
  have hXW : (cV (vc (.list .nat) (den (xmulPT (G := GR G) (.fst (.var .z)) (.fst (.snd (.var .z))) (.snd (.snd (.var .z))))
      (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r)))))).length <= W := by
    exact Eq.mpr (congrArg (fun L : List Nat => (cV (vc (.list .nat) L)).length <= W) eX) (hcl _ hXB (Nat.le_trans hXN hdN'))
  refine ⟨?_, ⟨hRes, hX, Nat.le_trans (Found.Pnp3155.code_nil_le .nat acc) (hcl acc haB (Nat.le_trans had hdN')), fun x l' e => ?_⟩, vsnd⟩
  · show (cV (vc SR ((den (addC0B (G := G) (xmulPT (.fst (.var .z)) (.fst (.snd (.var .z))) (.snd (.snd (.var .z)))))
      (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))), (ng, A + 1)) : Ty.D SR))).length <= W
    refine Eq.mpr (congrArg (fun L : List Nat => (cV (vc SR ((L, (ng, A + 1)) : Ty.D SR))).length <= W)
      (eA.trans (congrArg (addC0 (A + 1) c) eX))) ?_
    exact Nat.le_trans (codeSR M N _ ng (A + 1) (allB_mono A M hAM _ hRB) (Nat.le_trans hRN hdN') (allB_mono A M hAM ng hgB) hgN hP1M) hS
  · have hXB' := hXB2
    rw [← e] at hXB'
    have hXW' := hXW
    rw [← e] at hXW'
    have q : den (addC0B (G := G) (xmulPT (.fst (.var .z)) (.fst (.snd (.var .z))) (.snd (.snd (.var .z)))))
        (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))) =
        lcase [] (fun x l' => den (G := .nat :: .list .nat :: GR G)
          (.cons (modT (addT (.var (.s (.s (.s .z)))) (.var .z)) (.snd (.snd (.var (.s (.s .z)))))) (.var (.s .z)))
          (Env.cons (t := .nat) x (Env.cons (t := .list .nat) l'
            (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r))))))
          (den (xmulPT (G := GR G) (.fst (.var .z)) (.fst (.snd (.var .z))) (.snd (.snd (.var .z))))
            (Env.cons (t := SR) ((acc, (ng, A + 1)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) tl r)))) := rfl
    rw [← e] at q
    have hRes' := hRes
    rw [q] at hRes'
    have hxA : Nat.le x A := hXB'.1
    refine ⟨hRes', vb_modT M W h8 h3 _ _ _ (vb_add M W hM _ _ _ (nb M W hM c (Nat.le_trans hc hAM)) (nb M W hM x (Nat.le_trans hxA hAM))
      (Nat.le_trans (Nat.add_le_add hc hxA) hA2)) ⟨nb M W hM (A + 1) hP1M, hpr, hst⟩ hp0 hA1,
      Nat.le_trans (code_tail .nat x l') hXW'⟩

end

end Found.Pnp3171

#print axioms Found.Pnp3171.codeSR
#print axioms Found.Pnp3171.vb_stepRem
