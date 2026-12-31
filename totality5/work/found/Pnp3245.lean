/-
  T330 piece 3245. found/Pnp3245 -- chain 3, step C3-7 s4 (TLA9f-18s-4): value bounds for one step stepU of the
  degree scan and for upToT (Pnp3128). The state (ok, (E, (g, p))) codes in at most cSU M N bits (codeSU). The
  candidates vecs E (i + 1) of step i satisfy CandOK (cand_of, from len_vecs and allBB_vecs), so stepU is bounded by
  vb_vecsT (Pnp3202) and vb_noDivT (Pnp3244) (vb_stepU), and upToT E g p n is bounded when n + 1 <= N, n <= N and
  |E|^n <= K (vb_upToT).
    * cU3, codeU3, cSU, codeSU, cand_of, vb_stepU, st_up, vb_upToT.
  CIC dependence: none.
-/
import found.Pnp3244
import found.Pnp3202
namespace Found.Pnp3245
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2999 (cvN_le cvB_le)
open Found.Pnp3001 (VB)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3007 (allBB cLL)
open Found.Pnp3118 (upToN)
open Found.Pnp3128 (AllL len_vecs vecsT den_vecsT SU stepU upToT up_run)
open Found.Pnp3159 (le3)
open Found.Pnp3161 (prodLN)
open Found.Pnp3171 (cS)
open Found.Pnp3200 (cPN)
open Found.Pnp3201 (cQQ)
open Found.Pnp3202 (cQL allBB_vecs pow_mono vb_vecsT)
open Found.Pnp3243 (bB)
open Found.Pnp3244 (cSN CandOK vb_noDivT)
open LibAccQElems (vecs)

variable {G : List Ty}

def cU3 (M N : Nat) : Nat := cL M N + cL M N + 2 + (cL M N + cL M N + 2 + (6 * M + 2))

theorem codeU3 (M N : Nat) (E g : List Nat) (P : Nat) (hE : allB M E) (hEn : E.length <= N) (hg : allB M g)
    (hgn : g.length <= N) (hP : P <= M) :
    (cV (vc (.prod (.list .nat) (.prod (.list .nat) .nat)) ((E, (g, P)) : Ty.D (.prod (.list .nat) (.prod (.list .nat) .nat))))).length <= cU3 M N := by
  show (enc (cV (vcL (vc .nat) E)) (cV (vc (.prod (.list .nat) .nat) ((g, P) : Ty.D (.prod (.list .nat) .nat))))).length <= _
  rw [enc_len]
  have h1 := codeL M N E hE hEn
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1) (Nat.le_refl 2)) (prodLN M N g P hg hgn hP)

def cSU (M N : Nat) : Nat := 8 + 8 + 2 + cU3 M N

theorem codeSU (M N : Nat) (b : Bool) (E g : List Nat) (P : Nat) (hE : allB M E) (hEn : E.length <= N) (hg : allB M g)
    (hgn : g.length <= N) (hP : P <= M) :
    (cV (vc SU ((b, (E, (g, P))) : Ty.D SU))).length <= cSU M N := by
  show (enc (cV (vcB b)) (cV (vc (.prod (.list .nat) (.prod (.list .nat) .nat)) ((E, (g, P)) : Ty.D (.prod (.list .nat) (.prod (.list .nat) .nat)))))).length <= _
  rw [enc_len]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cvB_le b) (cvB_le b)) (Nat.le_refl 2)) (codeU3 M N E g P hE hEn hg hgn hP)

theorem cand_of (q N n : Nat) (h1 : 1 <= n) (hn : n + 1 <= N) : forall V : List (List Nat), AllL n V -> allBB q n V ->
    CandOK q N V
  | [], _, _ => True.intro
  | _ :: V, hl, hb => ⟨⟨hb.1.1, hl.1 ▸ h1, hl.1 ▸ hn⟩, cand_of q N n h1 hn V hl.2 hb.2⟩

section
variable (q M N K V : Nat) (h8 : 8 <= V) (h3 : 3 * (6 * M + 2) + 2 <= V)
  (hW : cL M N + cL M N + 2 + (6 * M + 2) <= V) (hP : cP M N <= V) (hS : cS M N <= V) (hSN : cSN M N <= V)
  (hSU : cSU M N <= V) (hAA : q + q * q <= M) (hA2 : q + q <= M) (hA1 : Nat.lt (q + 1) M) (hNV : 6 * N + 2 <= V)
  (hLL : cLL M N K <= V) (hPN : cPN M N K <= V) (hQQ : cQQ M N K <= V) (hQL : cQL M N K <= V)

include h8 h3 hW hP hS hSN hSU hAA hA2 hA1 hNV hLL hPN hQQ hQL in
/-- **one step of the degree scan has bounded values.** -/
theorem vb_stepU (r : Env G) (b : Bool) (E g : List Nat) (i : Nat)
    (hE : allB q E) (hE1 : 1 <= E.length) (hEn : E.length <= N) (hg : allB q g) (hgn : g.length <= N)
    (hi : i + 1 + 1 <= N) (hK : Nat.le (Nat.pow E.length (i + 1)) K) :
    VB V (G := SU :: .nat :: G) stepU (.cons (t := SU) ((b, (E, (g, q + 1))) : Ty.D SU) (.cons (t := .nat) i r)) := by
  have hM : 6 * M + 2 <= V := le3 (6 * M + 2) V h3
  have hqM : q <= M := Nat.le_trans (Nat.le_succ q) (Nat.le_of_lt hA1)
  have hq1M : q + 1 <= M := Nat.le_of_lt hA1
  have hcL : cL M N <= V := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hW))
  have hEM : allB M E := allB_mono q M hqM E hE
  have hgM : allB M g := allB_mono q M hqM g hg
  have hU3 : cU3 M N <= V := Nat.le_trans (Nat.le_add_left _ _) hSU
  have hvz : VB V (G := SU :: .nat :: G) (.var .z) (.cons (t := SU) ((b, (E, (g, q + 1))) : Ty.D SU) (.cons (t := .nat) i r)) :=
    Nat.le_trans (codeSU M N b E g (q + 1) hEM hEn hgM hgn hq1M) hSU
  have hs1 : VB V (G := SU :: .nat :: G) (.snd (.var .z)) (.cons (t := SU) ((b, (E, (g, q + 1))) : Ty.D SU) (.cons (t := .nat) i r)) :=
    ⟨Nat.le_trans (codeU3 M N E g (q + 1) hEM hEn hgM hgn hq1M) hU3, hvz⟩
  have hs2 : VB V (G := SU :: .nat :: G) (.snd (.snd (.var .z))) (.cons (t := SU) ((b, (E, (g, q + 1))) : Ty.D SU) (.cons (t := .nat) i r)) :=
    ⟨Nat.le_trans (prodLN M N g (q + 1) hgM hgn hq1M) hW, hs1⟩
  have hEv : VB V (G := SU :: .nat :: G) (.fst (.snd (.var .z))) (.cons (t := SU) ((b, (E, (g, q + 1))) : Ty.D SU) (.cons (t := .nat) i r)) :=
    ⟨Nat.le_trans (codeL M N E hEM hEn) hcL, hs1⟩
  have hgv : VB V (G := SU :: .nat :: G) (.fst (.snd (.snd (.var .z)))) (.cons (t := SU) ((b, (E, (g, q + 1))) : Ty.D SU) (.cons (t := .nat) i r)) :=
    ⟨Nat.le_trans (codeL M N g hgM hgn) hcL, hs2⟩
  have hpv : VB V (G := SU :: .nat :: G) (.snd (.snd (.snd (.var .z)))) (.cons (t := SU) ((b, (E, (g, q + 1))) : Ty.D SU) (.cons (t := .nat) i r)) :=
    ⟨Nat.le_trans (cvN_le (q + 1) M hq1M) hM, hs2⟩
  have hiN : i + 1 <= N := Nat.le_trans (Nat.le_succ _) hi
  have hnv : VB V (G := SU :: .nat :: G) (.succ (.var (.s .z))) (.cons (t := SU) ((b, (E, (g, q + 1))) : Ty.D SU) (.cons (t := .nat) i r)) :=
    ⟨Nat.le_trans (cvN_le (i + 1) N hiN) hNV, Nat.le_trans (cvN_le i N (Nat.le_trans (Nat.le_succ i) hiN)) hNV⟩
  have hvec := vb_vecsT M N K V hM hcL hLL hPN hQQ hQL (G := SU :: .nat :: G) (.fst (.snd (.var .z))) (.succ (.var (.s .z)))
    (.cons (t := SU) ((b, (E, (g, q + 1))) : Ty.D SU) (.cons (t := .nat) i r)) hEv hnv hEM hE1 hEn hiN hK
  have hC : CandOK q N (den (G := SU :: .nat :: G) (vecsT (.fst (.snd (.var .z))) (.succ (.var (.s .z))))
      (.cons (t := SU) ((b, (E, (g, q + 1))) : Ty.D SU) (.cons (t := .nat) i r))) := by
    rw [den_vecsT]
    exact cand_of q N (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) hi _ (len_vecs E (i + 1)) (allBB_vecs q E hE (i + 1))
  have hnd := vb_noDivT q M N V h8 h3 hW hP hS hSN hAA hA2 hA1 hNV (G := SU :: .nat :: G) (.fst (.snd (.snd (.var .z))))
    (vecsT (.fst (.snd (.var .z))) (.succ (.var (.s .z)))) (.snd (.snd (.snd (.var .z))))
    (.cons (t := SU) ((b, (E, (g, q + 1))) : Ty.D SU) (.cons (t := .nat) i r)) hgv hvec hpv rfl hg hgn hC
  exact ⟨Nat.le_trans (codeSU M N _ E g (q + 1) hEM hEn hgM hgn hq1M) hSU,
    ⟨bB V h8 _, hnd, ⟨bB V h8 _, hvz⟩, bB V h8 _⟩, hs1⟩

/-- the state of the degree scan after j steps. -/
theorem st_up (E g : Tm G (.list .nat)) (p : Tm G .nat) (r : Env G) (hp : den p r = q + 1) (j : Nat) :
    nrec (den (G := G) (.pair .tt (.pair E (.pair g p))) r) (fun i acc => den (G := SU :: .nat :: G) stepU
      (.cons (t := SU) acc (.cons (t := .nat) i r))) j = ((upToN q (den E r) (den g r) j, (den E r, (den g r, q + 1))) : Ty.D SU) := by
  show nrec ((true, (den E r, (den g r, den p r))) : Ty.D SU) _ j = _
  rw [hp]
  exact up_run r q (den E r) (den g r) j

include h8 h3 hW hP hS hSN hSU hAA hA2 hA1 hNV hLL hPN hQQ hQL in
/-- **the degree scan has bounded values.** -/
theorem vb_upToT (E g : Tm G (.list .nat)) (p n : Tm G .nat) (r : Env G)
    (vE : VB V E r) (vg : VB V g r) (vp : VB V p r) (vn : VB V n r) (hp : den p r = q + 1)
    (hE : allB q (den E r)) (hE1 : 1 <= (den E r).length) (hEn : (den E r).length <= N)
    (hg : allB q (den g r)) (hgn : (den g r).length <= N)
    (hn : Nat.succ (den n r) <= N) (hK : Nat.le (Nat.pow (den E r).length (den n r)) K) :
    VB V (upToT E g p n) r := by
  have hqM : q <= M := Nat.le_trans (Nat.le_succ q) (Nat.le_of_lt hA1)
  have hq1M : q + 1 <= M := Nat.le_of_lt hA1
  have hEM : allB M (den E r) := allB_mono q M hqM _ hE
  have hgM : allB M (den g r) := allB_mono q M hqM _ hg
  have hU3 : cU3 M N <= V := Nat.le_trans (Nat.le_add_left _ _) hSU
  refine ⟨bB V h8 _, ⟨?_, vn, ⟨?_, bB V h8 _, ⟨?_, vE, ⟨?_, vg, vp⟩⟩⟩, fun j hj => ?_⟩⟩
  · exact Eq.mpr (congrArg (fun s : Ty.D SU => (cV (vc SU s)).length <= V) (st_up q E g p r hp (den n r)))
      (Nat.le_trans (codeSU M N _ _ _ _ hEM hEn hgM hgn hq1M) hSU)
  · show (cV (vc SU ((true, (den E r, (den g r, den p r))) : Ty.D SU))).length <= V
    rw [hp]
    exact Nat.le_trans (codeSU M N _ _ _ _ hEM hEn hgM hgn hq1M) hSU
  · show (cV (vc (.prod (.list .nat) (.prod (.list .nat) .nat)) ((den E r, (den g r, den p r)) : Ty.D (.prod (.list .nat) (.prod (.list .nat) .nat))))).length <= V
    rw [hp]
    exact Nat.le_trans (codeU3 M N _ _ _ hEM hEn hgM hgn hq1M) hU3
  · show (cV (vc (.prod (.list .nat) .nat) ((den g r, den p r) : Ty.D (.prod (.list .nat) .nat)))).length <= V
    rw [hp]
    exact Nat.le_trans (prodLN M N _ _ hgM hgn hq1M) hW
  · rw [st_up q E g p r hp j]
    exact vb_stepU q M N K V h8 h3 hW hP hS hSN hSU hAA hA2 hA1 hNV hLL hPN hQQ hQL r _ (den E r) (den g r) j hE hE1 hEn hg hgn
      (Nat.le_trans (Nat.succ_le_succ hj) hn)
      (Nat.le_trans (pow_mono (den E r).length (j + 1) hE1 (den n r) hj) hK)
end

end Found.Pnp3245

#print axioms Found.Pnp3245.codeU3
#print axioms Found.Pnp3245.codeSU
#print axioms Found.Pnp3245.cand_of
#print axioms Found.Pnp3245.vb_stepU
#print axioms Found.Pnp3245.st_up
#print axioms Found.Pnp3245.vb_upToT
