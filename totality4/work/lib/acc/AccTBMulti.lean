/-
  lib/acc/AccTBMulti.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 205 (wall W34b at the
  Tardos–Barrington strength): an AND of k MOD_6 gates of degree d that rejects every nonempty input of the ground
  list G (and accepts the empty one) has |G| < need (k·d) (2dk + 1) 0 — the tower bound of lib/acc/AccDegDFail
  becomes 2^{O(dk)}. Blocks are stacked so that all k gates are even on every union (2^i·k shifted functions per
  step, lib/acc/AccCWSys.cz), and the MOD_3 bound is taken for the product Π (1 + 2 P_j^2) of cube degree 2dk
  (nor3_multi).
    allF, len_allF, mem_allF, allF_mem, mem_mapG, mem_mapG', len_mapG, InvK, stepK, stackK, inv0K, prodF, CD_prodF, fac3, prodF_one, prodF_zero, nor3_multi, tb_and
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTBMod6

namespace LibAccTBMulti
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeAlt LibAccCubeDeg LibAccCubeProj LibAccCWSys
open LibAccTBStack LibAccRamseyEH LibAccRamseyD LibAccDeg2Ramsey LibAccDegDFail LibAccNor3

/-- the shifted functions Y ↦ P (un Bf T ++ Y), P in Ps, T in L. -/
def allF (Bf : Nat → List Nat) (L : List (List Nat)) : List (List Nat → Nat) → List (List Nat → Nat)
  | [] => []
  | P :: Ps => L.map (fun T => fun Y => P (un Bf T ++ Y)) ++ allF Bf L Ps

theorem len_allF (Bf : Nat → List Nat) (L : List (List Nat)) : ∀ Ps : List (List Nat → Nat),
    (allF Bf L Ps).length = Ps.length * L.length
  | [] => (Nat.zero_mul _).symm
  | _ :: Ps => by
    show (L.map _ ++ allF Bf L Ps).length = (Ps.length + 1) * L.length
    rw [len_app, len_mapF, len_allF Bf L Ps, Nat.succ_mul]; exact Nat.add_comm _ _

theorem mem_allF (Bf : Nat → List Nat) (L : List (List Nat)) : ∀ (Ps : List (List Nat → Nat)) (h : List Nat → Nat),
    h ∈ allF Bf L Ps → ∃ P T, P ∈ Ps ∧ T ∈ L ∧ h = fun Y => P (un Bf T ++ Y)
  | [], _, hm => nomatch hm
  | P :: Ps, h, hm =>
    match mem_app_or h _ _ hm with
    | Or.inl h1 => match mem_mapF_inv _ L h h1 with
      | ⟨T, hT, e⟩ => ⟨P, T, List.Mem.head _, hT, e⟩
    | Or.inr h2 => match mem_allF Bf L Ps h h2 with
      | ⟨P', T, hP, hT, e⟩ => ⟨P', T, List.Mem.tail _ hP, hT, e⟩

theorem allF_mem (Bf : Nat → List Nat) (L : List (List Nat)) (T : List Nat) (hT : T ∈ L) :
    ∀ (Ps : List (List Nat → Nat)) (P : List Nat → Nat), P ∈ Ps → (fun Y => P (un Bf T ++ Y)) ∈ allF Bf L Ps
  | [], _, hP => nomatch hP
  | _ :: _, P, List.Mem.head _ => mem_app_l _ _ _ (mem_mapF (fun T => fun Y => P (un Bf T ++ Y)) T L hT)
  | _ :: Ps, P, List.Mem.tail _ hP => mem_app_r _ _ _ (allF_mem Bf L T hT Ps P hP)

theorem mem_mapG {β γ : Type} (f : β → γ) : ∀ (L : List β) (q : γ), q ∈ L.map f → ∃ P, P ∈ L ∧ q = f P
  | [], _, hm => nomatch hm
  | P :: _, _, List.Mem.head _ => ⟨P, List.Mem.head _, rfl⟩
  | _ :: L, q, List.Mem.tail _ hm =>
    match mem_mapG f L q hm with
    | ⟨P', h1, h2⟩ => ⟨P', List.Mem.tail _ h1, h2⟩

theorem mem_mapG' {β γ : Type} (f : β → γ) : ∀ (L : List β) (P : β), P ∈ L → f P ∈ L.map f
  | [], _, h => nomatch h
  | _ :: _, _, List.Mem.head _ => List.Mem.head _
  | _ :: L, P, List.Mem.tail _ h => List.Mem.tail _ (mem_mapG' f L P h)

theorem len_mapG {β γ : Type} (f : β → γ) : ∀ L : List β, (L.map f).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_mapG f L)

/-- the stacking invariant for several functions. -/
def InvK (Ps : List (List Nat → Nat)) (G : List Nat) (Bf : Nat → List Nat) (i : Nat) (Pre V : List Nat) : Prop :=
  G = Pre ++ V ∧ (∀ T, T ∈ pw (up 0 i) → SubL (un Bf T) Pre ∧ ∀ P, P ∈ Ps → md 2 (P (un Bf T)) = 0) ∧
    (∀ j, j < i → Bf j ≠ [])

theorem stepK (Ps : List (List Nat → Nat)) (G : List Nat) (d : Nat) (hG : ∀ P, P ∈ Ps → CD 2 G d P)
    (Bf : Nat → List Nat) (i : Nat) (Pre V : List Nat) (hI : InvK Ps G Bf i Pre V)
    (hV : 2 ^ i * (Ps.length * d) + 1 ≤ V.length) :
    ∃ Bf' Pre' V', InvK Ps G Bf' (i + 1) Pre' V' ∧ V'.length + (2 ^ i * (Ps.length * d) + 1) = V.length := by
  obtain ⟨eG, hT, hne⟩ := hI
  have eV : tk (2 ^ i * (Ps.length * d) + 1) V ++ dp (2 ^ i * (Ps.length * d) + 1) V = V := tk_dp _ V
  have hR : (tk (2 ^ i * (Ps.length * d) + 1) V).length = 2 ^ i * (Ps.length * d) + 1 := len_tk _ V hV
  generalize tk (2 ^ i * (Ps.length * d) + 1) V = R at eV hR
  generalize dp (2 ^ i * (Ps.length * d) + 1) V = V' at eV
  have hRV : SubL R V := by rw [← eV]; exact subl_app V' R R (subl_nil R)
  have hsl : (allF Bf (pw (up 0 i)) Ps).length * d < R.length := by
    rw [hR, len_allF, lenpw, len_up]
    have e : Ps.length * 2 ^ i * d = 2 ^ i * (Ps.length * d) := by
      generalize 2 ^ i = q; generalize Ps.length = p; lib_nat
    rw [e]; exact Nat.lt_succ_self _
  have hcd : ∀ h, h ∈ allF Bf (pw (up 0 i)) Ps → CD 2 R d h := by
    intro h hh
    obtain ⟨P, T, hP, hTm, e⟩ := mem_allF Bf _ Ps h hh
    rw [e]
    have sub : SubL (un Bf T ++ R) G := by rw [eG]; exact subl_app2 Pre (un Bf T) V R (hT T hTm).1 hRV
    exact CD_shift (by decide) (un Bf T) R d P (CD_sub G _ d P sub (hG P hP))
  have h0 : ∀ h, h ∈ allF Bf (pw (up 0 i)) Ps → md 2 (h []) = 0 := by
    intro h hh
    obtain ⟨P, T, hP, hTm, e⟩ := mem_allF Bf _ Ps h hh
    rw [e]
    show md 2 (P (un Bf T ++ [])) = 0
    rw [app_nil]; exact (hT T hTm).2 P hP
  obtain ⟨C, hC, hCne, hCz⟩ := cz R d _ hcd h0 hsl
  refine ⟨upd Bf i C, Pre ++ R, V', ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [eG, ← eV, app_assoc]
  · intro T' hT'
    rw [up_snoc, Nat.zero_add] at hT'
    have lt_of : ∀ T, SubL T (up 0 i) → ∀ j, j ∈ T → j < i := fun T hs j hj =>
      Nat.lt_of_lt_of_le (mem_up j i 0 (mem_of_subl j T _ hs hj)).2 (Nat.le_of_eq (Nat.zero_add i))
    match subl_snoc i T' (up 0 i) (pw_subl _ T' hT') with
    | Or.inl hs1 =>
      rw [un_upd Bf i C T' (lt_of T' hs1)]
      have t := hT T' (subl_pw _ T' hs1)
      exact ⟨subl_app R _ Pre t.1, t.2⟩
    | Or.inr ⟨T'', e, hs2⟩ =>
      rw [e, un_snoc, un_upd Bf i C T'' (lt_of T'' hs2), upd_self]
      have t := hT T'' (subl_pw _ T'' hs2)
      exact ⟨subl_app2 Pre (un Bf T'') R C t.1 (pw_subl R C hC),
        fun P hP => hCz _ (allF_mem Bf _ T'' (subl_pw _ T'' hs2) Ps P hP)⟩
  · intro j hj
    match Nat.lt_or_ge j i with
    | Or.inl hl => rw [upd_lt Bf i C j hl]; exact hne j hl
    | Or.inr hg =>
      have e : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      rw [e, upd_self]; exact hCne
  · rw [← eV, len_app, hR]; exact Nat.add_comm _ _

theorem stackK (Ps : List (List Nat → Nat)) (G : List Nat) (d : Nat) (hG : ∀ P, P ∈ Ps → CD 2 G d P) :
    ∀ (k i : Nat) (Bf : Nat → List Nat) (Pre V : List Nat), InvK Ps G Bf i Pre V → need (Ps.length * d) k i ≤ V.length →
    ∃ Bf' Pre' V', InvK Ps G Bf' (i + k) Pre' V'
  | 0, _, Bf, Pre, V, hI, _ => ⟨Bf, Pre, V, hI⟩
  | k + 1, i, Bf, Pre, V, hI, hn => by
    obtain ⟨Bf1, Pre1, V1, hI1, hl⟩ := stepK Ps G d hG Bf i Pre V hI (Nat.le_trans (Nat.le_add_right _ _) hn)
    have h' : need (Ps.length * d) k (i + 1) ≤ V1.length :=
      cancel (2 ^ i * (Ps.length * d) + 1) _ _ (by rw [hl]; exact hn)
    obtain ⟨Bf2, Pre2, V2, hI2⟩ := stackK Ps G d hG k (i + 1) Bf1 Pre1 V1 hI1 h'
    have e : i + 1 + k = i + (k + 1) := Nat.succ_add i k
    exact ⟨Bf2, Pre2, V2, e ▸ hI2⟩

theorem inv0K (Ps : List (List Nat → Nat)) (G : List Nat) (h0 : ∀ P, P ∈ Ps → md 2 (P []) = 0) :
    InvK Ps G (fun _ => []) 0 [] G := by
  refine ⟨rfl, ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  intro T hT
  match T, hT with
  | [], _ => exact ⟨trivial, h0⟩
  | _ :: _, h => exact nomatch h

/-- Π_{P} (1 + 2 P Y ^ 2). -/
def prodF : List (List Nat → Nat) → List Nat → Nat
  | [], _ => 1
  | P :: Ps, Y => (1 + 2 * (P Y * P Y)) * prodF Ps Y

theorem CD_prodF (U : List Nat) (d : Nat) : ∀ Ps : List (List Nat → Nat), (∀ P, P ∈ Ps → CD 3 U d P) →
    CD 3 U (Ps.length * (d + d)) (prodF Ps)
  | [], _ => CD_const 3 1 U _
  | P :: Ps, H => by
    have hP := H P (List.Mem.head _)
    have t := CD_mul (by decide : 0 < 3) U (d + d) (Ps.length * (d + d)) (fun Y => 1 + 2 * (P Y * P Y)) (prodF Ps)
      (CD_add (by decide) U (d + d) _ _ (CD_const 3 1 U _) (CD_smul (by decide) 2 U (d + d) _ (CD_mul (by decide) U d d P P hP hP)))
      (CD_prodF U d Ps (fun P' hP' => H P' (List.Mem.tail _ hP')))
    have e : d + d + Ps.length * (d + d) = (Ps.length + 1) * (d + d) := by
      rw [Nat.succ_mul]; exact Nat.add_comm _ _
    exact e ▸ t

theorem fac3 (x : Nat) : md 3 (1 + 2 * (x * x)) = (match md 3 x with | 0 => 1 | _ + 1 => 0) := by
  rw [LibAccBBR.sq3]
  have hl := md_lt (by decide : 0 < 3) x
  generalize md 3 x = r at hl ⊢
  match r, hl with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | r + 3, hl => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hl))) (Nat.not_succ_le_zero r)

theorem prodF_one (Y : List Nat) : ∀ Ps : List (List Nat → Nat), (∀ P, P ∈ Ps → md 3 (P Y) = 0) → md 3 (prodF Ps Y) = 1
  | [], _ => rfl
  | P :: Ps, H => by
    show md 3 ((1 + 2 * (P Y * P Y)) * prodF Ps Y) = 1
    rw [md_mul (by decide), fac3, H P (List.Mem.head _), prodF_one Y Ps (fun P' hP' => H P' (List.Mem.tail _ hP'))]; rfl

theorem prodF_zero (Y : List Nat) : ∀ (Ps : List (List Nat → Nat)) (P : List Nat → Nat), P ∈ Ps → md 3 (P Y) ≠ 0 →
    md 3 (prodF Ps Y) = 0
  | [], _, hP, _ => nomatch hP
  | Q :: Ps, P, hP, hne => by
    show md 3 ((1 + 2 * (Q Y * Q Y)) * prodF Ps Y) = 0
    rw [md_mul (by decide), fac3]
    match hP with
    | List.Mem.head _ =>
      match e : md 3 (P Y) with
      | 0 => exact absurd e hne
      | _ + 1 => show md 3 (0 * _) = 0; rw [Nat.zero_mul]; rfl
    | List.Mem.tail _ hP' =>
      rw [prodF_zero Y Ps P hP' hne, Nat.mul_zero]; rfl

/-- **MOD_3 bound for k functions of cube degree d.** -/
theorem nor3_multi (Ps : List (List Nat → Nat)) (d : Nat) (U : List Nat) (hP : ∀ P, P ∈ Ps → CD 3 U d P)
    (H0 : ∀ P, P ∈ Ps → md 3 (P []) = 0) (H1 : ∀ Y, Y ∈ pw U → Y ≠ [] → ∃ P, P ∈ Ps ∧ md 3 (P Y) ≠ 0) :
    U.length ≤ Ps.length * (d + d) :=
  match Nat.lt_or_ge (Ps.length * (d + d)) U.length with
  | Or.inr hge => hge
  | Or.inl hlt => by
    have h3 : 0 < 3 := by decide
    have hind : ∀ Y, Y ∈ pw U → md 3 (prodF Ps Y) = md 3 (ind Y) := by
      intro Y hY
      match Y, hY with
      | [], _ => rw [prodF_one [] Ps H0]; rfl
      | y :: Y', hY =>
        obtain ⟨P, hPm, hne⟩ := H1 (y :: Y') hY (fun e => nomatch e)
        rw [prodF_zero (y :: Y') Ps P hPm hne]; rfl
    have alt := cd_alt h3 U _ (prodF Ps) (CD_prodF U d Ps hP) hlt
    rw [mdsum h3 (prodF Ps) ind _ (fun T hT => hind T ((pw2_sub U T).1 hT)),
      mdsum h3 (prodF Ps) ind _ (fun T hT => hind T ((pw2_sub U T).2 hT)), (ind_sums U).1, (ind_sums U).2] at alt
    exact Nat.noConfusion alt

/-- **Tardos–Barrington bound for an AND of k MOD_6 gates.** -/
theorem tb_and (Ps : List (List Nat → Nat)) (d : Nat) (G : List Nat) (hCD : ∀ P, P ∈ Ps → ∀ m, CD m G d P)
    (H0 : ∀ P, P ∈ Ps → md 6 (P []) = 0) (H1 : ∀ Y, Y ∈ pw G → Y ≠ [] → ∃ P, P ∈ Ps ∧ md 6 (P Y) ≠ 0) :
    G.length < need (Ps.length * d) (Ps.length * (d + d) + 1) 0 :=
  match Nat.lt_or_ge G.length (need (Ps.length * d) (Ps.length * (d + d) + 1) 0) with
  | Or.inl h => h
  | Or.inr hge => by
    have h02 : ∀ P, P ∈ Ps → md 2 (P []) = 0 := fun P hP => by rw [LibAccBBR.md2_of_md6, H0 P hP]; rfl
    obtain ⟨Bf, Pre, V, eG, hT, hne⟩ :=
      stackK Ps G d (fun P hP => hCD P hP 2) _ 0 (fun _ => []) [] G (inv0K Ps G h02) hge
    have hPG : SubL Pre G := by rw [eG]; exact subl_app V Pre Pre (subl_nil Pre)
    let N := up 0 (0 + (Ps.length * (d + d) + 1))
    have hN : SubL (un Bf N) G := subl_trans _ Pre G (hT N (subl_pw N N (subl_nil N))).1 hPG
    have hproj : ∀ Q, Q ∈ Ps.map (fun P => fun S => P (un Bf S)) → CD 3 N d Q := by
      intro Q hQ
      obtain ⟨P, hP, e⟩ := mem_mapG _ Ps Q hQ
      rw [e]; exact CD_proj (by decide) Bf N d P (CD_sub G (un Bf N) d P hN (hCD P hP 3))
    have H0' : ∀ Q, Q ∈ Ps.map (fun P => fun S => P (un Bf S)) → md 3 (Q []) = 0 := by
      intro Q hQ
      obtain ⟨P, hP, e⟩ := mem_mapG _ Ps Q hQ
      rw [e]; show md 3 (P []) = 0
      rw [LibAccBBR.md3_of_md6, H0 P hP]; rfl
    have H1' : ∀ S, S ∈ pw N → S ≠ [] → ∃ Q, Q ∈ Ps.map (fun P => fun S => P (un Bf S)) ∧ md 3 (Q S) ≠ 0 := by
      intro S hS hSne
      have t := hT S hS
      have hmem : un Bf S ∈ pw G := subl_pw G _ (subl_trans _ Pre G t.1 hPG)
      match S, hS, hSne with
      | [], _, hSne => exact absurd rfl hSne
      | j :: S', hS, _ =>
        have hj : j < 0 + (Ps.length * (d + d) + 1) := by
          have m := mem_up j _ 0 (mem_of_subl j (j :: S') N (pw_subl N _ hS) (List.Mem.head _))
          exact Nat.lt_of_lt_of_le m.2 (Nat.le_of_eq (Nat.zero_add _))
        obtain ⟨P, hP, h6⟩ := H1 _ hmem (LibAccTBMod6.un_ne Bf j S' (hne j hj))
        refine ⟨fun S => P (un Bf S), mem_mapG' _ Ps P hP, fun z => h6 ?_⟩
        exact md_zero_of_dvd (by decide) (LibAccAndMod6.six _ (t.2 P hP) z)
    have bound := nor3_multi _ d N hproj H0' H1'
    rw [len_up, Nat.zero_add, len_mapG] at bound
    exact absurd bound (Nat.not_succ_le_self _)

end LibAccTBMulti

#print axioms LibAccTBMulti.len_allF
#print axioms LibAccTBMulti.mem_allF
#print axioms LibAccTBMulti.allF_mem
#print axioms LibAccTBMulti.mem_mapG
#print axioms LibAccTBMulti.mem_mapG'
#print axioms LibAccTBMulti.len_mapG
#print axioms LibAccTBMulti.stepK
#print axioms LibAccTBMulti.stackK
#print axioms LibAccTBMulti.inv0K
#print axioms LibAccTBMulti.CD_prodF
#print axioms LibAccTBMulti.fac3
#print axioms LibAccTBMulti.prodF_one
#print axioms LibAccTBMulti.prodF_zero
#print axioms LibAccTBMulti.nor3_multi
#print axioms LibAccTBMulti.tb_and
