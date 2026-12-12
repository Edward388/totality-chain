/-
  T330 piece 170. found/Pnp170 -- one level of the layer induction (proof complexity ladder,
  step 3: bounded-depth Frege).

  Fix a list RL of relevant formulas closed under members, a schedule Ls (matched pigeons per
  level) with Ls j + ms j = N, and K. Cond rs i says: rs 0 is empty, rs j (j <= i) is an
  injective restriction in allSeq with Ls j pairs, each rs (j + 1) extends rs j, and the
  canonical trees built at levels 1, ..., i for the relevant formulas have branches of length
  <= K. Under Cond the trees of the relevant formulas are well formed of height <= K (ht_ok).
  FsAt lists the DNFs that the next level must switch; their terms are small matchings on the
  board (fs_terms). step: if the union bound of good_exists holds at level i + 1, some extension
  ext rs i rho of the sequence satisfies Cond at i + 1 (trees up to level i are unchanged,
  tree_congr; the new canonical trees have branches < t + t because badB is false).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp169

namespace Found.Pnp170

open Found.Pnp115 (Pw mem_cons_cases beq_eq beq_self)
open Found.Pnp116 (len_app)
open Found.Pnp118 (le_ble)
open Found.Pnp111 (ble_false_of_lt)
open Found.Pnp119 (cm mem_cm mem_cm_of)
open Found.Pnp122 (anyL_false_all)
open Found.Pnp124 (allSeq)
open Found.Pnp132 (Fm dual dualL depth depthL)
open Found.Pnp133 (Compat Mt)
open Found.Pnp136 (MT brs ht br_len)
open Found.Pnp137 (WF)
open Found.Pnp139 (bsel)
open Found.Pnp141 (ct)
open Found.Pnp142 (and_l and_r)
open Found.Pnp143 (tp InjR)
open Found.Pnp144 (mB msz inR injB_inj)
open Found.Pnp146 (rmap)
open Found.Pnp151 (codeM codeA)
open Found.Pnp153 (PgU HlU)
open Found.Pnp154 (badB)
open Found.Pnp156 (extB inRx cntRx)
open Found.Pnp159 (good_exists cntRx_pos)
open Found.Pnp161 (pol dnf ctAt cmpT tree depthL_dual depth_dual tree_dual)
open Found.Pnp162 (pgU_of pgU_get hlU_get len_pgU len_hlU dist_pgU dist_hlU)
open Found.Pnp163 (depth_mem dnf_mem ble_false_lt mem_dualL wf_tree ht_tree)
open Found.Pnp165 (mem_single)
open Found.Pnp167 (br_mt0)
open Found.Pnp169 (br_pw cmpT_congr tree_congr)

theorem le_zero_eq : forall j : Nat, j <= 0 -> j = 0
  | 0, _ => rfl
  | j + 1, h => absurd h (Nat.not_succ_le_zero j)

theorem le_succ_cases : forall {j i : Nat}, j <= i + 1 -> j <= i \/ j = i + 1
  | 0, _, _ => Or.inl (Nat.zero_le _)
  | j + 1, 0, h => Or.inr (congrArg (· + 1) (le_zero_eq j (Nat.le_of_succ_le_succ h)))
  | _ + 1, _ + 1, h =>
    match le_succ_cases (Nat.le_of_succ_le_succ h) with
    | Or.inl h' => Or.inl (Nat.succ_le_succ h')
    | Or.inr e => Or.inr (congrArg (· + 1) e)

theorem lt_succ_cases {j i : Nat} (h : j < i + 1) : j < i \/ j = i :=
  match le_succ_cases h with
  | Or.inl h' => Or.inl h'
  | Or.inr e => Or.inr (Nat.succ.inj e)

/-- The extension of a sequence at level i + 1 by rho. -/
def ext (rs : Nat -> Nat -> Nat) (i : Nat) (rho : Nat -> Nat) : Nat -> Nat -> Nat :=
  fun j => bsel (Nat.ble j i) (rs j) rho

theorem ext_lo (rs : Nat -> Nat -> Nat) (i : Nat) (rho : Nat -> Nat) (j : Nat) (h : j <= i) : ext rs i rho j = rs j := by
  show bsel (Nat.ble j i) (rs j) rho = rs j
  rw [le_ble j i h]
  rfl

theorem ext_hi (rs : Nat -> Nat -> Nat) (i : Nat) (rho : Nat -> Nat) : ext rs i rho (i + 1) = rho := by
  show bsel (Nat.ble (i + 1) i) (rs (i + 1)) rho = rho
  rw [ble_false_of_lt (Nat.lt_succ_self i)]
  rfl

def dnfOf (tr : Fm -> MT) : Fm -> List (List (List (Nat × Nat)))
  | .lit _ _ => []
  | .orL l => [dnf tr l]
  | .andL l => [dnf tr (dualL l)]

/-- The DNFs that level i + 1 must switch. -/
def FsAt (tr : Fm -> MT) (i : Nat) (RL : List Fm) : List (List (List (Nat × Nat))) :=
  cm (fun A => bsel (Nat.beq (depth A) (i + 1)) (dnfOf tr A) []) RL

theorem len_FsAt (tr : Fm -> MT) (i : Nat) : forall RL : List Fm, (FsAt tr i RL).length <= RL.length
  | [] => Nat.le_refl 0
  | A :: RL => by
    show (bsel (Nat.beq (depth A) (i + 1)) (dnfOf tr A) [] ++ FsAt tr i RL).length <= RL.length + 1
    rw [len_app]
    have h1 : (bsel (Nat.beq (depth A) (i + 1)) (dnfOf tr A) []).length <= 1 := by
      cases Nat.beq (depth A) (i + 1) with
      | false => exact Nat.zero_le 1
      | true =>
        cases A with
        | lit _ _ => exact Nat.zero_le 1
        | orL _ => exact Nat.le_refl 1
        | andL _ => exact Nat.le_refl 1
    exact Nat.le_trans (Nat.add_le_add h1 (len_FsAt tr i RL)) (Nat.le_of_eq (Nat.add_comm 1 _))

theorem fs_or (tr : Fm -> MT) (i : Nat) (RL : List Fm) (l : List Fm) (hA : Fm.orL l ∈ RL)
    (hd : depth (Fm.orL l) = i + 1) : dnf tr l ∈ FsAt tr i RL :=
  mem_cm_of _ (dnf tr l) (Fm.orL l) (by
    show dnf tr l ∈ bsel (Nat.beq (depth (Fm.orL l)) (i + 1)) [dnf tr l] []
    rw [hd, beq_self]
    exact List.Mem.head _) RL hA

theorem fs_and (tr : Fm -> MT) (i : Nat) (RL : List Fm) (l : List Fm) (hA : Fm.andL l ∈ RL)
    (hd : depth (Fm.andL l) = i + 1) : dnf tr (dualL l) ∈ FsAt tr i RL :=
  mem_cm_of _ (dnf tr (dualL l)) (Fm.andL l) (by
    show dnf tr (dualL l) ∈ bsel (Nat.beq (depth (Fm.andL l)) (i + 1)) [dnf tr (dualL l)] []
    rw [hd, beq_self]
    exact List.Mem.head _) RL hA

/-- A member of FsAt comes from a relevant orL l or andL l of depth i + 1. -/
theorem fs_src (tr : Fm -> MT) (i : Nat) (RL : List Fm) (F : List (List (Nat × Nat))) (h : F ∈ FsAt tr i RL) :
    Exists fun l => depthL l = i /\ ((Fm.orL l ∈ RL /\ F = dnf tr l) \/ (Fm.andL l ∈ RL /\ F = dnf tr (dualL l))) := by
  have ⟨A, hA, hF⟩ := mem_cm _ F RL h
  cases e : Nat.beq (depth A) (i + 1) with
  | false =>
    rw [e] at hF
    exact nomatch hF
  | true =>
    rw [e] at hF
    have hd := beq_eq _ _ e
    cases A with
    | lit _ _ => exact nomatch hF
    | orL l => exact Exists.intro l (And.intro (Nat.succ.inj hd) (Or.inl (And.intro hA (mem_single _ _ hF))))
    | andL l => exact Exists.intro l (And.intro (Nat.succ.inj hd) (Or.inr (And.intro hA (mem_single _ _ hF))))

structure Cond (N : Nat) (dc : Nat -> Option (Nat × Nat)) (K : Nat) (RL : List Fm) (Ls : Nat -> Nat)
    (rs : Nat -> Nat -> Nat) (i : Nat) : Prop where
  c0 : forall x, x < N + 1 -> mB N (rs 0) x = false
  c1 : forall j, j <= i -> rs j ∈ allSeq (N + 1) (N + 1) /\ inR N (Ls j) (rs j) = true
  c2 : forall j, j < i -> extB N (rs j) (rs (j + 1)) = true
  c3 : forall j, j < i -> forall A, A ∈ RL -> depth A = j + 1 ->
    forall x, x ∈ brs (cmpT N rs j (tree N rs dc j) A) -> x.1.length <= K

section
variable (N : Nat) (dc : Nat -> Option (Nat × Nat)) (K : Nat) (RL : List Fm) (Ls ms : Nat -> Nat)

theorem c_inj (rs : Nat -> Nat -> Nat) (i : Nat) (C : Cond N dc K RL Ls rs i) : forall j, j <= i -> InjR N (rs j) :=
  fun j hj => injB_inj N (rs j) (and_l (C.c1 j hj).2)

theorem c_dc (hdcR : forall v i j, dc v = some (i, j) -> i < N + 1) (rs : Nat -> Nat -> Nat) (i : Nat)
    (C : Cond N dc K RL Ls rs i) : forall v a c, dc v = some (a, c) -> a ∈ PgU N (rs 0) :=
  fun v a c hv => pgU_of N (rs 0) a (hdcR v a c hv) (C.c0 a (hdcR v a c hv))

theorem c_hl (rs : Nat -> Nat -> Nat) (i : Nat) (C : Cond N dc K RL Ls rs i) (hlm : forall j, j <= i -> Ls j + ms j = N)
    (j : Nat) (hj : j <= i) : ms j <= (HlU N (rs j)).length /\ (HlU N (rs j)).length <= (PgU N (rs j)).length := by
  have hl := len_hlU N (Ls j) (ms j) (hlm j hj) (rs j) (C.c1 j hj).2
  rw [len_pgU N (Ls j) (ms j) (hlm j hj) (rs j) (C.c1 j hj).2]
  exact And.intro hl.1 (Nat.le_succ_of_le hl.2)

theorem ht_ok (rs : Nat -> Nat -> Nat) (i : Nat) (C : Cond N dc K RL Ls rs i)
    (hdcR : forall v i j, dc v = some (i, j) -> i < N + 1)
    (hRo : forall l B, Fm.orL l ∈ RL -> B ∈ l -> B ∈ RL)
    (hRa : forall l B, Fm.andL l ∈ RL -> B ∈ l -> B ∈ RL) (hK : 1 <= K)
    (hlm : forall j, j <= i -> Ls j + ms j = N) (hroom : forall j, j <= i -> K + (K + K) <= ms j) :
    forall j, j <= i -> forall A, A ∈ RL -> depth A <= j -> ht (tree N rs dc j A) <= K :=
  ht_tree N rs dc i K (c_inj N dc K RL Ls rs i C) C.c2 (c_dc N dc K RL Ls hdcR rs i C) hK (fun A => A ∈ RL) hRo hRa
    (fun j hj => Nat.le_trans (hroom j hj) (c_hl N dc K RL Ls ms rs i C hlm j hj).1)
    (fun j hj => (c_hl N dc K RL Ls ms rs i C hlm j hj).2) C.c3

theorem fs_terms (rs : Nat -> Nat -> Nat) (i : Nat) (C : Cond N dc K RL Ls rs i)
    (hdcR : forall v i j, dc v = some (i, j) -> i < N + 1)
    (hRo : forall l B, Fm.orL l ∈ RL -> B ∈ l -> B ∈ RL)
    (hRa : forall l B, Fm.andL l ∈ RL -> B ∈ l -> B ∈ RL) (hK : 1 <= K)
    (hlm : forall j, j <= i -> Ls j + ms j = N) (hroom : forall j, j <= i -> K + (K + K) <= ms j)
    (F : List (List (Nat × Nat))) (hF : F ∈ FsAt (tree N rs dc i) i RL) :
    (forall t, t ∈ F -> Compat t t /\ Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) t /\ t.length <= K) /\
    (forall t, t ∈ F -> forall a, a ∈ t -> a.1 < N + 1 /\ a.2 < N) := by
  have HT := ht_ok N dc K RL Ls ms rs i C hdcR hRo hRa hK hlm hroom i (Nat.le_refl i)
  have WT := fun A (hA : depth A <= i) =>
    wf_tree N rs dc i (c_inj N dc K RL Ls rs i C) C.c2 (c_dc N dc K RL Ls hdcR rs i C) i (Nat.le_refl i) A hA
  -- every term is the pair list of a branch of a small well formed tree
  have key : forall t, t ∈ F -> Exists fun B => Exists fun x => x ∈ brs (tree N rs dc i B) /\ x.1 = t /\
      WF (PgU N (rs i)) (HlU N (rs i)) [] (tree N rs dc i B) /\ ht (tree N rs dc i B) <= K := by
    intro t ht
    have ⟨l, hl, hc⟩ := fs_src (tree N rs dc i) i RL F hF
    cases hc with
    | inl a =>
      rw [a.2] at ht
      have ⟨B, hB, x, hx, hx1, _⟩ := dnf_mem _ l t ht
      have dB : depth B <= i := Nat.le_trans (depth_mem l B hB) (Nat.le_of_eq hl)
      exact Exists.intro B (Exists.intro x (And.intro hx (And.intro hx1 (And.intro (WT B dB)
        (HT B (hRo l B a.1 hB) dB)))))
    | inr a =>
      rw [a.2] at ht
      have ⟨B, hB, x, hx, hx1, _⟩ := dnf_mem _ (dualL l) t ht
      have ⟨B0, hB0, eB⟩ := mem_dualL l B hB
      have dB0 : depth B0 <= i := Nat.le_trans (depth_mem l B0 hB0) (Nat.le_of_eq hl)
      rw [eB, tree_dual] at hx
      exact Exists.intro B0 (Exists.intro x (And.intro hx (And.intro hx1 (And.intro (WT B0 dB0)
        (HT B0 (hRa l B0 a.1 hB0) dB0)))))
  refine And.intro (fun t ht => ?_) (fun t ht a ha => ?_)
  · have ⟨B, x, hx, hx1, hw, hh⟩ := key t ht
    rw [<- hx1]
    exact And.intro (br_mt0 _ _ _ hw x hx).cons (And.intro (br_pw _ _ _ [] hw x hx).1
      (Nat.le_trans (br_len _ x hx) hh))
  · have ⟨B, x, hx, hx1, hw, _⟩ := key t ht
    rw [<- hx1] at ha
    have r := (br_mt0 _ _ _ hw x hx).rng a ha
    exact And.intro (pgU_get N (rs i) a.1 r.1).1 (hlU_get N (rs i) a.2 r.2).1

theorem step (rs : Nat -> Nat -> Nat) (i : Nat) (C : Cond N dc K RL Ls rs i)
    (hdcR : forall v i j, dc v = some (i, j) -> i < N + 1)
    (hRo : forall l B, Fm.orL l ∈ RL -> B ∈ l -> B ∈ RL)
    (hRa : forall l B, Fm.andL l ∈ RL -> B ∈ l -> B ∈ RL) (hK : 1 <= K)
    (hlm : forall j, j <= i + 1 -> Ls j + ms j = N) (hroom : forall j, j <= i -> K + (K + K) <= ms j)
    (t q : Nat) (hq : Ls i + q = Ls (i + 1) + 1) (hD : (ms (i + 1) + 1) * ms (i + 1) <= q) (hq1 : 1 <= q)
    (hKt : t + t <= K + 1)
    (hsm : RL.length * ((ms (i + 1) + 1) * (((ms (i + 1) + 1) * ms (i + 1)) ^ t *
      ((codeM K (t + t)).length * (codeA (K + K + (ms (i + 1) + 1 + ms (i + 1))) (t + t)).length))) < q ^ t) :
    Exists fun rs' => Cond N dc K RL Ls rs' (i + 1) := by
  have hlm' : forall j, j <= i -> Ls j + ms j = N := fun j hj => hlm j (Nat.le_succ_of_le hj)
  have c1i := C.c1 i (Nat.le_refl i)
  have hmsz : msz N (rs i) = Ls i := beq_eq _ _ (and_r c1i.2)
  cases q with
  | zero => exact absurd hq1 (Nat.not_succ_le_zero 0)
  | succ d =>
    have hd : Ls i + d = Ls (i + 1) := Nat.succ.inj hq
    have h0 := cntRx_pos N (Ls i) d (rs i) c1i.1 c1i.2 (by rw [hd]; exact Nat.le.intro (hlm (i + 1) (Nat.le_refl _)))
    rw [hd] at h0
    have hq' : msz N (rs i) + (d + 1) = Ls (i + 1) + 1 := by rw [hmsz]; exact hq
    have ⟨rho, hrA, hrR, hgood⟩ := good_exists N (Ls (i + 1)) (ms (i + 1)) K t (d + 1) (rs i)
      (hlm (i + 1) (Nat.le_refl _)) hq' hD hq1 (FsAt (tree N rs dc i) i RL)
      (fun F hF => fs_terms N dc K RL Ls ms rs i C hdcR hRo hRa hK hlm' hroom F hF) h0
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (len_FsAt _ i RL)) hsm)
    refine Exists.intro (ext rs i rho) (Cond.mk ?_ ?_ ?_ ?_)
    · intro x hx
      rw [ext_lo rs i rho 0 (Nat.zero_le i)]
      exact C.c0 x hx
    · intro j hj
      cases le_succ_cases hj with
      | inl h => rw [ext_lo rs i rho j h]; exact C.c1 j h
      | inr e => rw [e, ext_hi]; exact And.intro hrA (and_l hrR)
    · intro j hj
      cases lt_succ_cases hj with
      | inl h =>
        rw [ext_lo rs i rho j (Nat.le_of_lt h), ext_lo rs i rho (j + 1) h]
        exact C.c2 j h
      | inr e =>
        rw [e, ext_lo rs i rho i (Nat.le_refl i), ext_hi]
        exact and_r hrR
    · intro j hj A hA hdA x hx
      cases lt_succ_cases hj with
      | inl h =>
        have tc := tree_congr N rs (ext rs i rho) dc j (fun j' hj' => ext_lo rs i rho j' (Nat.le_trans hj' (Nat.le_of_lt h)))
        rw [cmpT_congr N rs (ext rs i rho) j (ext_lo rs i rho (j + 1) h) (tree N rs dc j)
          (tree N (ext rs i rho) dc j) tc A] at hx
        exact C.c3 j h A hA hdA x hx
      | inr e =>
        rw [e] at hx hdA
        have tc := tree_congr N rs (ext rs i rho) dc i (fun j' hj' => ext_lo rs i rho j' hj')
        rw [cmpT_congr N (ext rs i rho) (ext rs i rho) i rfl (tree N rs dc i) (tree N (ext rs i rho) dc i) tc A] at hx
        have hlen : forall F, F ∈ FsAt (tree N rs dc i) i RL -> forall y, y ∈ brs (ctAt N (ext rs i rho) (i + 1) F) ->
            y.1.length <= K := fun F hF y hy => by
          have e2 : ctAt N (ext rs i rho) (i + 1) F = ct (PgU N rho) (HlU N rho) (rmap (tp N rho (N + 1)) F) [] := by
            show ct (PgU N (ext rs i rho (i + 1))) (HlU N (ext rs i rho (i + 1)))
              (rmap (tp N (ext rs i rho (i + 1)) (N + 1)) F) [] = _
            rw [ext_hi]
          rw [e2] at hy
          have hb : Found.Pnp115.anyL (fun x : List (Nat × Nat) × Bool => Nat.ble (t + t) x.1.length)
              (brs (ct (PgU N rho) (HlU N rho) (rmap (tp N rho (N + 1)) F) [])) = false := hgood F hF
          have b := anyL_false_all _ _ hb y hy
          exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (ble_false_lt _ _ b) hKt)
        cases A with
        | lit _ _ =>
          have hx' : x ∈ [(([] : List (Nat × Nat)), false)] := hx
          cases mem_cons_cases hx' with
          | inl ex => rw [ex]; exact Nat.zero_le K
          | inr h2 => exact nomatch h2
        | orL l => exact hlen _ (fs_or _ i RL l hA hdA) x hx
        | andL l => exact hlen _ (fs_and _ i RL l hA hdA) x hx

theorem build (D : Nat) (hdcR : forall v i j, dc v = some (i, j) -> i < N + 1)
    (hRo : forall l B, Fm.orL l ∈ RL -> B ∈ l -> B ∈ RL)
    (hRa : forall l B, Fm.andL l ∈ RL -> B ∈ l -> B ∈ RL) (hK : 1 <= K)
    (hlm : forall j, j <= D -> Ls j + ms j = N) (hroom : forall j, j <= D -> K + (K + K) <= ms j)
    (hL0 : Ls 0 = 0) (t : Nat) (qs : Nat -> Nat) (hq : forall j, j < D -> Ls j + qs j = Ls (j + 1) + 1)
    (hD : forall j, j < D -> (ms (j + 1) + 1) * ms (j + 1) <= qs j) (hq1 : forall j, j < D -> 1 <= qs j)
    (hKt : t + t <= K + 1)
    (hsm : forall j, j < D -> RL.length * ((ms (j + 1) + 1) * (((ms (j + 1) + 1) * ms (j + 1)) ^ t *
      ((codeM K (t + t)).length * (codeA (K + K + (ms (j + 1) + 1 + ms (j + 1))) (t + t)).length))) < qs j ^ t) :
    forall i, i <= D -> Exists fun rs => Cond N dc K RL Ls rs i
  | 0, _ => by
    have ⟨b, hb, hb0, hm⟩ := Found.Pnp169.start_exists N
    refine Exists.intro (fun _ => b) (Cond.mk hm (fun j hj => ?_) (fun j hj => absurd hj (Nat.not_lt_zero j))
      (fun j hj => absurd hj (Nat.not_lt_zero j)))
    rw [le_zero_eq j hj]
    show b ∈ allSeq (N + 1) (N + 1) /\ inR N (Ls 0) b = true
    rw [hL0]
    exact And.intro hb hb0
  | i + 1, hi => by
    have ⟨rs, C⟩ := build D hdcR hRo hRa hK hlm hroom hL0 t qs hq hD hq1 hKt hsm i (Nat.le_of_succ_le hi)
    exact step N dc K RL Ls ms rs i C hdcR hRo hRa hK (fun j hj => hlm j (Nat.le_trans hj hi))
      (fun j hj => hroom j (Nat.le_trans hj (Nat.le_of_succ_le hi))) t (qs i) (hq i hi) (hD i hi) (hq1 i hi) hKt (hsm i hi)

end

end Found.Pnp170

#print axioms Found.Pnp170.le_zero_eq
#print axioms Found.Pnp170.le_succ_cases
#print axioms Found.Pnp170.lt_succ_cases
#print axioms Found.Pnp170.ext_lo
#print axioms Found.Pnp170.ext_hi
#print axioms Found.Pnp170.len_FsAt
#print axioms Found.Pnp170.fs_or
#print axioms Found.Pnp170.fs_and
#print axioms Found.Pnp170.fs_src
#print axioms Found.Pnp170.c_inj
#print axioms Found.Pnp170.c_dc
#print axioms Found.Pnp170.c_hl
#print axioms Found.Pnp170.ht_ok
#print axioms Found.Pnp170.fs_terms
#print axioms Found.Pnp170.step
#print axioms Found.Pnp170.build
