/-
  T330 piece 163. found/Pnp163 -- the trees of the layer induction are well formed and low
  (proof complexity ladder, step 3: bounded-depth Frege).

  Assume rs i injective for i <= D, rs (i + 1) extending rs i for i < D, and every decoded
  literal pigeon free at level 0. Then
    * wf_tree: for i <= D and depth A <= i, tree i A is well formed over the free pigeons and
      holes of rs i (restr_ok with rfree_step for the restricted trees, ct_wf with rmap_rng for
      the new canonical trees, whose terms are branches of well formed trees, br_mt);
    * ht_tree: for a set Rel of formulas closed under members, if every new canonical tree of a
      formula of Rel has branches of length at most K, 1 <= K and K + 2K fits into the free holes
      at every level, then ht (tree i A) <= K for A in Rel with depth A <= i (ct_ht of Pnp160,
      ht_restr).
  Tools: le_max_l, le_max_r, depth_mem, mem_lab, dnf_mem, len_diffP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp162

namespace Found.Pnp163

open Found.Pnp115 (mem_cons_cases)
open Found.Pnp116 (mem_app_l)
open Found.Pnp119 (cm mem_cm)
open Found.Pnp123 (Dist)
open Found.Pnp133 (Compat Mt compat_mono)
open Found.Pnp132 (Fm dual dualL depth depthL)
open Found.Pnp136 (MT brs ht br_len)
open Found.Pnp137 (WF br_mt)
open Found.Pnp139 (bsel restr ht_restr)
open Found.Pnp140 (restr_ok)
open Found.Pnp141 (mkCh ct ct_wf wfp_mkCh inch_mkCh vtx)
open Found.Pnp143 (tp InjR)
open Found.Pnp146 (diffP rmap mem_diffP)
open Found.Pnp150 (len_vtx)
open Found.Pnp153 (PgU HlU mem_rmap rmap_rng)
open Found.Pnp156 (extB)
open Found.Pnp160 (ct_ht)
open Found.Pnp161 (bEq lab pol dnf litT newP ctAt cmpT base tree depthL_dual tree_dual)
open Found.Pnp162 (pgU_get hlU_get rfree_step dist_pgU dist_hlU)

theorem le_max_l (a b : Nat) : a <= Nat.max a b := by
  show a <= @ite Nat (a <= b) (Nat.decLe a b) b a
  cases Nat.decLe a b with
  | isTrue h => exact h
  | isFalse h => exact Nat.le_refl a

theorem le_max_r (a b : Nat) : b <= Nat.max a b := by
  show b <= @ite Nat (a <= b) (Nat.decLe a b) b a
  cases Nat.decLe a b with
  | isTrue h => exact Nat.le_refl b
  | isFalse h =>
    cases Nat.lt_or_ge a b with
    | inl l => exact absurd (Nat.le_of_lt l) h
    | inr g => exact g

theorem depth_mem : forall (l : List Fm) (B : Fm), B ∈ l -> depth B <= depthL l
  | [], _, h => nomatch h
  | f :: l, B, h => by
    show depth B <= Nat.max (depth f) (depthL l)
    cases mem_cons_cases h with
    | inl e => rw [e]; exact le_max_l _ _
    | inr h2 => exact Nat.le_trans (depth_mem l B h2) (le_max_r _ _)

theorem mem_lab (b : Bool) (t : List (Nat × Nat)) : forall xs : List (List (Nat × Nat) × Bool), t ∈ lab b xs ->
    Exists fun x => x ∈ xs /\ x.1 = t /\ x.2 = b
  | [], h => nomatch h
  | x :: xs, h => by
    have h' : t ∈ bsel (bEq x.2 b) (x.1 :: lab b xs) (lab b xs) := h
    cases e : bEq x.2 b with
    | true =>
      rw [e] at h'
      cases mem_cons_cases h' with
      | inl q =>
        refine Exists.intro x (And.intro (List.Mem.head _) (And.intro q.symm ?_))
        cases x with
        | mk a c => cases c <;> cases b <;> first | rfl | exact Bool.noConfusion e
      | inr h2 =>
        have ⟨y, hy⟩ := mem_lab b t xs h2
        exact Exists.intro y (And.intro (List.Mem.tail _ hy.1) hy.2)
    | false =>
      rw [e] at h'
      have ⟨y, hy⟩ := mem_lab b t xs h'
      exact Exists.intro y (And.intro (List.Mem.tail _ hy.1) hy.2)

theorem dnf_mem (tr : Fm -> MT) (l : List Fm) (t : List (Nat × Nat)) (h : t ∈ dnf tr l) :
    Exists fun B => B ∈ l /\ Exists fun x => x ∈ brs (tr B) /\ x.1 = t /\ x.2 = pol B := by
  have ⟨B, hB⟩ := mem_cm _ t l h
  have ⟨x, hx⟩ := mem_lab (pol B) t (brs (tr B)) hB.2
  exact Exists.intro B (And.intro hB.1 (Exists.intro x hx))

theorem len_diffP (b : List (Nat × Nat)) : forall a : List (Nat × Nat), (diffP a b).length <= a.length
  | [] => Nat.le_refl 0
  | x :: a => by
    show (bsel (Found.Pnp141.memP x b) (diffP a b) (x :: diffP a b)).length <= a.length + 1
    cases Found.Pnp141.memP x b with
    | true => exact Nat.le_succ_of_le (len_diffP b a)
    | false => exact Nat.succ_le_succ (len_diffP b a)

theorem ble_false_lt (a b : Nat) (h : Nat.ble a b = false) : b < a := by
  cases Nat.lt_or_ge b a with
  | inl l => exact l
  | inr g =>
    have t := Found.Pnp118.le_ble a b g
    rw [h] at t
    exact Bool.noConfusion t

theorem mt_nil (Pg Hl : List Nat) : Mt Pg Hl [] := Mt.mk (fun _ h => nomatch h) (fun _ h => nomatch h)

section
variable (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat))

theorem wf_lit (hdc : forall v i j, dc v = some (i, j) -> i ∈ PgU N (rs 0)) (v : Nat) : WF (PgU N (rs 0)) (HlU N (rs 0)) [] (litT N rs dc v) := by
  show WF (PgU N (rs 0)) (HlU N (rs 0)) [] (match dc v with
    | none => MT.leaf false
    | some (i, j) => MT.qp i (mkCh (fun j' => MT.leaf (Nat.beq j' j)) (HlU N (rs 0))))
  cases e : dc v with
  | none => exact True.intro
  | some ij =>
    cases ij with
    | mk i j =>
      refine And.intro (hdc v i j e) (And.intro (fun _ h => nomatch h) (And.intro ?_ ?_))
      · exact wfp_mkCh _ _ [] i _ (HlU N (rs 0)) (dist_hlU N (rs 0))
          (fun j' hj' => And.intro hj' (And.intro (fun _ h => nomatch h) True.intro))
      · exact fun j' hj' _ => Exists.intro _ (inch_mkCh (fun j' => MT.leaf (Nat.beq j' j)) j' (HlU N (rs 0)) hj')

/-- Terms of the DNF at level i are inside the board. -/
theorem dnf_rng (i : Nat) (l : List Fm)
    (hw : forall B, B ∈ l -> WF (PgU N (rs i)) (HlU N (rs i)) [] (tree N rs dc i B)) :
    forall t, t ∈ dnf (tree N rs dc i) l -> forall a, a ∈ t -> a.1 < N + 1 /\ a.2 < N := fun t ht a ha => by
  have ⟨B, hB, x, hx⟩ := dnf_mem (tree N rs dc i) l t ht
  have M := br_mt _ _ (tree N rs dc i B) [] (hw B hB) (mt_nil _ _) x hx.1
  have hm : a ∈ x.1 ++ [] := mem_app_l a [] x.1 (hx.2.1 ▸ ha)
  have r := M.rng a hm
  exact And.intro (pgU_get N (rs i) a.1 r.1).1 (hlU_get N (rs i) a.2 r.2).1

theorem wf_tree (D : Nat) (hinj : forall i, i <= D -> InjR N (rs i))
    (hext : forall i, i < D -> extB N (rs i) (rs (i + 1)) = true)
    (hdc : forall v i j, dc v = some (i, j) -> i ∈ PgU N (rs 0)) : forall i, i <= D -> forall A : Fm, depth A <= i ->
    WF (PgU N (rs i)) (HlU N (rs i)) [] (tree N rs dc i A)
  | 0, _, .lit v _, _ => wf_lit N rs dc hdc v
  | 0, _, .orL _, h => absurd h (Nat.not_succ_le_zero _)
  | 0, _, .andL _, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, hi, A, hA => by
    show WF (PgU N (rs (i + 1))) (HlU N (rs (i + 1))) []
      (bsel (Nat.ble (depth A) i) (restr (newP N rs i) (tree N rs dc i A)) (cmpT N rs i (tree N rs dc i) A))
    have ih := wf_tree D hinj hext hdc i (Nat.le_of_succ_le hi)
    have rf := rfree_step N rs i (hinj (i + 1) hi) (hext i hi)
    cases e : Nat.ble (depth A) i with
    | true =>
      exact (restr_ok rf (tree N rs dc i A) [] (ih A (Found.Pnp118.ble_le _ _ e)) []
        (And.intro (fun _ h => nomatch h) (And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)))).1
    | false =>
      cases A with
      | lit v b =>
        have t : Nat.ble (depth (Fm.lit v b)) i = true := Found.Pnp118.le_ble _ _ (Nat.zero_le i)
        exact Bool.noConfusion (t.symm.trans e)
      | orL l =>
        have hl : depthL l <= i := Nat.le_of_succ_le_succ hA
        exact ct_wf _ _ (dist_pgU N (rs (i + 1))) (dist_hlU N (rs (i + 1))) _
          (rmap_rng N (rs (i + 1)) _ (dnf_rng N rs dc i l (fun B hB => ih B (Nat.le_trans (depth_mem l B hB) hl)))) []
      | andL l =>
        have hl : depthL (dualL l) <= i := by rw [depthL_dual]; exact Nat.le_of_succ_le_succ hA
        exact ct_wf _ _ (dist_pgU N (rs (i + 1))) (dist_hlU N (rs (i + 1))) _
          (rmap_rng N (rs (i + 1)) _ (dnf_rng N rs dc i (dualL l)
            (fun B hB => ih B (Nat.le_trans (depth_mem (dualL l) B hB) hl)))) []

theorem mem_dualL : forall (l : List Fm) (B' : Fm), B' ∈ dualL l -> Exists fun B => B ∈ l /\ B' = dual B
  | [], _, h => nomatch h
  | f :: l, B', h => by
    have h' : B' ∈ dual f :: dualL l := h
    cases mem_cons_cases h' with
    | inl e => exact Exists.intro f (And.intro (List.Mem.head _) e)
    | inr h2 =>
      have ⟨B, hB⟩ := mem_dualL l B' h2
      exact Exists.intro B (And.intro (List.Mem.tail _ hB.1) hB.2)

/-- The terms of a new canonical tree: matchings inside the next universe with few vertices. -/
theorem terms_ok (i K : Nat) (l : List Fm)
    (hw : forall B, B ∈ l -> WF (PgU N (rs i)) (HlU N (rs i)) [] (tree N rs dc i B))
    (hh : forall B, B ∈ l -> ht (tree N rs dc i B) <= K) :
    forall tau, tau ∈ rmap (tp N (rs (i + 1)) (N + 1)) (dnf (tree N rs dc i) l) ->
      Compat tau tau /\ (forall a, a ∈ tau -> a.1 ∈ PgU N (rs (i + 1)) /\ a.2 ∈ HlU N (rs (i + 1))) /\
      (vtx tau).length <= K + K := fun tau ht0 => by
  have ⟨t, htF, _, he⟩ := mem_rmap _ tau _ ht0
  have ⟨B, hB, x, hx⟩ := dnf_mem (tree N rs dc i) l t htF
  have M := br_mt _ _ (tree N rs dc i B) [] (hw B hB) (mt_nil _ _) x hx.1
  have sub : forall a, a ∈ tau -> a ∈ x.1 ++ [] := fun a ha => by
    rw [he] at ha
    exact mem_app_l a [] x.1 (hx.2.1 ▸ (mem_diffP _ a t ha).1)
  refine And.intro (compat_mono _ _ tau tau M.cons sub sub)
    (And.intro (rmap_rng N (rs (i + 1)) _ (dnf_rng N rs dc i l hw) tau ht0) ?_)
  rw [len_vtx]
  have lt : tau.length <= K := by
    rw [he]
    exact Nat.le_trans (len_diffP _ t) (Nat.le_trans (Nat.le_of_eq (congrArg List.length hx.2.1.symm))
      (Nat.le_trans (br_len _ x hx.1) (hh B hB)))
  exact Nat.add_le_add lt lt

theorem ht_lit (K : Nat) (hK : 1 <= K) (v : Nat) : ht (litT N rs dc v) <= K := by
  show ht (match dc v with
    | none => MT.leaf false
    | some (i, j) => MT.qp i (mkCh (fun j' => MT.leaf (Nat.beq j' j)) (HlU N (rs 0)))) <= K
  cases e : dc v with
  | none => exact Nat.zero_le K
  | some ij =>
    cases ij with
    | mk i j =>
      show Found.Pnp136.htL (mkCh (fun j' => MT.leaf (Nat.beq j' j)) (HlU N (rs 0))) + 1 <= K
      exact Nat.le_trans (Nat.succ_le_succ (Found.Pnp160.htL_mk _ 0 _ (fun _ _ => Nat.le_refl 0))) hK

/-- The trees of formulas of a member-closed set are low. -/
theorem ht_tree (D K : Nat) (hinj : forall i, i <= D -> InjR N (rs i))
    (hext : forall i, i < D -> extB N (rs i) (rs (i + 1)) = true)
    (hdc : forall v i j, dc v = some (i, j) -> i ∈ PgU N (rs 0)) (hK : 1 <= K)
    (Rel : Fm -> Prop) (hRo : forall l B, Rel (Fm.orL l) -> B ∈ l -> Rel B)
    (hRa : forall l B, Rel (Fm.andL l) -> B ∈ l -> Rel B)
    (hroom : forall i, i <= D -> K + (K + K) <= (HlU N (rs i)).length)
    (hsz : forall i, i <= D -> (HlU N (rs i)).length <= (PgU N (rs i)).length)
    (hgood : forall i, i < D -> forall A, Rel A -> depth A = i + 1 ->
      forall x, x ∈ brs (cmpT N rs i (tree N rs dc i) A) -> x.1.length <= K) :
    forall i, i <= D -> forall A, Rel A -> depth A <= i -> ht (tree N rs dc i A) <= K
  | 0, _, .lit v _, _, _ => ht_lit N rs dc K hK v
  | 0, _, .orL _, _, h => absurd h (Nat.not_succ_le_zero _)
  | 0, _, .andL _, _, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, hi, A, hR, hA => by
    show ht (bsel (Nat.ble (depth A) i) (restr (newP N rs i) (tree N rs dc i A)) (cmpT N rs i (tree N rs dc i) A)) <= K
    have ih := ht_tree D K hinj hext hdc hK Rel hRo hRa hroom hsz hgood i (Nat.le_of_succ_le hi)
    have wi := wf_tree N rs dc D hinj hext hdc i (Nat.le_of_succ_le hi)
    cases e : Nat.ble (depth A) i with
    | true => exact Nat.le_trans (ht_restr _ _) (ih A hR (Found.Pnp118.ble_le _ _ e))
    | false =>
      have dA : depth A = i + 1 := Nat.le_antisymm hA (ble_false_lt _ _ e)
      have gb := hgood i hi A hR dA
      have room : ([] : List (Nat × Nat)).length + K + (K + K) <= (HlU N (rs (i + 1))).length := by
        rw [List.length_nil, Nat.zero_add]
        exact hroom (i + 1) hi
      cases A with
      | lit v b =>
        have t : Nat.ble (depth (Fm.lit v b)) i = true := Found.Pnp118.le_ble _ _ (Nat.zero_le i)
        exact Bool.noConfusion (t.symm.trans e)
      | orL l =>
        have hl : depthL l <= i := Nat.le_of_succ_le_succ hA
        exact ct_ht _ _ (dist_pgU N (rs (i + 1))) (dist_hlU N (rs (i + 1))) (hsz (i + 1) hi) (K + K) _
          (terms_ok N rs dc i K l (fun B hB => wi B (Nat.le_trans (depth_mem l B hB) hl))
            (fun B hB => ih B (hRo l B hR hB) (Nat.le_trans (depth_mem l B hB) hl))) [] K room gb
      | andL l =>
        have hl : depthL (dualL l) <= i := by rw [depthL_dual]; exact Nat.le_of_succ_le_succ hA
        exact ct_ht _ _ (dist_pgU N (rs (i + 1))) (dist_hlU N (rs (i + 1))) (hsz (i + 1) hi) (K + K) _
          (terms_ok N rs dc i K (dualL l) (fun B hB => wi B (Nat.le_trans (depth_mem (dualL l) B hB) hl))
            (fun B' hB' => by
              have ⟨B, hB⟩ := mem_dualL l B' hB'
              rw [hB.2, tree_dual]
              have hd : depth B <= i := by
                have t := Nat.le_trans (depth_mem (dualL l) B' hB') hl
                rw [hB.2, Found.Pnp161.depth_dual] at t
                exact t
              exact ih B (hRa l B hR hB.1) hd)) [] K room gb

end

end Found.Pnp163

#print axioms Found.Pnp163.le_max_l
#print axioms Found.Pnp163.le_max_r
#print axioms Found.Pnp163.depth_mem
#print axioms Found.Pnp163.mem_lab
#print axioms Found.Pnp163.dnf_mem
#print axioms Found.Pnp163.len_diffP
#print axioms Found.Pnp163.ble_false_lt
#print axioms Found.Pnp163.mt_nil
#print axioms Found.Pnp163.wf_lit
#print axioms Found.Pnp163.dnf_rng
#print axioms Found.Pnp163.wf_tree
#print axioms Found.Pnp163.mem_dualL
#print axioms Found.Pnp163.terms_ok
#print axioms Found.Pnp163.ht_lit
#print axioms Found.Pnp163.ht_tree
