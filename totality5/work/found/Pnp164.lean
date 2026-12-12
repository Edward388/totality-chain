/-
  T330 piece 164. found/Pnp164 -- the disjunction conditions E3 and E4 for the trees of the layer
  induction (proof complexity ladder, step 3: bounded-depth Frege).

  For a list L of formulas with depth (orL L) <= i <= D (rs injective and nested up to D):
    * Inv3: every true branch of tree i (orL L) contains the pol-labelled branch of tree i B for
      some B in L;
    * Inv4: every false branch of tree i (orL L) is incompatible with every pol-labelled branch of
      tree i B for every B in L.
  At the level where orL L is built these come from ct_E3 / ct_E4 and the forward and backward
  branch relations of the restriction (BrFwd, BrBack of Pnp140); at higher levels both
  restrictions are undone by BrBack and redone by BrFwd, using that the new pairs are matched in
  rs (i + 1) while branches of the restricted trees use only free pigeons and holes (cons_free).
  e34 gives Pnp134's E3 and E4 for the evaluation Tv D.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp163

namespace Found.Pnp164

open Found.Pnp115 (mem_cons_cases)
open Found.Pnp116 (mem_app_l)
open Found.Pnp119 (cm mem_cm_of)
open Found.Pnp125 (lt_of_blt)
open Found.Pnp132 (Fm dual dualL depth depthL)
open Found.Pnp133 (Cons Compat Mt)
open Found.Pnp134 (E3 E4 Sub)
open Found.Pnp136 (MT brs)
open Found.Pnp137 (WF br_mt)
open Found.Pnp139 (bsel restr)
open Found.Pnp140 (RFree restr_ok)
open Found.Pnp141 (ct consB allP consPB)
open Found.Pnp142 (ct_E3 ct_E4 allP_false consPB_false)
open Found.Pnp143 (tp mem_tp tp_mt InjR)
open Found.Pnp146 (diffP rmap mem_diffP diffP_mem)
open Found.Pnp149 (consB_true)
open Found.Pnp153 (PgU HlU mem_rmap)
open Found.Pnp156 (extB)
open Found.Pnp161 (bEq lab pol dnf newP ctAt cmpT tree Tv tv_dual)
open Found.Pnp162 (pgU_get hlU_get freeH_get mB_true newP_sub rfree_step)
open Found.Pnp163 (depth_mem dnf_mem mt_nil wf_tree)

theorem pe {α β : Type} (x : α × β) (b : β) (h : x.2 = b) : (x.1, b) = x := by rw [<- h]

theorem tree_low (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat)) (i : Nat) (A : Fm)
    (h : depth A <= i) : tree N rs dc (i + 1) A = restr (newP N rs i) (tree N rs dc i A) := by
  show bsel (Nat.ble (depth A) i) (restr (newP N rs i) (tree N rs dc i A)) (cmpT N rs i (tree N rs dc i) A) = _
  rw [Found.Pnp118.le_ble _ _ h]
  rfl

theorem tree_new (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat)) (i : Nat) (L : List Fm)
    (h : i < depth (Fm.orL L)) : tree N rs dc (i + 1) (Fm.orL L) = ctAt N rs (i + 1) (dnf (tree N rs dc i) L) := by
  show bsel (Nat.ble (depth (Fm.orL L)) i) (restr (newP N rs i) (tree N rs dc i (Fm.orL L)))
    (cmpT N rs i (tree N rs dc i) (Fm.orL L)) = _
  rw [Found.Pnp111.ble_false_of_lt h]
  rfl

theorem consB_of (p tau : List (Nat × Nat)) (h : forall a, a ∈ tau -> forall b, b ∈ p -> Cons a b) : consB p tau = true := by
  cases e : consB p tau with
  | true => rfl
  | false =>
    have ⟨a, ha⟩ := allP_false _ tau e
    have ⟨b, hb⟩ := allP_false _ p ha.2
    exact absurd (h a ha.1 b hb.1) (consPB_false a b hb.2)

theorem rmap_mem (r t : List (Nat × Nat)) (ht : consB r t = true) : forall F : List (List (Nat × Nat)), t ∈ F ->
    diffP t r ∈ rmap r F
  | [], h => nomatch h
  | u :: F, h => by
    show diffP t r ∈ bsel (consB r u) (diffP u r :: rmap r F) (rmap r F)
    cases mem_cons_cases h with
    | inl e => rw [<- e, ht]; exact List.Mem.head _
    | inr h2 =>
      cases consB r u with
      | true => exact List.Mem.tail _ (rmap_mem r t ht F h2)
      | false => exact rmap_mem r t ht F h2

theorem lab_mem (b : Bool) (x : List (Nat × Nat) × Bool) (hb : x.2 = b) : forall xs, x ∈ xs -> x.1 ∈ lab b xs
  | [], h => nomatch h
  | y :: xs, h => by
    show x.1 ∈ bsel (bEq y.2 b) (y.1 :: lab b xs) (lab b xs)
    cases mem_cons_cases h with
    | inl e =>
      rw [<- e, hb]
      cases b <;> exact List.Mem.head _
    | inr h2 =>
      cases bEq y.2 b with
      | true => exact List.Mem.tail _ (lab_mem b x hb xs h2)
      | false => exact lab_mem b x hb xs h2

theorem dnf_of (tr : Fm -> MT) (l : List Fm) (B : Fm) (hB : B ∈ l) (x : List (Nat × Nat) × Bool)
    (hx : x ∈ brs (tr B)) (hp : x.2 = pol B) : x.1 ∈ dnf tr l :=
  mem_cm_of (fun B => lab (pol B) (brs (tr B))) x.1 B (lab_mem (pol B) x hp _ hx) l hB

/-- A pair on free vertices of rho' is consistent with every pair of rho'. -/
theorem cons_free (N : Nat) (rho : Nat -> Nat) (a b : Nat × Nat) (ha1 : a.1 ∈ PgU N rho) (ha2 : a.2 ∈ HlU N rho)
    (hb : b ∈ tp N rho (N + 1)) : Cons a b /\ Cons b a := by
  have t := mem_tp N rho b (N + 1) hb
  have g1 := pgU_get N rho a.1 ha1
  have g2 := hlU_get N rho a.2 ha2
  have n1 : Not (a.1 = b.1) := fun e => by
    have m : Found.Pnp144.mB N rho a.1 = true := by rw [e]; exact mB_true N rho b.1 t.2.1
    rw [g1.2] at m
    exact Bool.noConfusion m
  have n2 : Not (a.2 = b.2) := fun e => freeH_get N rho a.2 g2.2 b.1 t.1 (mB_true N rho b.1 t.2.1) (t.2.2.symm.trans e.symm)
  exact And.intro (And.intro (fun e => absurd e n1) (fun e => absurd e n2))
    (And.intro (fun e => absurd e.symm n1) (fun e => absurd e.symm n2))

theorem not_tp_of_free (N : Nat) (rho : Nat -> Nat) (z : Nat × Nat) (hz : z.1 ∈ PgU N rho) : Not (z ∈ tp N rho (N + 1)) :=
  fun h => by
    have t := mem_tp N rho z (N + 1) h
    have m := (pgU_get N rho z.1 hz).2
    rw [mB_true N rho z.1 t.2.1] at m
    exact Bool.noConfusion m

def Inv3 (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat)) (i : Nat) (L : List Fm) : Prop :=
  forall s, (s, true) ∈ brs (tree N rs dc i (Fm.orL L)) -> Exists fun B => B ∈ L /\ Exists fun u =>
    (u, pol B) ∈ brs (tree N rs dc i B) /\ forall z, z ∈ u -> z ∈ s

def Inv4 (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat)) (i : Nat) (L : List Fm) : Prop :=
  forall r, (r, false) ∈ brs (tree N rs dc i (Fm.orL L)) -> forall B, B ∈ L -> forall u,
    (u, pol B) ∈ brs (tree N rs dc i B) -> Not (Compat r u)

section
variable (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat))

/-- Branch vertices of a well formed tree over the free universe of rho. -/
theorem br_free (rho : Nat -> Nat) (t : MT) (hw : WF (PgU N rho) (HlU N rho) [] t) (y : List (Nat × Nat) × Bool)
    (hy : y ∈ brs t) (z : Nat × Nat) (hz : z ∈ y.1) : z.1 ∈ PgU N rho /\ z.2 ∈ HlU N rho :=
  (br_mt _ _ t [] hw (mt_nil _ _) y hy).rng z (mem_app_l z [] y.1 hz)

theorem e34 (D : Nat) (hinj : forall i, i <= D -> InjR N (rs i))
    (hext : forall i, i < D -> extB N (rs i) (rs (i + 1)) = true)
    (hdc : forall v i j, dc v = some (i, j) -> i ∈ PgU N (rs 0)) :
    forall i, i <= D -> forall L : List Fm, depth (Fm.orL L) <= i -> Inv3 N rs dc i L /\ Inv4 N rs dc i L
  | 0, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, hi, L, hL => by
    have wi := wf_tree N rs dc D hinj hext hdc i (Nat.le_of_succ_le hi)
    have wi1 := wf_tree N rs dc D hinj hext hdc (i + 1) hi
    have rf := rfree_step N rs i (hinj (i + 1) hi) (hext i hi)
    have M' := tp_mt N (rs (i + 1)) (hinj (i + 1) hi)
    have inv0 : Found.Pnp140.Inv (PgU N (rs (i + 1))) (HlU N (rs (i + 1))) (newP N rs i) [] [] :=
      And.intro (fun _ h => nomatch h) (And.intro (fun _ h => nomatch h) (fun _ h => nomatch h))
    have hmem : forall B, B ∈ L -> depth B <= i := fun B hB =>
      Nat.le_trans (depth_mem L B hB) (Nat.le_of_succ_le_succ hL)
    have rB : forall B, B ∈ L -> tree N rs dc (i + 1) B = restr (newP N rs i) (tree N rs dc i B) :=
      fun B hB => tree_low N rs dc i B (hmem B hB)
    have okB := fun B (hB : B ∈ L) => restr_ok rf (tree N rs dc i B) [] (wi B (hmem B hB)) [] inv0
    have freeB : forall B, B ∈ L -> forall y, y ∈ brs (tree N rs dc (i + 1) B) -> forall z, z ∈ y.1 ->
        z.1 ∈ PgU N (rs (i + 1)) /\ z.2 ∈ HlU N (rs (i + 1)) := fun B hB y hy z hz =>
      br_free N (rs (i + 1)) _ (wi1 B (Nat.le_trans (hmem B hB) (Nat.le_succ i))) y hy z hz
    cases Nat.lt_or_ge i (depth (Fm.orL L)) with
    | inl hnew =>
      -- the level where orL L is built
      have eT := tree_new N rs dc i L hnew
      refine And.intro (fun s hs => ?_) (fun r0 hr B hB u hu => ?_)
      · rw [eT] at hs
        have ⟨tau, htau, hsub⟩ := ct_E3 _ _ _ s hs
        have ⟨t, htF, hc, he⟩ := mem_rmap _ tau _ htau
        have ⟨B, hB, x, hx⟩ := dnf_mem (tree N rs dc i) L t htF
        have cx : Compat x.1 (newP N rs i) := fun a ha b hb =>
          consB_true _ t hc a (hx.2.1 ▸ ha) b (newP_sub N rs i b hb)
        have ⟨y, hy, hy2, hy1⟩ := (okB B hB).2.2 x hx.1 cx
        have hyB : y ∈ brs (tree N rs dc (i + 1) B) := by rw [rB B hB]; exact hy
        refine Exists.intro B (And.intro hB (Exists.intro y.1 (And.intro ?_ (fun z hz => ?_))))
        · have ey : (y.1, pol B) = y := by rw [<- hx.2.2, <- hy2]
          rw [ey]
          exact hyB
        · have fz := freeB B hB y hyB z hz
          apply hsub z
          rw [he]
          exact diffP_mem _ z (not_tp_of_free N (rs (i + 1)) z fz.1) t (hx.2.1 ▸ hy1 z hz)
      · rw [eT] at hr
        have hu' : (u, pol B) ∈ brs (restr (newP N rs i) (tree N rs dc i B)) := by rw [<- rB B hB]; exact hu
        have ⟨x, hx, hx2, hxs, hus⟩ := (okB B hB).2.1 (u, pol B) hu'
        have fu : forall z, z ∈ u -> z.1 ∈ PgU N (rs (i + 1)) /\ z.2 ∈ HlU N (rs (i + 1)) :=
          fun z hz => freeB B hB (u, pol B) hu z hz
        have htF : x.1 ∈ dnf (tree N rs dc i) L := dnf_of _ L B hB x hx hx2
        have hc : consB (tp N (rs (i + 1)) (N + 1)) x.1 = true := consB_of _ _ (fun a ha b hb => by
          cases hxs a ha with
          | inl h1 => exact M'.cons a (newP_sub N rs i a h1) b hb
          | inr h2 => exact (cons_free N (rs (i + 1)) a b (fu a h2).1 (fu a h2).2 hb).1)
        have htau := rmap_mem _ x.1 hc _ htF
        intro hcomp
        refine ct_E4 _ _ _ r0 hr _ htau (fun a ha c hc' => ?_)
        have hc1 := mem_diffP _ c x.1 hc'
        cases hxs c hc1.1 with
        | inl h1 => exact absurd (newP_sub N rs i c h1) hc1.2
        | inr h2 => exact hcomp a ha c h2
    | inr hold =>
      -- a lower level: undo and redo the restriction
      have ih := e34 D hinj hext hdc i (Nat.le_of_succ_le hi) L hold
      have rA := tree_low N rs dc i (Fm.orL L) hold
      have okA := restr_ok rf (tree N rs dc i (Fm.orL L)) [] (wi (Fm.orL L) hold) [] inv0
      have freeA : forall y, y ∈ brs (tree N rs dc (i + 1) (Fm.orL L)) -> forall z, z ∈ y.1 ->
          z.1 ∈ PgU N (rs (i + 1)) /\ z.2 ∈ HlU N (rs (i + 1)) := fun y hy z hz =>
        br_free N (rs (i + 1)) _ (wi1 (Fm.orL L) (Nat.le_trans hold (Nat.le_succ i))) y hy z hz
      -- pairs of a branch undone: new pairs or free pairs, all consistent with the new pairs
      have cnew : forall (w : List (Nat × Nat)), (forall z, z ∈ w -> z.1 ∈ PgU N (rs (i + 1)) /\ z.2 ∈ HlU N (rs (i + 1))) ->
          forall a, (a ∈ newP N rs i \/ a ∈ w) -> forall b, b ∈ newP N rs i -> Cons a b := fun w fw a ha b hb => by
        cases ha with
        | inl h1 => exact M'.cons a (newP_sub N rs i a h1) b (newP_sub N rs i b hb)
        | inr h2 => exact (cons_free N (rs (i + 1)) a b (fw a h2).1 (fw a h2).2 (newP_sub N rs i b hb)).1
      refine And.intro (fun s hs => ?_) (fun r0 hr B hB u hu => ?_)
      · have hs' : (s, true) ∈ brs (restr (newP N rs i) (tree N rs dc i (Fm.orL L))) := by rw [<- rA]; exact hs
        have ⟨x, hx, hx2, hxs, hsx⟩ := okA.2.1 (s, true) hs'
        have fs := fun z (hz : z ∈ s) => freeA (s, true) hs z hz
        have hxt : (x.1, true) ∈ brs (tree N rs dc i (Fm.orL L)) := by
          have ex : (x.1, true) = x := pe x true hx2
          rw [ex]
          exact hx
        have ⟨B, hB, u, hu, hus⟩ := ih.1 x.1 hxt
        have cu : Compat u (newP N rs i) := fun a ha b hb => cnew s fs a (hxs a (hus a ha)) b hb
        have ⟨y, hy, hy2, hy1⟩ := (okB B hB).2.2 (u, pol B) hu cu
        have hyB : y ∈ brs (tree N rs dc (i + 1) B) := by rw [rB B hB]; exact hy
        refine Exists.intro B (And.intro hB (Exists.intro y.1 (And.intro ?_ (fun z hz => ?_))))
        · have ey : (y.1, pol B) = y := pe y (pol B) hy2
          rw [ey]
          exact hyB
        · have fz := freeB B hB y hyB z hz
          cases hxs z (hus z (hy1 z hz)) with
          | inl h1 => exact absurd (newP_sub N rs i z h1) (not_tp_of_free N (rs (i + 1)) z fz.1)
          | inr h2 => exact h2
      · have hr' : (r0, false) ∈ brs (restr (newP N rs i) (tree N rs dc i (Fm.orL L))) := by rw [<- rA]; exact hr
        have hu' : (u, pol B) ∈ brs (restr (newP N rs i) (tree N rs dc i B)) := by rw [<- rB B hB]; exact hu
        have ⟨xA, hxA, hxA2, hxAs, _⟩ := okA.2.1 (r0, false) hr'
        have ⟨xB, hxB, hxB2, hxBs, _⟩ := (okB B hB).2.1 (u, pol B) hu'
        have fr := fun z (hz : z ∈ r0) => freeA (r0, false) hr z hz
        have fu := fun z (hz : z ∈ u) => freeB B hB (u, pol B) hu z hz
        have hxA' : (xA.1, false) ∈ brs (tree N rs dc i (Fm.orL L)) := by
          have ex : (xA.1, false) = xA := pe xA false hxA2
          rw [ex]
          exact hxA
        have hxB' : (xB.1, pol B) ∈ brs (tree N rs dc i B) := by
          have ex : (xB.1, pol B) = xB := pe xB (pol B) hxB2
          rw [ex]
          exact hxB
        intro hcomp
        refine ih.2 xA.1 hxA' B hB xB.1 hxB' (fun a ha c hc => ?_)
        cases hxAs a ha with
        | inl a1 =>
          cases hxBs c hc with
          | inl c1 => exact M'.cons a (newP_sub N rs i a a1) c (newP_sub N rs i c c1)
          | inr c2 => exact (cons_free N (rs (i + 1)) c a (fu c c2).1 (fu c c2).2 (newP_sub N rs i a a1)).2
        | inr a2 =>
          cases hxBs c hc with
          | inl c1 => exact (cons_free N (rs (i + 1)) a c (fr a a2).1 (fr a a2).2 (newP_sub N rs i c c1)).1
          | inr c2 => exact hcomp a a2 c c2

/-- Pnp134's E3 and E4 for the evaluation Tv D. -/
theorem e3_e4 (D : Nat) (hinj : forall i, i <= D -> InjR N (rs i))
    (hext : forall i, i < D -> extB N (rs i) (rs (i + 1)) = true)
    (hdc : forall v i j, dc v = some (i, j) -> i ∈ PgU N (rs 0)) (L : List Fm) (hL : depth (Fm.orL L) <= D) :
    E3 (Tv N rs dc D) L /\ E4 (Tv N rs dc D) L := by
  have h := e34 N rs dc D hinj hext hdc D (Nat.le_refl D) L hL
  refine And.intro (fun s hs => ?_) (fun r hr B hB t ht => ?_)
  · have ⟨B, hB, u, hu, hus⟩ := h.1 s hs
    exact Exists.intro B (And.intro hB (Exists.intro u (And.intro hu hus)))
  · have hr' : (r, !(pol (Fm.orL L))) ∈ brs (tree N rs dc D (Fm.orL L)) := by
      rw [<- tv_dual]
      exact hr
    exact h.2 r hr' B hB t ht

end

end Found.Pnp164

#print axioms Found.Pnp164.pe
#print axioms Found.Pnp164.tree_low
#print axioms Found.Pnp164.tree_new
#print axioms Found.Pnp164.consB_of
#print axioms Found.Pnp164.rmap_mem
#print axioms Found.Pnp164.lab_mem
#print axioms Found.Pnp164.dnf_of
#print axioms Found.Pnp164.cons_free
#print axioms Found.Pnp164.not_tp_of_free
#print axioms Found.Pnp164.br_free
#print axioms Found.Pnp164.e34
#print axioms Found.Pnp164.e3_e4
