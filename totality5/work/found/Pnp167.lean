/-
  T330 piece 167. found/Pnp167 -- the evaluation conditions at the last level of the layer
  induction (proof complexity ladder, step 3: bounded-depth Frege).

  At level D the evaluation Tv D A s := (s, pol A) in brs (tree D A) lives on the free pigeons
  and holes of rs D. For a formula whose tree is well formed and of height at most K:
    E1, KC (tv_e1, tv_kc): the branches are matchings of size <= K, and a branch of the dual
      (label !pol A) is incompatible with every branch of A (different labels, br_inc);
    KComp (tv_kcomp): every small matching is compatible with some branch (tree_comp), which is
      a branch of A or of its dual.
  The restriction tp (rs D) frees exactly the unmatched pigeons and holes (free_D), and with a
  decoder dc inverting the variable code cd the literal trees give the literal conditions LitOk2
  (litok_D, from lit_tree).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp166

namespace Found.Pnp167

open Found.Pnp115 (beq_self)
open Found.Pnp116 (mem_app_l)
open Found.Pnp123 (Dist)
open Found.Pnp124 (rng mem_rng mem_rng_of)
open Found.Pnp125 (lt_of_blt)
open Found.Pnp132 (Fm dual)
open Found.Pnp133 (Compat Mt)
open Found.Pnp134 (E1 KC KComp)
open Found.Pnp135 (Free)
open Found.Pnp136 (MT brs ht br_len)
open Found.Pnp137 (WF br_mt br_inc mt_sub)
open Found.Pnp138 (tree_comp)
open Found.Pnp140 (beq_ne)
open Found.Pnp143 (tp mem_tp tp_mem tp_mt InjR)
open Found.Pnp144 (mB)
open Found.Pnp153 (PgU HlU)
open Found.Pnp156 (extB)
open Found.Pnp161 (pol tree Tv tv_dual)
open Found.Pnp162 (pgU_of pgU_get hlU_of hlU_get freeH_get freeH_of mB_true dist_hlU)
open Found.Pnp163 (mt_nil)
open Found.Pnp164 (pe)
open Found.Pnp165 (lit_tree)
open Found.Pnp166 (LitOk2)

theorem bool_cases : forall c b : Bool, c = b \/ c = !b
  | true, true => Or.inl rfl
  | true, false => Or.inr rfl
  | false, true => Or.inr rfl
  | false, false => Or.inl rfl

theorem not_neg : forall b : Bool, Not ((!b) = b)
  | true, h => Bool.noConfusion h
  | false, h => Bool.noConfusion h

theorem br_mt0 (Pg Hl : List Nat) (t : MT) (hw : WF Pg Hl [] t) (x : List (Nat × Nat) × Bool) (hx : x ∈ brs t) :
    Mt Pg Hl x.1 :=
  mt_sub Pg Hl x.1 (x.1 ++ []) (br_mt Pg Hl t [] hw (mt_nil Pg Hl) x hx) (fun z hz => mem_app_l z [] x.1 hz)

section
variable (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat)) (D : Nat)

theorem tv_e1 (Pg Hl : List Nat) (K : Nat) (A : Fm) (hw : WF Pg Hl [] (tree N rs dc D A))
    (hh : ht (tree N rs dc D A) <= K) : E1 Pg Hl K (Tv N rs dc D) A := fun s hs =>
  And.intro (br_mt0 Pg Hl _ hw (s, pol A) hs) (Nat.le_trans (br_len _ (s, pol A) hs) hh)

theorem tv_kc (Pg Hl : List Nat) (K : Nat) (A : Fm) (hw : WF Pg Hl [] (tree N rs dc D A))
    (hh : ht (tree N rs dc D A) <= K) : KC Pg Hl K (Tv N rs dc D) A := fun s hs => by
  have hs' : (s, !(pol A)) ∈ brs (tree N rs dc D A) := by rw [<- tv_dual N rs dc D A s]; exact hs
  exact And.intro (br_mt0 Pg Hl _ hw (s, !(pol A)) hs')
    (And.intro (Nat.le_trans (br_len _ (s, !(pol A)) hs') hh)
      (fun t ht' => br_inc Pg Hl _ [] hw (s, !(pol A)) (t, pol A) hs' ht' (not_neg (pol A))))

theorem tv_kcomp (Pg Hl : List Nat) (dP : Dist Pg) (dH : Dist Hl) (hsz : Hl.length <= Pg.length) (K : Nat)
    (A : Fm) (hw : WF Pg Hl [] (tree N rs dc D A)) (hh : ht (tree N rs dc D A) <= K) :
    KComp Pg Hl K (Tv N rs dc D) A := fun p hp hl => by
  have ⟨x, hx, hc⟩ := tree_comp Pg Hl dP dH hsz _ hw p hp (Nat.le_trans (Nat.add_le_add_left hh _) hl)
  refine Exists.intro x.1 (And.intro ?_ hc)
  cases bool_cases x.2 (pol A) with
  | inl e =>
    apply Or.inl
    show (x.1, pol A) ∈ brs (tree N rs dc D A)
    rw [pe x _ e]
    exact hx
  | inr e =>
    apply Or.inr
    rw [tv_dual N rs dc D A x.1, pe x _ e]
    exact hx

end

theorem free_D (N : Nat) (rho : Nat -> Nat) (hinj : InjR N rho) :
    Free (rng (N + 1)) (rng N) (PgU N rho) (HlU N rho) (tp N rho (N + 1)) := by
  refine Free.mk (fun i hi hp => ?_) (fun j hj hp => ?_) (fun j hj => ?_) (tp_mt N rho hinj) (dist_hlU N rho)
  · have il := mem_rng (N + 1) i hi
    refine pgU_of N rho i il ?_
    cases e : mB N rho i with
    | false => rfl
    | true => exact absurd rfl (hp (i, rho i) (tp_mem N rho i (lt_of_blt _ _ e) (N + 1) il))
  · exact hlU_of N rho j (mem_rng N j hj) (freeH_of N rho j (fun x hx hm e =>
      hp (x, rho x) (tp_mem N rho x (lt_of_blt _ _ hm) (N + 1) hx) e))
  · exact mem_rng_of N j (hlU_get N rho j hj).1

theorem litok_D (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat)) (D : Nat)
    (hinj : forall i, i <= D -> InjR N (rs i))
    (hext : forall i, i < D -> extB N (rs i) (rs (i + 1)) = true)
    (hdc : forall v i j, dc v = some (i, j) -> i ∈ PgU N (rs 0)) (cd : Nat -> Nat -> Nat)
    (hcd : forall i j, i < N + 1 -> j < N -> dc (cd i j) = some (i, j)) :
    LitOk2 (rng (N + 1)) (rng N) (PgU N (rs D)) (HlU N (rs D)) (tp N (rs D) (N + 1)) cd (Tv N rs dc D) := by
  have LT := fun v b a c hv => lit_tree N rs dc D hinj hext hdc v b a c hv D (Nat.le_refl D)
  refine LitOk2.mk (fun p hp => ?_) (fun p hp j hj hne => ?_) (fun p hp i hi j' hj' => ?_)
    (fun i hi j hj => ?_) (fun i hi j hj j' hj' hne => ?_)
  · have t := mem_tp N (rs D) p (N + 1) hp
    have p2 : p.2 < N := by rw [t.2.2]; exact t.2.1
    have h := (LT (cd p.1 p.2) true p.1 p.2 (hcd p.1 p.2 t.1 p2)).pA (mB_true N (rs D) p.1 t.2.1)
    have e : Nat.beq (rs D p.1) p.2 = true := by rw [t.2.2]; exact beq_self _
    rw [e] at h
    exact h
  · have t := mem_tp N (rs D) p (N + 1) hp
    have h := (LT (cd p.1 j) false p.1 j (hcd p.1 j t.1 (mem_rng N j hj))).pA (mB_true N (rs D) p.1 t.2.1)
    have e : Nat.beq (rs D p.1) j = false := beq_ne _ _ (fun e => hne (e.symm.trans t.2.2.symm))
    rw [e] at h
    exact h
  · have t := mem_tp N (rs D) p (N + 1) hp
    have p2 : p.2 < N := by rw [t.2.2]; exact t.2.1
    have gi := pgU_get N (rs D) i hi
    have h := (LT (cd i p.2) false i p.2 (hcd i p.2 gi.1 p2)).pB gi.2 j' hj'
    have e : Nat.beq j' p.2 = false := beq_ne _ _ (fun e =>
      freeH_get N (rs D) j' (hlU_get N (rs D) j' hj').2 p.1 t.1 (mB_true N (rs D) p.1 t.2.1)
        (t.2.2.symm.trans e.symm))
    rw [e] at h
    exact h
  · have gi := pgU_get N (rs D) i hi
    have h := (LT (cd i j) true i j (hcd i j gi.1 (hlU_get N (rs D) j hj).1)).pB gi.2 j hj
    rw [beq_self j] at h
    exact h
  · have gi := pgU_get N (rs D) i hi
    have h := (LT (cd i j) false i j (hcd i j gi.1 (hlU_get N (rs D) j hj).1)).pB gi.2 j' hj'
    rw [beq_ne j' j hne] at h
    exact h

end Found.Pnp167

#print axioms Found.Pnp167.bool_cases
#print axioms Found.Pnp167.not_neg
#print axioms Found.Pnp167.br_mt0
#print axioms Found.Pnp167.tv_e1
#print axioms Found.Pnp167.tv_kc
#print axioms Found.Pnp167.tv_kcomp
#print axioms Found.Pnp167.free_D
#print axioms Found.Pnp167.litok_D
