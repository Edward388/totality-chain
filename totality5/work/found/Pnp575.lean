/-
  T330 piece 575. found/Pnp575 -- the rounds on one DNF stop with the DNF small (route W,
  algorithmic side: Pnp572.procQ computes what its continuation computes, and on every region that
  reaches the continuation the canonical tree of D has height at most k).

  If the variables of D are below n and the fuel is at least the number of free variables below n,
  then for every assignment a consistent with rho, procQ k D cont fuel rho evaluates at a to what
  cont evaluates at a on a region sigma that extends rho, is consistent with a and on which D is
  small (procQ_eval). Each round queries a free variable below n (the root of the canonical tree),
  so the measure Pnp574.nfree drops by one; with no fuel left, nfree is 0 and the canonical tree is
  a leaf.
    * full_node, root_free, ct_low, procQ_eval.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp574

namespace Found.Pnp575

open Found.Pnp327 (upd)
open Found.Pnp329 (Cons cons_upd)
open Found.Pnp335 (Ext ext_refl)
open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT evalDT vs ct ct_eval)
open Found.Pnp343 (ct_good)
open Found.Pnp364 (fsts)
open Found.Pnp391 (ct_in)
open Found.Pnp422 (ht eval_t eval_f)
open Found.Pnp423 (graft ext_trans ext_upd)
open Found.Pnp426 (graft_path)
open Found.Pnp551 (Small short_small)
open Found.Pnp571 (lpath)
open Found.Pnp572 (full procQ)
open Found.Pnp573 (upd_self)
open Found.Pnp574 (nfree nfree_lt nfree_zero)

theorem full_node (v : Nat) (l r : DT) : Exists fun X : DT => full (fsts (lpath (.node v l r))) = .node v X X := by
  cases hb : Nat.ble (ht r) (ht l) with
  | true =>
    refine ⟨full (fsts (lpath l)), ?_⟩
    show full (fsts (match Nat.ble (ht r) (ht l) with
      | true => (v, false) :: lpath l
      | false => (v, true) :: lpath r)) = _
    rw [hb]
    rfl
  | false =>
    refine ⟨full (fsts (lpath r)), ?_⟩
    show full (fsts (match Nat.ble (ht r) (ht l) with
      | true => (v, false) :: lpath l
      | false => (v, true) :: lpath r)) = _
    rw [hb]
    rfl

/-- The root of the canonical tree is a free variable below n. -/
theorem root_free (D : DNF) (n : Nat) (hD : forall t, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (rho : Nat -> Option Bool) (v : Nat) (l r : DT) (e : ct D rho = .node v l r) : rho v = none /\ v < n := by
  have hg := ct_good D rho
  have hp := ct_in (fun u => u < n) D hD rho
  rw [e] at hg hp
  have hf : Found.Pnp341.Follows [(v, false)] (.node v l r) l := ⟨rfl, rfl⟩
  exact ⟨(hg [(v, false)] l hf).1, hp [(v, false)] l hf (v, false) (List.Mem.head _)⟩

/-- With every variable below n fixed, the canonical tree is a leaf. -/
theorem ct_low (D : DNF) (n k : Nat) (hD : forall t, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (rho : Nat -> Option Bool) (h0 : nfree rho n = 0) : ht (ct D rho) <= k := by
  cases e : ct D rho with
  | leaf _ => exact Nat.zero_le k
  | node v l r =>
    have hr := root_free D n hD rho v l r e
    exact False.elim (nfree_zero rho n h0 v hr.2 hr.1)

theorem procQ_eval (P : (Nat -> Bool) -> Bool) (k : Nat) (D : DNF) (n : Nat)
    (hD : forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) (cont : (Nat -> Option Bool) -> DT) :
    forall (f : Nat) (rho : Nat -> Option Bool), nfree rho n <= f ->
      (forall sigma, Ext rho sigma -> Small k D sigma -> forall a, Cons a sigma -> evalDT a (cont sigma) = P a) ->
      forall a, Cons a rho -> evalDT a (procQ k D cont f rho) = P a
  | 0, rho, hf, H, a, hc => by
    have h0 : nfree rho n = 0 := Nat.le_antisymm hf (Nat.zero_le _)
    exact H rho (ext_refl rho) ⟨ct D rho, ct_low D n k hD rho h0, fun a' ha' => (ct_eval a' D rho ha').symm⟩ a hc
  | f + 1, rho, hf, H, a, hc => by
    show evalDT a (Found.Pnp551.stepK (Nat.ble (ht (ct D rho)) k) (cont rho)
      (graft (fun r => procQ k D cont f r) (full (fsts (lpath (ct D rho)))) rho)) = P a
    cases hb : Nat.ble (ht (ct D rho)) k with
    | true => exact H rho (ext_refl rho) (short_small k D rho hb) a hc
    | false =>
      show evalDT a (graft (fun r => procQ k D cont f r) (full (fsts (lpath (ct D rho)))) rho) = P a
      cases e : ct D rho with
      | leaf _ =>
        rw [e] at hb
        exact Bool.noConfusion hb
      | node v l r =>
        obtain ⟨hv, hvn⟩ := root_free D n hD rho v l r e
        obtain ⟨X, hX⟩ := full_node v l r
        rw [hX]
        have gr : graft (fun r => procQ k D cont f r) (.node v X X) rho =
            .node v (graft (fun r => procQ k D cont f r) X (upd rho v false))
              (graft (fun r => procQ k D cont f r) X (upd rho v true)) := by
          show (match rho v with
            | some true => graft (fun r => procQ k D cont f r) X rho
            | some false => graft (fun r => procQ k D cont f r) X rho
            | none => DT.node v (graft (fun r => procQ k D cont f r) X (upd rho v false))
                (graft (fun r => procQ k D cont f r) X (upd rho v true))) = _
          rw [hv]
        rw [gr]
        have step : forall b : Bool, a v = b ->
            evalDT a (graft (fun r => procQ k D cont f r) X (upd rho v b)) = P a := by
          intro b hab
          have hc1 : Cons a (upd rho v b) := cons_upd a rho v b hc hab
          obtain ⟨sigma, h1, h2, h3, _⟩ := graft_path (fun r => procQ k D cont f r) a X (upd rho v b) hc1
          rw [h3]
          have he : Ext rho sigma := ext_trans _ _ _ (ext_upd rho v b hv) h1
          have hs : sigma v = some b := h1 v b (upd_self rho v b)
          have hlt := nfree_lt rho sigma he v b hv hs n hvn
          have hf' : nfree sigma n <= f := Nat.le_of_succ_le_succ (Nat.le_trans hlt hf)
          exact procQ_eval P k D n hD cont f sigma hf'
            (fun u hu hsm a' ha' => H u (ext_trans _ _ _ he hu) hsm a' ha') a h2
        cases hav : a v with
        | true =>
          rw [eval_t a v _ _ hav]
          exact step true hav
        | false =>
          rw [eval_f a v _ _ hav]
          exact step false hav

end Found.Pnp575

#print axioms Found.Pnp575.full_node
#print axioms Found.Pnp575.root_free
#print axioms Found.Pnp575.ct_low
#print axioms Found.Pnp575.procQ_eval
