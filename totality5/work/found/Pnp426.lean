/-
  T330 piece 426. found/Pnp426 -- the canonical decision tree of a sequence of DNFs (route W,
  algorithmic side: the tree of the extended switching lemma of Impagliazzo, Matthews and Paturi).

  graft_path: every total assignment a consistent with rho reaches, in the grafted tree, a leaf
  tree g sigma, where sigma extends rho, is consistent with a, and fixes the path: every a'
  consistent with sigma takes the same value on T as a. The canonical tree of a sequence
  D_1, ..., D_m (seqT) is the canonical tree of D_1 (Pnp339.ct) with, at each leaf sigma, the tree of
  D_2, ..., D_m from sigma, and h sigma at the end. On each leaf region every D_i is constant
  (DetL), so if h sigma computes P wherever all D_i are constant, the sequence tree computes P
  (seq_eval).
    * Det, DetL, seqT;
    * cons_of_ext, graft_path, det_mono, ct_det, seq_eval.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp425

namespace Found.Pnp426

open Found.Pnp327 (upd upd_same)
open Found.Pnp329 (Cons cons_upd)
open Found.Pnp335 (Ext)
open Found.Pnp337 (DNF evalDNF)
open Found.Pnp339 (DT evalDT ct ct_eval)
open Found.Pnp422 (eval_t eval_f)
open Found.Pnp423 (graft ext_trans ext_upd)

theorem cons_of_ext (a : Nat -> Bool) (r s : Nat -> Option Bool) (h : Ext r s) (hc : Cons a s) : Cons a r :=
  fun w b hw => hc w b (h w b hw)

theorem graft_path (g : (Nat -> Option Bool) -> DT) (a : Nat -> Bool) :
    forall (T : DT) (rho : Nat -> Option Bool), Cons a rho ->
      Exists fun sigma => Ext rho sigma /\ Cons a sigma /\ evalDT a (graft g T rho) = evalDT a (g sigma) /\
        forall a', Cons a' sigma -> evalDT a' T = evalDT a T
  | .leaf _, rho, hc => ⟨rho, fun _ _ h => h, hc, rfl, fun _ _ => rfl⟩
  | .node v l t, rho, hc => by
    cases e : rho v with
    | some b =>
      have hab : a v = b := hc v b e
      cases b with
      | true =>
        have gr : graft g (.node v l t) rho = graft g t rho := by
          show (match rho v with
            | some true => graft g t rho
            | some false => graft g l rho
            | none => DT.node v (graft g l (upd rho v false)) (graft g t (upd rho v true))) = _
          rw [e]
        have ⟨s, h1, h2, h3, h4⟩ := graft_path g a t rho hc
        refine ⟨s, h1, h2, by rw [gr]; exact h3, fun a' hc' => ?_⟩
        have hv' : a' v = true := cons_of_ext a' rho s h1 hc' v true e
        rw [eval_t a' v l t hv', eval_t a v l t hab]
        exact h4 a' hc'
      | false =>
        have gr : graft g (.node v l t) rho = graft g l rho := by
          show (match rho v with
            | some true => graft g t rho
            | some false => graft g l rho
            | none => DT.node v (graft g l (upd rho v false)) (graft g t (upd rho v true))) = _
          rw [e]
        have ⟨s, h1, h2, h3, h4⟩ := graft_path g a l rho hc
        refine ⟨s, h1, h2, by rw [gr]; exact h3, fun a' hc' => ?_⟩
        have hv' : a' v = false := cons_of_ext a' rho s h1 hc' v false e
        rw [eval_f a' v l t hv', eval_f a v l t hab]
        exact h4 a' hc'
    | none =>
      have gr : graft g (.node v l t) rho = .node v (graft g l (upd rho v false)) (graft g t (upd rho v true)) := by
        show (match rho v with
          | some true => graft g t rho
          | some false => graft g l rho
          | none => DT.node v (graft g l (upd rho v false)) (graft g t (upd rho v true))) = _
        rw [e]
      cases ha : a v with
      | true =>
        have ⟨s, h1, h2, h3, h4⟩ := graft_path g a t (upd rho v true) (cons_upd a rho v true hc ha)
        refine ⟨s, ext_trans _ _ _ (ext_upd rho v true e) h1, h2, ?_, fun a' hc' => ?_⟩
        · rw [gr, eval_t a v _ _ ha]
          exact h3
        · have hv' : a' v = true := hc' v true (h1 v true (upd_same rho v true))
          rw [eval_t a' v l t hv', eval_t a v l t ha]
          exact h4 a' hc'
      | false =>
        have ⟨s, h1, h2, h3, h4⟩ := graft_path g a l (upd rho v false) (cons_upd a rho v false hc ha)
        refine ⟨s, ext_trans _ _ _ (ext_upd rho v false e) h1, h2, ?_, fun a' hc' => ?_⟩
        · rw [gr, eval_f a v _ _ ha]
          exact h3
        · have hv' : a' v = false := hc' v false (h1 v false (upd_same rho v false))
          rw [eval_f a' v l t hv', eval_f a v l t ha]
          exact h4 a' hc'

/-- D is constant on the assignments consistent with sigma. -/
def Det (D : DNF) (sigma : Nat -> Option Bool) : Prop :=
  forall a a', Cons a sigma -> Cons a' sigma -> evalDNF a D = evalDNF a' D

def DetL : List DNF -> (Nat -> Option Bool) -> Prop
  | [], _ => True
  | D :: Ds, sigma => Det D sigma /\ DetL Ds sigma

/-- The canonical tree of a sequence of DNFs, ending with h. -/
def seqT (h : (Nat -> Option Bool) -> DT) : List DNF -> (Nat -> Option Bool) -> DT
  | [], rho => h rho
  | D :: Ds, rho => graft (seqT h Ds) (ct D rho) rho

theorem det_mono (D : DNF) (s u : Nat -> Option Bool) (he : Ext s u) (h : Det D s) : Det D u :=
  fun a a' hc hc' => h a a' (cons_of_ext a s u he hc) (cons_of_ext a' s u he hc')

/-- On a leaf region of the canonical tree of D, D is constant. -/
theorem ct_det (D : DNF) (rho s : Nat -> Option Bool) (a : Nat -> Bool) (he : Ext rho s)
    (hs : forall a', Cons a' s -> evalDT a' (ct D rho) = evalDT a (ct D rho)) : Det D s :=
  fun a1 a2 h1 h2 =>
    ((ct_eval a1 D rho (cons_of_ext a1 rho s he h1)).symm.trans (hs a1 h1)).trans
      ((hs a2 h2).symm.trans (ct_eval a2 D rho (cons_of_ext a2 rho s he h2)))

/-- The sequence tree computes P when h does wherever every D_i is constant. -/
theorem seq_eval (P : (Nat -> Bool) -> Bool) (h : (Nat -> Option Bool) -> DT) :
    forall (Ds : List DNF) (rho : Nat -> Option Bool),
      (forall sigma, Ext rho sigma -> DetL Ds sigma -> forall a, Cons a sigma -> evalDT a (h sigma) = P a) ->
      forall a, Cons a rho -> evalDT a (seqT h Ds rho) = P a
  | [], rho, H, a, hc => H rho (fun _ _ x => x) True.intro a hc
  | D :: Ds, rho, H, a, hc => by
    have ⟨s, h1, h2, h3, h4⟩ := graft_path (seqT h Ds) a (ct D rho) rho hc
    show evalDT a (graft (seqT h Ds) (ct D rho) rho) = P a
    rw [h3]
    refine seq_eval P h Ds s (fun u hu hd b hb => H u (ext_trans _ _ _ h1 hu) ⟨?_, hd⟩ b hb) a h2
    exact det_mono D s u hu (ct_det D rho s a h1 h4)

end Found.Pnp426

#print axioms Found.Pnp426.cons_of_ext
#print axioms Found.Pnp426.graft_path
#print axioms Found.Pnp426.det_mono
#print axioms Found.Pnp426.ct_det
#print axioms Found.Pnp426.seq_eval
