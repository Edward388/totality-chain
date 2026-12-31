/-
  T330 piece 3483. found/Pnp3483 -- chain 3, step 18t-11h-20x(c5d-10): the value bound of the layer list term.
  glOfT S R ps kd n t L (Pnp3306) runs natrec over L and puts in front, at step j, the entry (layerT S (j + 1),
  kAtT R ps kd (j + 1), n, t). The accumulated list after j steps is a tail of the final list (nrec_grow with le_split),
  so its code is at most the result code; each entry lies in front of it, so the layer, the modulus and n, t have code
  at most W (Pnp3404 cl, cr; Pnp3445 code_head). With the layer bound vb_layerT (Pnp3479) and the modulus bound
  vb_kAtT (Pnp3481) at level j + 1 <= L <= M, VB W (glOfT S R ps kd n t L) holds when 8 <= W, 3 (6M + 2) + 2 <= W,
  24M + 98 <= W, R + 2 <= M, the slot count and all slot times are at most M and the result code is at most W
  (vb_glOfT).
    * le_split, nrec_grow, entGL, gl_eq, vb_glOfT.
  CIC dependence: none.
-/
import found.Pnp3479
import found.Pnp3481
import found.Pnp3306
namespace Found.Pnp3483
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3002 (nb)
open Found.Pnp3304 (lgTy slTy layerT)
open Found.Pnp3302 (kAtT)
open Found.Pnp3306 (glTy glOfT wk2 agree_wk2)
open Found.Pnp3404 (cl cr)

theorem le_split (a : Nat) : forall b : Nat, Nat.le a b -> Exists fun d => b = a + d
  | _, .refl => ⟨0, rfl⟩
  | _, .step h => match le_split a _ h with
    | ⟨d, e⟩ => ⟨d + 1, congrArg Nat.succ e⟩

theorem nrec_grow {A : Type} (c : A -> Nat) (z : A) (f : Nat -> A -> A) (hf : forall i y, c y <= c (f i y)) (j : Nat) :
    forall d : Nat, c (nrec z f j) <= c (nrec z f (j + d))
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (nrec_grow c z f hf j d) (hf (j + d) (nrec z f (j + d)))

variable {G : List Ty}

/-- the entry put in front at step j (the layer, its modulus and n, t). -/
def entGL (S : Tm G (.list slTy)) (R : Tm G .nat) (ps : Tm G (.list .nat)) (kd n t : Tm G .nat) :
    Tm (.list glTy :: .nat :: G) glTy :=
  .pair (layerT (ren S wk2) (.succ (.var (.s .z))))
    (.pair (kAtT (ren R wk2) (ren ps wk2) (ren kd wk2) (.succ (.var (.s .z)))) (.pair (ren n wk2) (ren t wk2)))

theorem gl_eq (S : Tm G (.list slTy)) (R : Tm G .nat) (ps : Tm G (.list .nat)) (kd n t L : Tm G .nat) :
    glOfT S R ps kd n t L = .natrec L .nil (.cons (entGL S R ps kd n t) (.var .z)) := rfl

/-- **the value bound of the layer list term.** -/
theorem vb_glOfT (W M : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W) (hP : 24 * M + 98 <= W)
    (S : Tm G (.list slTy)) (R : Tm G .nat) (ps : Tm G (.list .nat)) (kd n t L : Tm G .nat) (r : Env G)
    (hS : VB W S r) (hR : VB W R r) (hps : VB W ps r) (hkd : VB W kd r) (hn : VB W n r) (ht : VB W t r) (hL : VB W L r)
    (hLM : Nat.le (den L r) M) (hRM : Nat.le (Nat.add (den R r) 2) M) (hN : (den S r).length <= M)
    (htm : forall a, List.Mem a (den S r) -> Nat.le a.1 M)
    (hout : (cV (vc (.list glTy) (den (glOfT S R ps kd n t L) r))).length <= W) : VB W (glOfT S R ps kd n t L) r := by
  have hM : 6 * M + 2 <= W := Found.Pnp3159.le3 (6 * M + 2) W h3
  rw [gl_eq] at hout ⊢
  refine ⟨hout, hL, Nat.le_trans (Nat.le_trans (Nat.le_succ 2) (Nat.le_add_left 3 5)) h8, fun j hj => ?_⟩
  have hgrow := nrec_grow (fun acc : Ty.D (.list glTy) => (cV (vc (.list glTy) acc)).length) (den (Tm.nil (G := G) (t := glTy)) r)
    (fun i acc => den (Tm.cons (entGL S R ps kd n t) (Tm.var .z)) (Env.cons acc (Env.cons (t := .nat) i r)))
    (fun i acc => Found.Pnp3154.code_tail glTy _ acc) (j + 1)
  have ⟨d, ed⟩ := le_split (j + 1) (den L r) hj
  have cstep : (cV (vc (.list glTy) (den (Tm.cons (entGL S R ps kd n t) (Tm.var .z))
      (Env.cons (nrec (den (Tm.nil (G := G) (t := glTy)) r)
        (fun i acc => den (Tm.cons (entGL S R ps kd n t) (Tm.var .z)) (Env.cons acc (Env.cons (t := .nat) i r))) j)
        (Env.cons (t := .nat) j r))))).length <= W := by
    refine Nat.le_trans (hgrow d) ?_
    rw [← ed]; exact hout
  generalize nrec (den (Tm.nil (G := G) (t := glTy)) r)
      (fun i acc => den (Tm.cons (entGL S R ps kd n t) (Tm.var .z)) (Env.cons acc (Env.cons (t := .nat) i r))) j = acc at cstep ⊢
  have hA := agree_wk2 (a := .list glTy) (b := .nat) r acc j
  have cacc : (cV (vc (.list glTy) acc)).length <= W :=
    Nat.le_trans (Found.Pnp3154.code_tail glTy (den (entGL S R ps kd n t) (Env.cons acc (Env.cons (t := .nat) j r))) acc) cstep
  have ce : (cV (vc glTy (den (entGL S R ps kd n t) (Env.cons acc (Env.cons (t := .nat) j r))))).length <= W :=
    Nat.le_trans (Found.Pnp3445.code_head glTy _ acc) cstep
  have c1 := Nat.le_trans (cl (a := .list lgTy) (b := .prod .nat (.prod .nat .nat)) _) ce
  have c2 := Nat.le_trans (cr (a := .list lgTy) (b := .prod .nat (.prod .nat .nat)) _) ce
  have c22 := Nat.le_trans (cr (a := .nat) (b := .prod .nat .nat) _) c2
  have jM : Nat.le (j + 1) M := Nat.le_trans hj hLM
  have vj : VB W (Tm.succ (Tm.var (G := .list glTy :: .nat :: G) (.s .z))) (Env.cons acc (Env.cons (t := .nat) j r)) :=
    ⟨nb M W hM (j + 1) jM, nb M W hM j (Nat.le_trans (Nat.le_succ j) jM)⟩
  have dS : den (ren S (wk2 (a := .list glTy) (b := .nat))) (Env.cons acc (Env.cons (t := .nat) j r)) = den S r := den_ren S wk2 r _ hA
  have dR : den (ren R (wk2 (a := .list glTy) (b := .nat))) (Env.cons acc (Env.cons (t := .nat) j r)) = den R r := den_ren R wk2 r _ hA
  have vL := Found.Pnp3479.vb_layerT W M h8 hM hP (ren S wk2) (.succ (.var (.s .z))) (Env.cons acc (Env.cons (t := .nat) j r))
    (Found.Pnp3011.vb_ren W S wk2 r _ hA hS) vj jM (by rw [dS]; exact hN) (by rw [dS]; exact htm) c1
  have vK := Found.Pnp3481.vb_kAtT W M h8 h3 (ren R wk2) (ren ps wk2) (ren kd wk2) (.succ (.var (.s .z)))
    (Env.cons acc (Env.cons (t := .nat) j r))
    (Found.Pnp3011.vb_ren W R wk2 r _ hA hR) (Found.Pnp3011.vb_ren W ps wk2 r _ hA hps)
    (Found.Pnp3011.vb_ren W kd wk2 r _ hA hkd) vj (by rw [dR]; exact hRM) jM
  exact ⟨cstep, ⟨ce, vL, ⟨c2, vK, ⟨c22, Found.Pnp3011.vb_ren W n wk2 r _ hA hn, Found.Pnp3011.vb_ren W t wk2 r _ hA ht⟩⟩⟩, cacc⟩

end Found.Pnp3483

#print axioms Found.Pnp3483.le_split
#print axioms Found.Pnp3483.nrec_grow
#print axioms Found.Pnp3483.gl_eq
#print axioms Found.Pnp3483.vb_glOfT
