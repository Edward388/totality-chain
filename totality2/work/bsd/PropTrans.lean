/-
  bsd/PropTrans.lean — BSD goal T39F-E1c-4 (proportionality is transitive through a nonzero vector): in a
  commutative ring, if v ∼ w and w ∼ u (vᵢwⱼ = vⱼwᵢ, wᵢuⱼ = wⱼuᵢ), then w_k(vᵢuⱼ) = w_k(vⱼuᵢ) for every k;
  in K = ℚ[t]/(g) (bsd/KDom) a nonzero w_k cancels, so v ∼ u.
    trans_g, sub_g, eq_g   the identity over any commutative ring
    cancel_K     w ≠ 0, w x = w y ⇒ x = y in K
    trans_K      the statement in K
    nthD_K, prop_trans   the same for PropK of stmt/bsdf/Sha
  Lean 4 core plus bsd/KDom. Proofs by hand.
-/
import bsd.KDom

namespace PropTrans
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KDom

/-- **The transitivity identity over any commutative ring.** -/
theorem trans_g {R : Type} (K : CRing R) (vi vj vk wi wj wk ui uj : R)
    (h1 : K.mul vi wk = K.mul vk wi) (h2 : K.mul vj wk = K.mul vk wj) (h3 : K.mul wi uj = K.mul wj ui) :
    K.mul wk (K.mul vi uj) = K.mul wk (K.mul vj ui) := by
  calc K.mul wk (K.mul vi uj)
      = K.mul (K.mul vi wk) uj := by lib_ring
    _ = K.mul (K.mul vk wi) uj := by rw [h1]
    _ = K.mul vk (K.mul wi uj) := by lib_ring
    _ = K.mul vk (K.mul wj ui) := by rw [h3]
    _ = K.mul (K.mul vk wj) ui := by lib_ring
    _ = K.mul (K.mul vj wk) ui := by rw [h2]
    _ = K.mul wk (K.mul vj ui) := by lib_ring

theorem sub_g {R : Type} (K : CRing R) (w x y : R) (h : K.mul w x = K.mul w y) :
    K.mul w (K.add x (K.neg y)) = K.zero := by
  calc K.mul w (K.add x (K.neg y))
      = K.add (K.mul w x) (K.neg (K.mul w y)) := by lib_ring
    _ = K.add (K.mul w y) (K.neg (K.mul w y)) := by rw [h]
    _ = K.zero := by lib_ring

theorem eq_g {R : Type} (K : CRing R) (x y : R) (h : K.add x (K.neg y) = K.zero) : x = y := by
  calc x = K.add (K.add x (K.neg y)) y := by lib_ring
    _ = K.add K.zero y := by rw [h]
    _ = y := by lib_ring

/-- **Cancelling a nonzero factor in K.** -/
theorem cancel_K (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g) (w x y : Kt g)
    (hw : w.1 ≠ []) (h : (kRing g n hg hg1).mul w x = (kRing g n hg hg1).mul w y) : x = y := by
  have hz := sub_g (kRing g n hg hg1) w x y h
  cases dom g n hg hg1 hnf w _ hz with
  | inl e => exact (hw e).elim
  | inr e => exact eq_g (kRing g n hg hg1) x y (Subtype.ext e)

/-- **v ∼ w, w ∼ u, w_k ≠ 0 ⇒ v ∼ u in K.** -/
theorem trans_K (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g)
    (v w u : Nat → Kt g) (k : Nat) (hk : (w k).1 ≠ [])
    (hvw : ∀ i j, (kRing g n hg hg1).mul (v i) (w j) = (kRing g n hg hg1).mul (v j) (w i))
    (hwu : ∀ i j, (kRing g n hg hg1).mul (w i) (u j) = (kRing g n hg hg1).mul (w j) (u i)) :
    ∀ i j, (kRing g n hg hg1).mul (v i) (u j) = (kRing g n hg hg1).mul (v j) (u i) := by
  intro i j
  exact cancel_K g n hg hg1 hnf (w k) _ _ hk
    (trans_g (kRing g n hg hg1) (v i) (v j) (v k) (w i) (w j) (w k) (u i) (u j) (hvw i k) (hvw j k) (hwu i j))

theorem nthD_K (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) :
    ∀ (v : List QP), (∀ a, a ∈ v → KElt g a) → ∀ i, KElt g (nthD v i [])
  | [], _, _ => nil_K g n hg hg1
  | a :: _, h, 0 => h a (List.Mem.head _)
  | _ :: v, h, i + 1 => nthD_K g n hg hg1 v (fun b hb => h b (List.Mem.tail _ hb)) i

/-- **PropK is transitive through a vector with a nonzero entry** (canonical entries). -/
theorem prop_trans (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g)
    (v w u : List QP) (hv : ∀ a, a ∈ v → KElt g a) (hw : ∀ a, a ∈ w → KElt g a) (hu : ∀ a, a ∈ u → KElt g a)
    (k : Nat) (hk : nthD w k [] ≠ []) (hvw : PropK g v w) (hwu : PropK g w u) : PropK g v u := by
  intro i j
  have r := trans_K g n hg hg1 hnf
    (fun i => ⟨nthD v i [], nthD_K g n hg hg1 v hv i⟩) (fun i => ⟨nthD w i [], nthD_K g n hg hg1 w hw i⟩)
    (fun i => ⟨nthD u i [], nthD_K g n hg hg1 u hu i⟩) k hk
    (fun i j => Subtype.ext (hvw i j)) (fun i j => Subtype.ext (hwu i j)) i j
  exact congrArg Subtype.val r

end PropTrans

#print axioms PropTrans.trans_g
#print axioms PropTrans.sub_g
#print axioms PropTrans.eq_g
#print axioms PropTrans.cancel_K
#print axioms PropTrans.trans_K
#print axioms PropTrans.nthD_K
#print axioms PropTrans.prop_trans
