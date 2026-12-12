/-
  lang/ConjRootSeq — the conjugate numerators give a compatible root sequence (LGL P2d-0, T4, Tr23f-3g, K7c,
  MG9c-8a). In a ring R with ℓ not a zero divisor and integrally closed at ℓ, take a division function dv with
      z = ℓ a  ⇒  z = ℓ · dv(z)
  (in ℤ[y]/(G), G monic, coefficientwise division of the reduced representative), so that dividing by ℓ^k is a
  function dvk k with no choice (dvk_spec). For numerators z_N of a conjugate over d = u ℓ^k with
      Q(z_N; u ℓ^k) = (ℓ^k)^n ℓ^N E_N,    z_(N+1) = z_N + ℓ^(k+N) e_N,    u′_N u = 1 + ℓ^N t_N
  (lang/HqMap.rel_transfer at the layer root sequence, lang/ConjSeq.ev_cong, lang/ValSplit.unit_mod), the elements
  x_N = u′_N · dvk k (z_N) satisfy
      Q(x_N; 1) ≡ 0 (mod ℓ^N),    x_(N+1) ≡ x_N (mod ℓ^N)                                         (conj_root_seq)
  which is the shape of AlgClos.RootSeq. The inverses of u are compatible (uinv_compat).
    dvk_spec, uinv_compat, conj_root_seq
  Lean 4 core plus lang/ConjRoot, lang/ConjSeq; proofs by hand (lib_ring), no axioms.
-/
import lang.ConjRoot
import lang.ConjSeq

namespace ConjRootSeq

open DetChain LibRing HomVal SatIC

section
variable {R : Type} (K : CRing R)

/-- dividing k times by ℓ with a division function. -/
def dvk (dv : R → R) : Nat → R → R
  | 0, z => z
  | k + 1, z => dvk dv k (dv z)

/-- **the k-fold division recovers the quotient by ℓ^k.** -/
theorem dvk_spec (l : R) (hnzd : ∀ x, K.mul l x = K.zero → x = K.zero) (dv : R → R)
    (hdv : ∀ z a : R, z = K.mul l a → z = K.mul l (dv z)) :
    ∀ (k : Nat) (z w : R), z = K.mul (pw K l k) w → dvk dv k z = w
  | 0, z, w, h => by
    show z = w
    rw [h]
    show K.mul K.one w = w
    lib_ring
  | k + 1, z, w, h => by
    have h1 : z = K.mul l (K.mul (pw K l k) w) := by
      rw [h]
      show K.mul (K.mul (pw K l k) l) w = K.mul l (K.mul (pw K l k) w)
      lib_ring
    have h2 := hdv z _ h1
    have h3 : dv z = K.mul (pw K l k) w := by
      apply cancel_eq K l hnzd 1
      have e1 : K.mul (pw K l 1) (dv z) = K.mul l (dv z) := by
        show K.mul (K.mul K.one l) (dv z) = K.mul l (dv z)
        lib_ring
      have e2 : K.mul (pw K l 1) (K.mul (pw K l k) w) = K.mul l (K.mul (pw K l k) w) := by
        show K.mul (K.mul K.one l) (K.mul (pw K l k) w) = K.mul l (K.mul (pw K l k) w)
        lib_ring
      rw [e1, e2, ← h2]
      exact h1
    exact dvk_spec l hnzd dv hdv k (dv z) w h3

/-- **inverses of u modulo ℓ^(N+1) and ℓ^N agree modulo ℓ^N.** -/
theorem uinv_compat (l u a b t1 t0 : R) (N : Nat)
    (ha : K.mul a u = K.add K.one (K.mul (pw K l (N + 1)) t1))
    (hb : K.mul b u = K.add K.one (K.mul (pw K l N) t0)) :
    a = K.add b (K.mul (pw K l N) (K.add (K.mul (K.mul b l) t1) (K.neg (K.mul a t0)))) := by
  have ha' : K.mul a u = K.add K.one (K.mul (K.mul (pw K l N) l) t1) := ha
  have e : K.add b (K.mul (pw K l N) (K.add (K.mul (K.mul b l) t1) (K.neg (K.mul a t0))))
      = K.add (K.mul b (K.add K.one (K.mul (K.mul (pw K l N) l) t1)))
          (K.neg (K.mul a (K.add (K.add K.one (K.mul (pw K l N) t0)) (K.neg K.one)))) := by
    lib_ring
  rw [← ha', ← hb] at e
  rw [e]
  lib_ring

/-- **the conjugate numerators give a compatible sequence of roots modulo ℓ^N.** -/
theorem conj_root_seq (l : R) (hnzd : ∀ x, K.mul l x = K.zero → x = K.zero)
    (IC : ∀ (z c c0 : R) (cs : List R), hq K z l 0 (c0 :: cs) K.one = K.mul (pw K l (cs.length + 1)) c →
      Exists fun a : R => z = K.mul l a)
    (dv : R → R) (hdv : ∀ z a : R, z = K.mul l a → z = K.mul l (dv z))
    (k : Nat) (u c0 : R) (cs : List R) (z u' : Nat → R)
    (hz : ∀ N, Exists fun E : R => hq K (z N) (K.mul u (pw K l k)) 0 (c0 :: cs) K.one
      = K.mul (pw K (pw K l k) (cs.length + 1)) (K.mul (pw K l N) E))
    (hzs : ∀ N, Exists fun e : R => z (N + 1) = K.add (z N) (K.mul (pw K l (k + N)) e))
    (hu : ∀ N, Exists fun t : R => K.mul (u' N) u = K.add K.one (K.mul (pw K l N) t)) :
    ∀ N, (Exists fun F : R => hq K (K.mul (u' N) (dvk dv k (z N))) K.one 0 (c0 :: cs) K.one = K.mul (pw K l N) F) ∧
      (Exists fun e : R => K.mul (u' (N + 1)) (dvk dv k (z (N + 1)))
        = K.add (K.mul (u' N) (dvk dv k (z N))) (K.mul (pw K l N) e)) := by
  -- the quotient by ℓ^k at every precision
  have hq0 : ∀ N, z N = K.mul (pw K l k) (dvk dv k (z N)) ∧
      Exists fun F : R => hq K (K.mul (u' N) (dvk dv k (z N))) K.one 0 (c0 :: cs) K.one = K.mul (pw K l N) F := by
    intro N
    obtain ⟨E, hE⟩ := hz N
    obtain ⟨t, ht⟩ := hu N
    obtain ⟨w, F, hw, hF⟩ := ConjRoot.conj_root K l hnzd IC k N u (u' N) t (z N) E c0 cs hE ht
    have hd : dvk dv k (z N) = w := dvk_spec K l hnzd dv hdv k (z N) w hw
    rw [hd]
    exact ⟨hw, F, hF⟩
  intro N
  refine ⟨(hq0 N).2, ?_⟩
  obtain ⟨e, he⟩ := hzs N
  have hW : dvk dv k (z (N + 1)) = K.add (dvk dv k (z N)) (K.mul (pw K l N) e) :=
    ConjSeq.w_compat K l hnzd k N _ _ (z N) (z (N + 1)) e (hq0 N).1 (hq0 (N + 1)).1 he
  obtain ⟨t1, ht1⟩ := hu (N + 1)
  obtain ⟨t0, ht0⟩ := hu N
  have hU := uinv_compat K l u (u' (N + 1)) (u' N) t1 t0 N ht1 ht0
  rw [hW, hU, ConjSeq.mul_cong]
  exact ⟨_, rfl⟩

end

end ConjRootSeq

#print axioms ConjRootSeq.dvk_spec
#print axioms ConjRootSeq.uinv_compat
#print axioms ConjRootSeq.conj_root_seq
