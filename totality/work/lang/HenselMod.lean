/-
  lang/HenselMod — Hensel's lemma modulo an extra element H (P2d-0.b): in a commutative ring R, roots modulo the
  ideal (m^k, H). With R = ZPRing.polyR (ℤ[y] with equality) and H the polynomial of a tower level this lifts
  roots in ℤ_ℓ[y]/(H) without a quotient type.
    henselStepM     p(a) = m^(k+1) c + H s, p'(a) u = 1 + m d + H t  ⇒  a' = a − p(a) u has
                    p(a') = m^(k+2) c' + H s' and a' − a = m^(k+1) e + H f
    deriv_stepM     p'(a') u = 1 + m d' + H t' after a step a' − a = m e + H f
    henselM         the Newton sequence (HenselPoly.henselSeq) modulo (m^(k+1), H)
  Lean 4 core plus lang/HenselPoly; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselPoly

namespace HenselMod

open DetChain LibRing LibPoly HenselPoly

variable {R : Type} (K : CRing R)

/-- one Newton step modulo (m^(k+2), H). -/
theorem henselStepM (p : List R) (H m a u c s d t : R) (k : Nat)
    (hp : ev K p a = K.add (K.mul (pw K m (k + 1)) c) (K.mul H s))
    (hu : K.mul (ev K (derivP K p) a) u = K.add K.one (K.add (K.mul m d) (K.mul H t))) :
    (Exists fun c' : R => Exists fun s' : R =>
      ev K p (sub K a (K.mul (ev K p a) u)) = K.add (K.mul (pw K m (k + 2)) c') (K.mul H s')) ∧
    sub K (sub K a (K.mul (ev K p a) u)) a
      = K.add (K.mul (pw K m (k + 1)) (K.neg (K.mul c u))) (K.mul H (K.neg (K.mul s u))) := by
  have hq : ev K (dq K a p) a = ev K (derivP K p) a := dq_at K a p
  have t1 := taylor1 K (sub K a (K.mul (ev K p a) u)) a p
  have t2 := taylor1 K (sub K a (K.mul (ev K p a) u)) a (dq K a p)
  have hm2 : pw K m (k + 2) = K.mul (pw K m (k + 1)) m := rfl
  have hk : pw K m (k + 1) = K.mul (pw K m k) m := rfl
  constructor
  · refine ⟨K.add (K.neg (K.mul c d)) (K.mul (pw K m k) (K.mul (K.mul c (K.mul c (K.mul u u)))
        (ev K (dq K a (dq K a p)) (sub K a (K.mul (ev K p a) u))))),
      K.add (K.neg (K.mul s (K.mul m d))) (K.add (K.neg (K.mul (pw K m (k + 1)) (K.mul c t)))
        (K.add (K.neg (K.mul H (K.mul s t)))
          (K.mul (K.add (K.mul (K.add K.one K.one) (K.mul (pw K m (k + 1)) (K.mul c s))) (K.mul H (K.mul s s)))
            (K.mul (K.mul u u) (ev K (dq K a (dq K a p)) (sub K a (K.mul (ev K p a) u))))))), ?_⟩
    rw [t1, t2, hq, hp, hm2]
    have hu' := hu
    generalize ev K (derivP K p) a = D at hu'
    generalize ev K (dq K a (dq K a p))
      (sub K a (K.mul (K.add (K.mul (pw K m (k + 1)) c) (K.mul H s)) u)) = Q
    rw [hk]
    generalize pw K m k = P
    calc _ = K.add (K.add (K.mul (K.mul P m) c) (K.mul H s))
            (K.add (K.neg (K.mul (K.add (K.mul (K.mul P m) c) (K.mul H s)) (K.mul D u)))
              (K.mul (K.mul (K.add (K.mul (K.mul P m) c) (K.mul H s)) (K.add (K.mul (K.mul P m) c) (K.mul H s)))
                (K.mul (K.mul u u) Q))) := by lib_ring
      _ = _ := by rw [hu']; lib_ring
  · rw [hp]; lib_ring

/-- the same u still inverts p' modulo (m, H) after a step a' − a = m e + H f. -/
theorem deriv_stepM (p : List R) (H m a a' u d t e f : R)
    (hu : K.mul (ev K (derivP K p) a) u = K.add K.one (K.add (K.mul m d) (K.mul H t)))
    (he : sub K a' a = K.add (K.mul m e) (K.mul H f)) :
    K.mul (ev K (derivP K p) a') u = K.add K.one (K.add
      (K.mul m (K.add d (K.mul e (K.mul (ev K (dq K a (derivP K p)) a') u))))
      (K.mul H (K.add t (K.mul f (K.mul (ev K (dq K a (derivP K p)) a') u))))) := by
  rw [taylor1 K a' a (derivP K p), he]
  generalize ev K (dq K a (derivP K p)) a' = W
  calc _ = K.add (K.mul (ev K (derivP K p) a) u) (K.mul (K.add (K.mul m e) (K.mul H f)) (K.mul W u)) := by lib_ring
    _ = _ := by rw [hu]; lib_ring

/-- **Hensel's lemma modulo H**: from p(a_0) ∈ (m, H) and p'(a_0) u ∈ 1 + (m, H), the Newton sequence has
  p(a_k) ∈ (m^(k+1), H), p'(a_k) u ∈ 1 + (m, H), and a_(k+1) − a_k ∈ (m^(k+1), H). -/
theorem henselM (p : List R) (H m u a0 c0 s0 d0 t0 : R) (h0 : ev K p a0 = K.add (K.mul m c0) (K.mul H s0))
    (hu0 : K.mul (ev K (derivP K p) a0) u = K.add K.one (K.add (K.mul m d0) (K.mul H t0))) : ∀ k : Nat,
    (Exists fun c : R => Exists fun s : R =>
      ev K p (henselSeq K p u a0 k) = K.add (K.mul (pw K m (k + 1)) c) (K.mul H s)) ∧
    (Exists fun d : R => Exists fun t : R =>
      K.mul (ev K (derivP K p) (henselSeq K p u a0 k)) u = K.add K.one (K.add (K.mul m d) (K.mul H t))) ∧
    (Exists fun e : R => Exists fun f : R =>
      sub K (henselSeq K p u a0 (k + 1)) (henselSeq K p u a0 k) = K.add (K.mul (pw K m (k + 1)) e) (K.mul H f))
  | 0 => by
    have hc : ev K p a0 = K.add (K.mul (pw K m (0 + 1)) c0) (K.mul H s0) := by
      rw [h0]; show _ = K.add (K.mul (K.mul K.one m) c0) (K.mul H s0); lib_ring
    exact ⟨⟨c0, s0, hc⟩, ⟨d0, t0, hu0⟩, ⟨_, _, (henselStepM K p H m a0 u c0 s0 d0 t0 0 hc hu0).2⟩⟩
  | k + 1 => by
    match henselM p H m u a0 c0 s0 d0 t0 h0 hu0 k with
    | ⟨⟨c, s, hc⟩, ⟨d, t, hd⟩, _⟩ =>
      have st := henselStepM K p H m (henselSeq K p u a0 k) u c s d t k hc hd
      match st.1 with
      | ⟨c', s', hc'⟩ =>
        have he : sub K (henselSeq K p u a0 (k + 1)) (henselSeq K p u a0 k)
            = K.add (K.mul m (K.mul (pw K m k) (K.neg (K.mul c u)))) (K.mul H (K.neg (K.mul s u))) := by
          rw [show henselSeq K p u a0 (k + 1)
              = sub K (henselSeq K p u a0 k) (K.mul (ev K p (henselSeq K p u a0 k)) u) from rfl, st.2]
          show K.add (K.mul (K.mul (pw K m k) m) (K.neg (K.mul c u))) (K.mul H (K.neg (K.mul s u))) = _
          lib_ring
        have hd' := deriv_stepM K p H m (henselSeq K p u a0 k) (henselSeq K p u a0 (k + 1)) u d t _ _ hd he
        exact ⟨⟨c', s', hc'⟩, ⟨_, _, hd'⟩,
          ⟨_, _, (henselStepM K p H m (henselSeq K p u a0 (k + 1)) u c' s' _ _ (k + 1) hc' hd').2⟩⟩

end HenselMod

#print axioms HenselMod.henselStepM
#print axioms HenselMod.deriv_stepM
#print axioms HenselMod.henselM
