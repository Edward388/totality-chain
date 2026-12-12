/-
  lang/SimpCup1S — SC_MAP step S4b, piece (b2a): for a fixed index i of u ∪₁ v (p = i + r + 1 pieces), the face sum
  of the coboundary splits into three ranges of faces, each rewritten by lang/SimpCup1F as a term of δu ∪₁ v or of
  u ∪₁ δv. On σ with |σ| = (i + 1) + q + (r + 1):
      Σ_(k≤p+q) (−1)^k u(F_i(∂_k σ)) v(M_i(∂_k σ))
        = Σ_(k≤i)   (−1)^k        u(∂_k F_(i+1) σ) v(M_(i+1) σ)                      (front faces, index i + 1)
        + Σ_(t<q)   (−1)^(i+1+t)  u(F_i^(q+1) σ)  v(∂_(t+1) M_i^(q+1) σ)              (inner faces of the middle)
        + Σ_(j≤r)   (−1)^(i+1+q+j) u(∂_(j+i+2) F_i σ) v(M_i σ)                        (back faces, index i)
    term, expand
  Lean 4 core plus lang/SimpCup1F; proofs by hand, no axioms.
-/
import lang.SimpCup1F

namespace SimpCup1S

open DetChain LibSum SimpCup SimpCob SimpCup1 SimpCup1F

variable {R : Type} (K : CRing R)

/-- the k-th face term of the index-i piece of u ∪₁ v. -/
def term (i q : Nat) (u v : List Nat → R) (σ : List Nat) (k : Nat) : R :=
  K.mul (sg K k) (K.mul (u (front i q (del σ k))) (v (mid i q (del σ k))))

/-- **the three ranges of faces**. -/
theorem expand (i q r : Nat) (u v : List Nat → R) (σ : List Nat) (hl : σ.length = i + 1 + q + (r + 1)) :
    sum (toSemi K) (term K i q u v σ) (rng (i + 1 + q + (r + 1)))
      = K.add (K.add
          (sum (toSemi K) (fun k => K.mul (sg K k) (K.mul (u (del (front (i + 1) q σ) k)) (v (mid (i + 1) q σ))))
            (rng (i + 1)))
          (sum (toSemi K) (fun t => K.mul (sg K (i + 1 + t))
            (K.mul (u (front i (q + 1) σ)) (v (del (mid i (q + 1) σ) (t + 1))))) (rng q)))
        (sum (toSemi K) (fun j => K.mul (sg K (i + 1 + q + j))
            (K.mul (u (del (front i q σ) ((j + 1) + (i + 1)))) (v (mid i q σ)))) (rng (r + 1))) := by
  have h2 : i + 2 ≤ σ.length := by
    rw [hl]
    exact Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right (i + 1) q) (Nat.le_add_right (i + 1 + q) r))
  have h1 : i + 1 ≤ σ.length := Nat.le_of_succ_le h2
  rw [sum_rng_add (toSemi K) _ (i + 1 + q) (r + 1), sum_rng_add (toSemi K) _ (i + 1) q]
  have eA : sum (toSemi K) (term K i q u v σ) (rng (i + 1))
      = sum (toSemi K) (fun k => K.mul (sg K k) (K.mul (u (del (front (i + 1) q σ) k)) (v (mid (i + 1) q σ))))
          (rng (i + 1)) :=
    sum_ext_lt K _ _ (i + 1) (fun k hk => by
      show K.mul (sg K k) (K.mul (u (front i q (del σ k))) (v (mid i q (del σ k)))) = _
      rw [face_lo i q k σ hk h2, mid_lo i q k σ hk])
  have eB : sum (toSemi K) (fun t => term K i q u v σ (i + 1 + t)) (rng q)
      = sum (toSemi K) (fun t => K.mul (sg K (i + 1 + t))
          (K.mul (u (front i (q + 1) σ)) (v (del (mid i (q + 1) σ) (t + 1))))) (rng q) :=
    sum_ext_lt K _ _ q (fun t ht => by
      show K.mul (sg K (i + 1 + t)) (K.mul (u (front i q (del σ (i + 1 + t)))) (v (mid i q (del σ (i + 1 + t))))) = _
      have e : i + 1 + t = t + (i + 1) := nadd_comm (i + 1) t
      rw [e, face_in_q i q t σ ht, mid_face i q t σ ht])
  have eC : sum (toSemi K) (fun j => term K i q u v σ (i + 1 + q + j)) (rng (r + 1))
      = sum (toSemi K) (fun j => K.mul (sg K (i + 1 + q + j))
          (K.mul (u (del (front i q σ) ((j + 1) + (i + 1)))) (v (mid i q σ)))) (rng (r + 1)) :=
    sum_ext_lt K _ _ (r + 1) (fun j _ => by
      show K.mul (sg K (i + 1 + q + j))
        (K.mul (u (front i q (del σ (i + 1 + q + j)))) (v (mid i q (del σ (i + 1 + q + j))))) = _
      have e : i + 1 + q + j = j + (i + q + 1) := (nadd_comm (i + 1 + q) j).trans (congrArg (fun x => j + x) (iq i q))
      rw [e, face_hi i q j σ h1, mid_hi i q j σ])
  rw [eA, eB, eC]
  rfl

end SimpCup1S

#print axioms SimpCup1S.expand
