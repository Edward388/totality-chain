/-
  lang/SimpCup1P — SC_MAP step S4b, piece (b2b-3): the expansion of lang/SimpCup1S applied to every piece i < p of
  u ∪₁ v, written without the length r = p − i − 1. With F_n = front n q σ, M_n = mid n q σ and
      Fr(n)  = Σ_(k<n)   (−1)^k u(∂_k F_n) v(M_n)          (front faces of F_n)
      T(n)   = Σ_(k<p+2) (−1)^k u(∂_k F_n) v(M_n)          (= δu(F_n) v(M_n))
      e0(n)  = (−1)^n u(∂_n F_n) v(M_n),   e1(n) = (−1)^(n+1) u(∂_(n+1) F_n) v(M_n),
  for i < p and |σ| = p + q + 1:
      Σ_(k<p+q+1) term_i(k) + (−1)^(q+1) (Fr(i) + e0(i) + e1(i))
        = Fr(i+1) + B(i) + (−1)^(q+1) T(i),
  where B(i) is the middle range of SimpCup1S.expand (the inner faces of δv).
    fr, tt, e0, e1, bb, exists_r, sg_back, t_split, piece
  Lean 4 core plus lang/SimpCup1D and lib/Semi (lib_nat); proofs by hand (lib_ring), no axioms.
-/
import lang.SimpCup1D
import lib.Semi

namespace SimpCup1P

open DetChain LibSum SimpCup SimpCob SimpCup1 SimpCup1S

variable {R : Type} (K : CRing R)

/-- the front faces of F_n. -/
def fr (q : Nat) (u v : List Nat → R) (σ : List Nat) (n : Nat) : R :=
  sum (toSemi K) (fun k => K.mul (sg K k) (K.mul (u (del (front n q σ) k)) (v (mid n q σ)))) (rng n)

/-- all faces of F_n: δu(F_n) v(M_n). -/
def tt (p q : Nat) (u v : List Nat → R) (σ : List Nat) (n : Nat) : R :=
  sum (toSemi K) (fun k => K.mul (sg K k) (K.mul (u (del (front n q σ) k)) (v (mid n q σ)))) (rng (p + 2))

/-- the face n of F_n. -/
def e0 (q : Nat) (u v : List Nat → R) (σ : List Nat) (n : Nat) : R :=
  K.mul (sg K n) (K.mul (u (del (front n q σ) n)) (v (mid n q σ)))

/-- the face n + 1 of F_n. -/
def e1 (q : Nat) (u v : List Nat → R) (σ : List Nat) (n : Nat) : R :=
  K.mul (sg K (n + 1)) (K.mul (u (del (front n q σ) (n + 1))) (v (mid n q σ)))

/-- the inner faces of the middle piece (the δv part). -/
def bb (q : Nat) (u v : List Nat → R) (σ : List Nat) (i : Nat) : R :=
  sum (toSemi K) (fun t => K.mul (sg K (i + 1 + t))
    (K.mul (u (front i (q + 1) σ)) (v (del (mid i (q + 1) σ) (t + 1))))) (rng q)

/-- i < p gives p = (i + 1) + r. -/
theorem exists_r {i p : Nat} (h : i < p) : ∃ r, p = i + 1 + r :=
  Nat.le.rec (motive := fun m _ => ∃ r, m = i + 1 + r) ⟨0, rfl⟩
    (fun _ ih => match ih with
      | ⟨r, e⟩ => ⟨r + 1, congrArg Nat.succ e⟩) h

/-- the sign of a back face. -/
theorem sg_back (i q j : Nat) : sg K (i + 1 + q + j) = K.mul (sg K (q + 1)) (sg K (i + 1 + 1 + j)) := by
  rw [← sg_add K (q + 1) (i + 1 + 1 + j)]
  have e : q + 1 + (i + 1 + 1 + j) = (i + 1 + q + j) + 1 + 1 := by lib_nat
  rw [e]
  show _ = K.neg (K.neg _)
  lib_ring

/-- T(i) = Fr(i) + e0(i) + e1(i) + back faces. -/
theorem t_split (i r q : Nat) (u v : List Nat → R) (σ : List Nat) :
    tt K (i + 1 + r) q u v σ i
      = K.add (K.add (K.add (fr K q u v σ i) (e0 K q u v σ i)) (e1 K q u v σ i))
          (sum (toSemi K) (fun j => K.mul (sg K (i + 1 + 1 + j))
            (K.mul (u (del (front i q σ) (i + 1 + 1 + j))) (v (mid i q σ)))) (rng (r + 1))) := by
  have e : i + 1 + r + 2 = i + 1 + 1 + (r + 1) := by lib_nat
  show sum (toSemi K) _ (rng (i + 1 + r + 2)) = _
  rw [e, sum_rng_add (toSemi K) _ (i + 1 + 1) (r + 1), sum_rng_succ (toSemi K) _ (i + 1),
    sum_rng_succ (toSemi K) _ i]
  rfl

/-- **the piece identity** (b2b-3). -/
theorem piece (p q i : Nat) (hi : i < p) (u v : List Nat → R) (σ : List Nat) (hl : σ.length = p + q + 1) :
    K.add (sum (toSemi K) (term K i q u v σ) (rng (p + q + 1)))
        (K.mul (sg K (q + 1)) (K.add (K.add (fr K q u v σ i) (e0 K q u v σ i)) (e1 K q u v σ i)))
      = K.add (K.add (fr K q u v σ (i + 1)) (bb K q u v σ i)) (K.mul (sg K (q + 1)) (tt K p q u v σ i)) := by
  cases exists_r hi with
  | intro r e =>
    subst e
    have hl' : σ.length = i + 1 + q + (r + 1) := hl.trans (SimpCup1D.len_eq (i + 1) r q)
    rw [SimpCup1D.len_eq (i + 1) r q, expand K i q r u v σ hl', t_split K i r q u v σ]
    have eC : sum (toSemi K) (fun j => K.mul (sg K (i + 1 + q + j))
          (K.mul (u (del (front i q σ) ((j + 1) + (i + 1)))) (v (mid i q σ)))) (rng (r + 1))
        = K.mul (sg K (q + 1)) (sum (toSemi K) (fun j => K.mul (sg K (i + 1 + 1 + j))
            (K.mul (u (del (front i q σ) (i + 1 + 1 + j))) (v (mid i q σ)))) (rng (r + 1))) := by
      refine (LibSum.sum_ext (toSemi K) _ (fun j => K.mul (sg K (q + 1)) (K.mul (sg K (i + 1 + 1 + j))
          (K.mul (u (del (front i q σ) (i + 1 + 1 + j))) (v (mid i q σ))))) (fun j => ?_) _).trans
        (LibSum.mul_sum (toSemi K) (sg K (q + 1)) _ _).symm
      have e : (j + 1) + (i + 1) = i + 1 + 1 + j := by lib_nat
      show K.mul (sg K (i + 1 + q + j)) (K.mul (u (del (front i q σ) ((j + 1) + (i + 1)))) (v (mid i q σ))) = _
      rw [e, sg_back K i q j]
      show _ = K.mul (sg K (q + 1)) (K.mul (sg K (i + 1 + 1 + j))
        (K.mul (u (del (front i q σ) (i + 1 + 1 + j))) (v (mid i q σ))))
      lib_ring
    rw [eC]
    show K.add (K.add (K.add (fr K q u v σ (i + 1)) (bb K q u v σ i)) _) _ = _
    lib_ring

end SimpCup1P

#print axioms SimpCup1P.exists_r
#print axioms SimpCup1P.sg_back
#print axioms SimpCup1P.t_split
#print axioms SimpCup1P.piece
