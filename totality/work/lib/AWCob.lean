/-
  lib/AWCob.lean — T46 shared library: the Alexander–Whitney identity for an arbitrary family of bicochains
  (agent1 SC S4e, Künneth: (EZ ∘ AW)^* is a cochain map). For lists A = p1 σ, B = p2 σ and a family G p q a b
  of bidegree (p, q), with the decompositions m = p + q listed by pairs m:
      Σ_((p,q)) [a-faces of (front_(p+1) A, back_(p+1) B) + (−1)^p b-faces of (front_p A, back_p B)]
        = Σ_(i<m+2) (−1)^i Σ_((p,q)) G p (front_p (d_i A), back_p (d_i B)).
  The last a-face of the first and the first b-face of the second cancel (this is the Leibniz rule of lang/SimpCob
  with φ(a) ψ(b) replaced by any G p a b).
    pairs, sum_pairs_ext     the decompositions m = p + q
    pair_split               the faces of one decomposition
    aw_cob
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.SimpCob

namespace LibAWCob
open DetChain LibRing LibSum SimpCup SimpCob

/-- the decompositions m = p + q, as (p, q). -/
def pairs : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | n + 1 => (0, n + 1) :: (pairs n).map (fun e => (e.1 + 1, e.2))

variable {R : Type} (K : CRing R)

theorem sum_pairs_ext (f g : Nat × Nat → R) :
    ∀ m, (∀ p q, p + q = m → f (p, q) = g (p, q)) → sum (toSemi K) f (pairs m) = sum (toSemi K) g (pairs m)
  | 0, h => by
    show K.add (f (0, 0)) K.zero = K.add (g (0, 0)) K.zero
    rw [h 0 0 rfl]
  | m + 1, h => by
    show K.add (f (0, m + 1)) (sum (toSemi K) f ((pairs m).map (fun e => (e.1 + 1, e.2))))
      = K.add (g (0, m + 1)) (sum (toSemi K) g ((pairs m).map (fun e => (e.1 + 1, e.2))))
    rw [sum_map, sum_map, h 0 (m + 1) (Nat.zero_add (m + 1))]
    rw [sum_pairs_ext (fun e => f (e.1 + 1, e.2)) (fun e => g (e.1 + 1, e.2)) m (fun p q hpq => by
      show f (p + 1, q) = g (p + 1, q)
      exact h (p + 1) q ((succ_add' p q).trans (congrArg Nat.succ hpq)))]

/-- the a-faces of (front_(p+1) A, back_(p+1) B). -/
def apart (G : Nat → Nat → List Nat → List Nat → R) (p q : Nat) (A B : List Nat) : R :=
  sum (toSemi K) (fun i => K.mul (sg K i) (G p q (del (A.take (p + 2)) i) (B.drop (p + 1)))) (rng (p + 2))

/-- (−1)^p times the b-faces of (front_p A, back_p B). -/
def bpart (G : Nat → Nat → List Nat → List Nat → R) (p q : Nat) (A B : List Nat) : R :=
  K.mul (sg K p) (sum (toSemi K) (fun j => K.mul (sg K j) (G p q (A.take (p + 1)) (del (B.drop p) j))) (rng (q + 2)))

/-- the faces of one decomposition. -/
theorem pair_split (G : Nat → Nat → List Nat → List Nat → R) (p q : Nat) (A B : List Nat) :
    sum (toSemi K) (fun i => K.mul (sg K i) (G p q ((del A i).take (p + 1)) ((del B i).drop p))) (rng ((p + 1) + (q + 1)))
      = K.add (apart K G p q A B) (bpart K G p q A B) := by
  rw [sum_rng_add (toSemi K) _ (p + 1) (q + 1)]
  have h1 : sum (toSemi K) (fun i => K.mul (sg K i) (G p q ((del A i).take (p + 1)) ((del B i).drop p))) (rng (p + 1))
      = sum (toSemi K) (fun i => K.mul (sg K i) (G p q (del (A.take (p + 2)) i) (B.drop (p + 1)))) (rng (p + 1)) :=
    sum_ext_lt K _ _ (p + 1) (fun i hi => by
      show K.mul (sg K i) (G p q ((del A i).take (p + 1)) ((del B i).drop p)) = _
      rw [take_del p i A hi, drop_del p i B hi])
  have h2 : sum (toSemi K) (fun j => K.mul (sg K (p + 1 + j)) (G p q ((del A (p + 1 + j)).take (p + 1)) ((del B (p + 1 + j)).drop p)))
        (rng (q + 1))
      = K.mul (K.neg (sg K p)) (sum (toSemi K) (fun j => K.mul (sg K j) (G p q (A.take (p + 1)) (del (B.drop p) (j + 1))))
        (rng (q + 1))) := by
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    exact sum_ext (toSemi K) _ _ (fun j => by
      show K.mul (sg K (p + 1 + j)) (G p q ((del A (p + 1 + j)).take (p + 1)) ((del B (p + 1 + j)).drop p))
        = K.mul (K.neg (sg K p)) (K.mul (sg K j) (G p q (A.take (p + 1)) (del (B.drop p) (j + 1))))
      rw [nadd_comm (p + 1) j, take_del_hi j p A, drop_del_hi j p B, sg_add K j (p + 1)]
      show K.mul (K.mul (sg K j) (K.neg (sg K p))) _ = _
      lib_ring) _
  have hA : apart K G p q A B
      = K.add (sum (toSemi K) (fun i => K.mul (sg K i) (G p q (del (A.take (p + 2)) i) (B.drop (p + 1)))) (rng (p + 1)))
          (K.mul (K.neg (sg K p)) (G p q (A.take (p + 1)) (B.drop (p + 1)))) := by
    show sum (toSemi K) _ (rng (p + 1 + 1)) = _
    rw [sum_rng_succ (toSemi K) _ (p + 1)]
    show K.add _ (K.mul (sg K (p + 1)) (G p q (del (A.take (p + 1 + 1)) (p + 1)) (B.drop (p + 1)))) = _
    rw [del_take (p + 1) A]
    rfl
  have hB : bpart K G p q A B
      = K.mul (sg K p) (K.add (G p q (A.take (p + 1)) (B.drop (p + 1)))
          (K.neg (sum (toSemi K) (fun j => K.mul (sg K j) (G p q (A.take (p + 1)) (del (B.drop p) (j + 1)))) (rng (q + 1))))) := by
    show K.mul (sg K p) (sum (toSemi K) _ (rng (q + 1 + 1))) = _
    rw [sum_shift K _ (q + 1), del_drop0 p B, ← sum_neg]
    show K.mul (sg K p) (K.add (K.mul K.one (G p q (A.take (p + 1)) (B.drop (p + 1)))) _) = _
    rw [show K.mul K.one (G p q (A.take (p + 1)) (B.drop (p + 1))) = G p q (A.take (p + 1)) (B.drop (p + 1)) by lib_ring]
    exact congrArg (fun s => K.mul (sg K p) (K.add _ s)) (sum_ext (toSemi K) _ _ (fun j => by
      show K.mul (K.neg (sg K j)) _ = K.neg (K.mul (sg K j) _); lib_ring) _)
  rw [h1, h2, hA, hB]
  show K.add _ _ = K.add _ _
  lib_ring

/-- **the Alexander–Whitney identity** for any family G. -/
theorem aw_cob (G : Nat → Nat → List Nat → List Nat → R) (m : Nat) (A B : List Nat) :
    sum (toSemi K) (fun e => K.add (apart K G e.1 e.2 A B) (bpart K G e.1 e.2 A B)) (pairs m)
      = sum (toSemi K) (fun i => K.mul (sg K i)
          (sum (toSemi K) (fun e => G e.1 e.2 ((del A i).take (e.1 + 1)) ((del B i).drop e.1)) (pairs m))) (rng (m + 2)) := by
  have e1 : sum (toSemi K) (fun i => K.mul (sg K i)
        (sum (toSemi K) (fun e => G e.1 e.2 ((del A i).take (e.1 + 1)) ((del B i).drop e.1)) (pairs m))) (rng (m + 2))
      = sum (toSemi K) (fun i => sum (toSemi K) (fun e => K.mul (sg K i) (G e.1 e.2 ((del A i).take (e.1 + 1)) ((del B i).drop e.1)))
          (pairs m)) (rng (m + 2)) :=
    sum_ext (toSemi K) _ _ (fun i => mul_sum (toSemi K) _ _ _) _
  rw [e1, sum_swap]
  exact sum_pairs_ext K _ _ m (fun p q hpq => by
    show K.add (apart K G p q A B) (bpart K G p q A B)
      = sum (toSemi K) (fun i => K.mul (sg K i) (G p q ((del A i).take (p + 1)) ((del B i).drop p))) (rng (m + 2))
    rw [← hpq, ← pair_split K G p q A B]
    rw [show p + 1 + (q + 1) = p + q + 2 from congrArg Nat.succ (succ_add' p q)])

end LibAWCob

#print axioms LibAWCob.sum_pairs_ext
#print axioms LibAWCob.pair_split
#print axioms LibAWCob.aw_cob
