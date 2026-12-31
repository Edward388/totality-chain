/-
  hodge/StairEnc.lean — HODGE goal HC-T1d-2c-8c2c-5a (staircase simplices in chain coordinates): the j-th vertex of
  the staircase chain stairC s1 s2 pat i r is enc of the j-th entries of its two projections stairL (stair_enc), the
  chain and its projections have the same length (stair_len), the second projection has entries below 6 for an
  octahedral simplex (stair_w6), so hodge/KPtCpt.kp_cpt applies to every staircase simplex: the coordinate of its
  point at enc (i, r) is the chain coordinate cptN of its two projections (kp_stair).
    nthD_lt      entries of an octahedral simplex (StairC.nthD, default 0) are below 6
    stair_enc    vertex j = enc (first projection j) (second projection j)
    stair_len    the lengths agree
    stair_w6     the second projection has entries below 6
    kp_stair     the coordinate formula for staircase simplices
  Lean 4 core plus hodge/StairC, hodge/KPtCpt. Proofs by hand.
-/
import hodge.StairC
import hodge.KPtCpt

namespace StairEnc
open Open.HodgeF LibRat Open.RQ ChainCoord

theorem nthD_lt : ∀ (s : List Nat), (∀ v, v ∈ s → v < 6) → ∀ k, StairC.nthD s k 0 < 6
  | [], _, _ => Nat.zero_lt_succ 5
  | a :: _, h, 0 => h a (List.Mem.head _)
  | _ :: l, h, k + 1 => nthD_lt l (fun v hv => h v (List.Mem.tail _ hv)) k

/-- **The j-th vertex of a staircase chain is enc of the j-th entries of its projections.** -/
theorem stair_enc (s1 s2 : Simp) : ∀ (pat : List Bool) (i r j : Nat),
    nthD (StairC.stairC s1 s2 pat i r) j 0
      = ProdOct.enc (nthD (StairC.stairL s1 true pat i) j 0) (nthD (StairC.stairL s2 false pat r) j 0)
  | [], _, _, 0 => rfl
  | [], _, _, _ + 1 => rfl
  | true :: _, _, _, 0 => rfl
  | true :: pat, i, r, j + 1 => stair_enc s1 s2 pat (i + 1) r j
  | false :: _, _, _, 0 => rfl
  | false :: pat, i, r, j + 1 => stair_enc s1 s2 pat i (r + 1) j

/-- **A staircase chain and its first projection have the same length.** -/
theorem stair_len (s1 s2 : Simp) : ∀ (pat : List Bool) (i r : Nat),
    (StairC.stairL s1 true pat i).length = (StairC.stairC s1 s2 pat i r).length
  | [], _, _ => rfl
  | true :: pat, i, r => congrArg Nat.succ (stair_len s1 s2 pat (i + 1) r)
  | false :: pat, i, r => congrArg Nat.succ (stair_len s1 s2 pat i (r + 1))

/-- **The second projection of a staircase chain over an octahedral simplex has entries below 6.** -/
theorem stair_w6 (s2 : Simp) (h6 : ∀ v, v ∈ s2 → v < 6) : ∀ (pat : List Bool) (r j : Nat),
    nthD (StairC.stairL s2 false pat r) j 0 < 6
  | [], r, 0 => nthD_lt s2 h6 r
  | [], _, _ + 1 => Nat.zero_lt_succ 5
  | _ :: _, r, 0 => nthD_lt s2 h6 r
  | b :: pat, r, j + 1 => stair_w6 s2 h6 pat (StairC.nxt b false r) j

/-- **The coordinate of the point of a staircase simplex at enc (i, r) is the chain coordinate.** -/
theorem kp_stair (s1 s2 : Simp) (h1 : s1 ∈ P1Oct.octK) (h2 : s2 ∈ P1Oct.octK) (pat : List Bool)
    (hp : pat ∈ StairC.pats (StairC.lenP s1) (StairC.lenP s2)) (t : List Q) (i r : Nat) (hr : r < 6)
    (hV : ProdOct.enc i r < 36) :
    nthD (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (ProdOct.enc i r) zeroQ
      = cptN (StairC.stairL s1 true pat 0) (StairC.stairL s2 false pat 0) (bary t) i r
          (StairC.stairL s1 true pat 0).length :=
  KPtCpt.kp_cpt _ (ProdOct.prod_complex.1 _ (StairC.stair_ok s1 s2 h1 h2 pat hp).1).2 t _ _
    (stair_len s1 s2 pat 0 0) (fun j _ => stair_enc s1 s2 pat 0 0 j)
    (fun j _ => stair_w6 s2 (P1Oct.oct_vert s2 h2) pat 0 j) i r hr hV

end StairEnc

#print axioms StairEnc.nthD_lt
#print axioms StairEnc.stair_enc
#print axioms StairEnc.stair_len
#print axioms StairEnc.stair_w6
#print axioms StairEnc.kp_stair
