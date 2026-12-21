/-
  lib/NormResGen.lean — T46 shared library: the norm at the companion matrix is the resultant for every g,
  det g(C_f) = ((−1)^(n+m'))^n · Res_n(f, g)   (f monic of degree m = m' + 1, deg g ≤ n; any commutative ring).
  Row j of g(C) is the coefficient vector of x^j g reduced modulo f: with the right action
  P(v C) = x P(v) − v_(m−1) f, the quotient Hq is a shift; the rows x^j g of the Sylvester matrix are reduced
  by lib/DetRowsAdd and the block form is lib/ResBlock.
    mmul_idM_r, mmul_idM_l, evM_comm      C · g(C) = g(C) · C
    mulC0, mulCs                          (V C)_(i,0) = −V_(i,m') a_0,  (V C)_(i,c+1) = V_(i,c) − V_(i,m') a_(c+1)
    rowX, Hq, hq_supp, row_claim           row j of g(C) = x^j g + Σ_k Hq_(j,k) x^k f  (coefficients)
    norm_res_gen                           the main identity
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResBlock
import lib.DetRowsAdd
import lib.NormComp

namespace LibNormResGen
open DetChain LibRing LibSum LibSemi LibMat LibDet LibPoly LibDetPolyList LibSylvRes LibResMulA LibResMulB LibResRed
  LibDetCompanion LibDetEigOps LibNormMul LibResTop

variable {R : Type} (K : CRing R)

theorem mmul_idM_r (n : Nat) (A : Nat → Nat → R) (i j : Nat) (hj : j < n) :
    mmul (toSemi K) n A (idM K) i j = A i j :=
  LibMat.mmul_ident_r (toSemi K) n A i hj

theorem mmul_idM_l (n : Nat) (A : Nat → Nat → R) (i j : Nat) (hi : i < n) :
    mmul (toSemi K) n (idM K) A i j = A i j :=
  LibMat.mmul_ident_l (toSemi K) n A hi j

/-- **C · g(C) = g(C) · C** (entries i, j < n). -/
theorem evM_comm (n : Nat) (C : Nat → Nat → R) : ∀ (g : List R) (i j : Nat), i < n → j < n →
    mmul (toSemi K) n C (evM K n C g) i j = mmul (toSemi K) n (evM K n C g) C i j
  | [], i, j, _, _ => by
    show mmul (toSemi K) n C (fun _ _ => K.zero) i j = mmul (toSemi K) n (fun _ _ => K.zero) C i j
    rw [LibNormConst.mmul_zero_r, mmul_zero_l]
  | d :: g, i, j, hi, hj => by
    show mmul (toSemi K) n C (fun a b => K.add (K.mul d (idM K a b)) (mmul (toSemi K) n C (evM K n C g) a b)) i j
      = mmul (toSemi K) n (fun a b => K.add (K.mul d (idM K a b)) (mmul (toSemi K) n C (evM K n C g) a b)) C i j
    have L : mmul (toSemi K) n C (fun a b => K.add (K.mul d (idM K a b)) (mmul (toSemi K) n C (evM K n C g) a b)) i j
        = K.add (K.mul d (C i j)) (mmul (toSemi K) n C (mmul (toSemi K) n C (evM K n C g)) i j) :=
      (mmul_add_r' K n C (fun a b => K.mul d (idM K a b)) (mmul (toSemi K) n C (evM K n C g)) i j).trans
        (congrArg (fun z => K.add z (mmul (toSemi K) n C (mmul (toSemi K) n C (evM K n C g)) i j))
          ((mmul_scal_r K n d C (idM K) i j).trans (congrArg (K.mul d) (mmul_idM_r K n C i j hj))))
    have Rr : mmul (toSemi K) n (fun a b => K.add (K.mul d (idM K a b)) (mmul (toSemi K) n C (evM K n C g) a b)) C i j
        = K.add (K.mul d (C i j)) (mmul (toSemi K) n (mmul (toSemi K) n C (evM K n C g)) C i j) :=
      (mmul_add_l K n (fun a b => K.mul d (idM K a b)) (mmul (toSemi K) n C (evM K n C g)) C i j).trans
        (congrArg (fun z => K.add z (mmul (toSemi K) n (mmul (toSemi K) n C (evM K n C g)) C i j))
          ((mmul_scal_l K n d (idM K) C i j).trans (congrArg (K.mul d) (mmul_idM_l K n C i j hi))))
    have e : mmul (toSemi K) n C (mmul (toSemi K) n C (evM K n C g)) i j
        = mmul (toSemi K) n (mmul (toSemi K) n C (evM K n C g)) C i j :=
      (sum_ext_mem (toSemi K) _ _ _ (fun t ht => by
        show K.mul (C i t) _ = K.mul (C i t) _
        rw [evM_comm n C g t j (LibBinom.mem_rng ht) hj])).trans
        (LibTracePowSim.mmul_assoc' K n C (evM K n C g) C i j).symm
    rw [L, Rr, e]

theorem mulC0 (m' : Nat) (a : Nat → R) (V : Nat → Nat → R) (i : Nat) :
    mmul (toSemi K) (m' + 1) V (comp K (m' + 1) a) i 0 = K.neg (K.mul (V i m') (a 0)) := by
  show sum (toSemi K) (fun t => K.mul (V i t) (cond (Nat.beq (t + 1) (m' + 1)) (K.neg (a 0)) (idM K (t + 1) 0))) (rng (m' + 1)) = _
  rw [sum_rng_succ, sum_none K _ m' (fun t ht => by
    show K.mul (V i t) (cond (Nat.beq t m') (K.neg (a 0)) (idM K (t + 1) 0)) = K.zero
    rw [beq_false (Nat.ne_of_lt ht), LibCharLin.idM_succ_zero]; show K.mul (V i t) K.zero = K.zero; lib_ring)]
  show K.add K.zero (K.mul (V i m') (cond (Nat.beq m' m') (K.neg (a 0)) (idM K (m' + 1) 0))) = _
  rw [LibResLin.beq_self]; show K.add K.zero (K.mul (V i m') (K.neg (a 0))) = _; lib_ring

theorem mulCs (m' : Nat) (a : Nat → R) (V : Nat → Nat → R) (i c : Nat) (hc : c < m') :
    mmul (toSemi K) (m' + 1) V (comp K (m' + 1) a) i (c + 1) = K.add (V i c) (K.neg (K.mul (V i m') (a (c + 1)))) := by
  show sum (toSemi K) (fun t => K.mul (V i t) (cond (Nat.beq (t + 1) (m' + 1)) (K.neg (a (c + 1))) (idM K (t + 1) (c + 1)))) (rng (m' + 1)) = _
  rw [sum_rng_succ]
  have e : sum (toSemi K) (fun t => K.mul (V i t) (cond (Nat.beq (t + 1) (m' + 1)) (K.neg (a (c + 1))) (idM K (t + 1) (c + 1)))) (rng m')
      = mmul (toSemi K) m' V (idM K) i c :=
    sum_ext_mem (toSemi K) _ _ _ (fun t ht => by
      show K.mul (V i t) (cond (Nat.beq t m') (K.neg (a (c + 1))) (idM K (t + 1) (c + 1))) = K.mul (V i t) (idM K t c)
      rw [beq_false (Nat.ne_of_lt (LibBinom.mem_rng ht)), LibCharLin.idM_succ]; rfl)
  rw [e, mmul_idM_r K m' V i c hc]
  show K.add (V i c) (K.mul (V i m') (cond (Nat.beq m' m') (K.neg (a (c + 1))) (idM K (m' + 1) (c + 1)))) = _
  rw [LibResLin.beq_self]; show K.add (V i c) (K.mul (V i m') (K.neg (a (c + 1)))) = _; lib_ring

/-- row i of g(C), cut to the columns < m. -/
def rowX (m' : Nat) (a : Nat → R) (g : List R) (i c : Nat) : R :=
  cond (Nat.blt c (m' + 1)) (evM K (m' + 1) (comp K (m' + 1) a) g i c) K.zero

/-- the quotient coefficients: row i of g(C) = x^i g + Σ_k Hq_(i,k) x^k f. -/
def Hq (m' : Nat) (a : Nat → R) : List R → Nat → Nat → R
  | [], _, _ => K.zero
  | _ :: g, i, 0 => K.neg (evM K (m' + 1) (comp K (m' + 1) a) g i m')
  | _ :: g, i, k + 1 => Hq m' a g i k

theorem hq_supp (m' : Nat) (a : Nat → R) : ∀ (g : List R) (i k : Nat), g.length ≤ k + 1 → Hq K m' a g i k = K.zero
  | [], _, _, _ => rfl
  | _ :: [], _, 0, _ => by show K.neg K.zero = K.zero; lib_ring
  | _ :: _ :: _, _, 0, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | _ :: g, i, k + 1, h => hq_supp m' a g i k (Nat.le_of_succ_le_succ h)

theorem cf_zeros_nil : ∀ (i c : Nat), cf K (zeros K i ++ []) c = K.zero
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | i + 1, c + 1 => cf_zeros_nil i c

theorem cf_cons_split (d : R) (g : List R) : ∀ (i c : Nat),
    cf K (zeros K i ++ d :: g) c = K.add (K.mul d (idM K i c)) (cf K (zeros K (i + 1) ++ g) c)
  | 0, 0 => by show d = K.add (K.mul d (idM K 0 0)) K.zero; rw [LibNormChar.idM_eq]; lib_ring
  | 0, c + 1 => by
    show cf K g c = K.add (K.mul d (idM K 0 (c + 1))) (cf K g c)
    rw [LibCharLin.idM_zero_succ]; lib_ring
  | i + 1, 0 => by
    show K.zero = K.add (K.mul d (idM K (i + 1) 0)) K.zero
    rw [LibCharLin.idM_succ_zero]; lib_ring
  | i + 1, c + 1 => by
    show cf K (zeros K i ++ d :: g) c = K.add (K.mul d (idM K (i + 1) (c + 1))) (cf K (zeros K (i + 1) ++ g) c)
    rw [LibCharLin.idM_succ]; exact cf_cons_split d g i c

/-- **Row i of g(C) is x^i g + Σ_k Hq_(i,k) x^k f** (coefficients c), for f monic of degree m' + 1. -/
theorem row_claim (m' : Nat) (f : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one) :
    ∀ (g : List R) (L : Nat), g.length ≤ L → ∀ (i c : Nat), i < m' + 1 →
      rowX K m' (cf K f) g i c = K.add (cf K (zeros K i ++ g) c)
        (sum (toSemi K) (fun k => K.mul (Hq K m' (cf K f) g i k) (cf K (zeros K k ++ f) c)) (rng L))
  | [], L, _, i, c, _ => by
    rw [cf_zeros_nil, sum_none K _ L (fun k _ => by show K.mul K.zero _ = K.zero; lib_ring)]
    show cond (Nat.blt c (m' + 1)) K.zero K.zero = K.add K.zero K.zero
    cases Nat.blt c (m' + 1) with
    | true => show K.zero = K.add K.zero K.zero; lib_ring
    | false => show K.zero = K.add K.zero K.zero; lib_ring
  | _ :: _, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | d :: g, L + 1, h, i, c, hi => by
    have hL : g.length ≤ L := Nat.le_of_succ_le_succ h
    rw [LibResMulB.sum_first K _ L, cf_cons_split K d g i c]
    cases c with
    | zero =>
      have hz : sum (toSemi K) (fun j => K.mul (Hq K m' (cf K f) (d :: g) i (j + 1)) (cf K (zeros K (j + 1) ++ f) 0)) (rng L) = K.zero :=
        sum_none K _ L (fun j _ => by show K.mul _ K.zero = K.zero; lib_ring)
      rw [hz]
      show cond (Nat.blt 0 (m' + 1)) (evM K (m' + 1) (comp K (m' + 1) (cf K f)) (d :: g) i 0) K.zero
        = K.add (K.add (K.mul d (idM K i 0)) K.zero)
            (K.add (K.mul (K.neg (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g i m')) (cf K f 0)) K.zero)
      rw [blt_of_lt (Nat.succ_pos m')]
      show K.add (K.mul d (idM K i 0)) (mmul (toSemi K) (m' + 1) (comp K (m' + 1) (cf K f)) (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g) i 0) = _
      rw [evM_comm K (m' + 1) _ g i 0 hi (Nat.succ_pos m'), mulC0]; lib_ring
    | succ c' =>
      have ih := row_claim m' f hf hm g L hL i c' hi
      have hs : sum (toSemi K) (fun j => K.mul (Hq K m' (cf K f) (d :: g) i (j + 1)) (cf K (zeros K (j + 1) ++ f) (c' + 1))) (rng L)
          = sum (toSemi K) (fun k => K.mul (Hq K m' (cf K f) g i k) (cf K (zeros K k ++ f) c')) (rng L) :=
        sum_ext (toSemi K) _ _ (fun _ => rfl) _
      rw [hs]
      show rowX K m' (cf K f) (d :: g) i (c' + 1)
        = K.add (K.add (K.mul d (idM K i (c' + 1))) (cf K (zeros K i ++ g) c'))
            (K.add (K.mul (K.neg (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g i m')) (cf K f (c' + 1)))
              (sum (toSemi K) (fun k => K.mul (Hq K m' (cf K f) g i k) (cf K (zeros K k ++ f) c')) (rng L)))
      rw [show K.add (K.add (K.mul d (idM K i (c' + 1))) (cf K (zeros K i ++ g) c'))
            (K.add (K.mul (K.neg (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g i m')) (cf K f (c' + 1)))
              (sum (toSemi K) (fun k => K.mul (Hq K m' (cf K f) g i k) (cf K (zeros K k ++ f) c')) (rng L)))
          = K.add (K.add (K.mul d (idM K i (c' + 1))) (K.neg (K.mul (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g i m') (cf K f (c' + 1)))))
              (K.add (cf K (zeros K i ++ g) c') (sum (toSemi K) (fun k => K.mul (Hq K m' (cf K f) g i k) (cf K (zeros K k ++ f) c')) (rng L)))
          by lib_ring, ← ih]
      cases Nat.lt_or_ge c' m' with
      | inl hc =>
        show cond (Nat.blt (c' + 1) (m' + 1)) (K.add (K.mul d (idM K i (c' + 1)))
            (mmul (toSemi K) (m' + 1) (comp K (m' + 1) (cf K f)) (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g) i (c' + 1))) K.zero
          = K.add _ (cond (Nat.blt c' (m' + 1)) (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g i c') K.zero)
        rw [blt_of_lt (Nat.succ_lt_succ hc), blt_of_lt (Nat.lt_succ_of_lt hc)]
        show K.add (K.mul d (idM K i (c' + 1)))
            (mmul (toSemi K) (m' + 1) (comp K (m' + 1) (cf K f)) (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g) i (c' + 1))
          = K.add _ (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g i c')
        rw [evM_comm K (m' + 1) _ g i (c' + 1) hi (Nat.succ_lt_succ hc), mulCs K m' _ _ i c' hc]; lib_ring
      | inr hc =>
        have hne : i ≠ c' + 1 := fun e => Nat.lt_irrefl (c' + 1) (Nat.lt_of_lt_of_le (e ▸ hi) (Nat.succ_le_succ hc))
        show cond (Nat.blt (c' + 1) (m' + 1)) _ K.zero
          = K.add (K.add (K.mul d (idM K i (c' + 1))) _) (cond (Nat.blt c' (m' + 1)) (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g i c') K.zero)
        rw [blt_false_of_le (Nat.succ_le_succ hc), LibNormChar.idM_ne K hne]
        cases Nat.eq_or_lt_of_le hc with
        | inl e =>
          subst e
          rw [blt_of_lt (Nat.lt_succ_self m'), hm]
          show K.zero = K.add (K.add (K.mul d K.zero) (K.neg (K.mul (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g i m') K.one)))
            (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g i m')
          lib_ring
        | inr hlt =>
          rw [blt_false_of_le hlt, cf_ge K f _ (by rw [hf]; exact Nat.succ_le_succ hlt)]
          show K.zero = K.add (K.add (K.mul d K.zero) (K.neg (K.mul _ K.zero))) K.zero
          lib_ring

/-- **det g(C_f) = ((−1)^(n+m'))^n · Res_n(f, g)** for f monic of degree m' + 1 and deg g ≤ n. -/
theorem norm_res_gen (n m' : Nat) (f g : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (hg : g.length ≤ n + 1) :
    det K (m' + 1) (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g)
      = K.mul (pw K (sg K (n + m')) n) (det K (n + (m' + 1)) (sylv K n f g)) := by
  have hrow : ∀ j c, j < m' + 1 →
      LibDetRowsAdd.rowsAdd K n (sylv K n f g) (fun r k => Hq K m' (cf K f) g (r - n) k) (n + j) c
        = rowX K m' (cf K f) g j c := by
    intro j c hj
    show cond (Nat.blt (n + j) n) _ (K.add (sylv K n f g (n + j) c)
        (sum (toSemi K) (fun k => K.mul (Hq K m' (cf K f) g (n + j - n) k) (sylv K n f g k c)) (rng n))) = _
    rw [blt_false_of_le (Nat.le_add_right n j), add_sub_left',
      row_claim K m' f hf hm g (n + 1) hg j c hj, sum_rng_succ, hq_supp K m' _ g j n hg]
    have e : sum (toSemi K) (fun k => K.mul (Hq K m' (cf K f) g j k) (sylv K n f g k c)) (rng n)
        = sum (toSemi K) (fun k => K.mul (Hq K m' (cf K f) g j k) (cf K (zeros K k ++ f) c)) (rng n) :=
      sum_ext_mem (toSemi K) _ _ _ (fun k hk => by
        show K.mul _ (cf K (cond (Nat.blt k n) (zeros K k ++ f) (zeros K (k - n) ++ g)) c) = _
        rw [blt_of_lt (LibBinom.mem_rng hk)]; rfl)
    rw [e]
    show K.add (cf K (cond (Nat.blt (n + j) n) (zeros K (n + j) ++ f) (zeros K (n + j - n) ++ g)) c) _ = _
    rw [blt_false_of_le (Nat.le_add_right n j), add_sub_left']
    show K.add (cf K (zeros K j ++ g) c) _ = K.add _ (K.add _ (K.mul K.zero _))
    lib_ring
  have hblk := LibResBlock.det_res_block K n m' (LibDetRowsAdd.rowsAdd K n (sylv K n f g) (fun r k => Hq K m' (cf K f) g (r - n) k))
    f hf hm (fun i c hi => by
      show cond (Nat.blt i n) (sylv K n f g i c) _ = _
      rw [blt_of_lt hi]
      show cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ g)) c = _
      rw [blt_of_lt hi]; rfl)
    (fun j c hj hc => by
      rw [hrow j c hj]
      show cond (Nat.blt c (m' + 1)) _ K.zero = K.zero
      rw [blt_false_of_le hc]; rfl)
  rw [LibDetRowsAdd.det_rows_add K n (m' + 1)] at hblk
  rw [← hblk]
  exact det_ext K (m' + 1) _ _ (fun i j hi hj => by
    rw [hrow i j hi]
    show _ = cond (Nat.blt j (m' + 1)) _ K.zero
    rw [blt_of_lt hj]; rfl)

end LibNormResGen

#print axioms LibNormResGen.mmul_idM_r
#print axioms LibNormResGen.mmul_idM_l
#print axioms LibNormResGen.evM_comm
#print axioms LibNormResGen.mulC0
#print axioms LibNormResGen.mulCs
#print axioms LibNormResGen.hq_supp
#print axioms LibNormResGen.cf_zeros_nil
#print axioms LibNormResGen.cf_cons_split
#print axioms LibNormResGen.row_claim
#print axioms LibNormResGen.norm_res_gen
