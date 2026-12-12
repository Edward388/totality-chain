/-
  ns/AgmonSplitL.lean — T37 (goal G859c2-s3k, piece d4a): Agmon's split of a Wiener-type sum over mode lists, without
  square roots, over an ordered ring. For weights x_p ≥ 0 and norms n_p with ω_p·n_p² = 1 (ω_p ≥ 0),
      (Σ_{lo} x + Σ_{hi} x)² ≤ 2·(Σ_{lo} ω)·(Σ_{lo} n²x²) + 2·(Σ_{hi} ω²)·(Σ_{hi} n⁴x²),
  the low part against the H¹ sum and the high part against the H² sum; with the lattice weights
  (LatticeBound2: Σ_{lo} ω ≤ 108(K+1), LatticeTail4: Σ_{hi} ω² ≤ 108/(K+1)) this is the hypothesis of AgmonOpt.opt.
    sq_add2, low_cs, high_cs, agmon_split
  Lean 4 core plus ns/TriCS.
-/
import ns.TriCS

namespace AgmonSplitL
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AsumCubic FourierGalerkin ForceBound

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem sq_add2 (a b : R) :
    Le K O.toCone (K.mul (K.add a b) (K.add a b)) (K.add (K.add (K.mul a a) (K.mul a a)) (K.add (K.mul b b) (K.mul b b))) :=
  ⟨K.mul (K.add a (K.neg b)) (K.add a (K.neg b)), O.nn_sq _, by lib_ring⟩

theorem low_cs (l : List I) (x n ω : I → R) (hω : ∀ p, O.nn (ω p)) (hn : ∀ p, K.mul (ω p) (K.mul (n p) (n p)) = K.one) :
    Le K O.toCone (K.mul (lsum K x l) (lsum K x l))
      (K.mul (lsum K ω l) (lsum K (fun p => K.mul (K.mul (n p) (n p)) (K.mul (x p) (x p))) l)) :=
  TriCS.cs_ptw K O x ω _ hω (fun p => O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _))
    (fun p => le_of_eq3 K O _ _ (by
      show K.mul (x p) (x p) = K.mul (ω p) (K.mul (K.mul (n p) (n p)) (K.mul (x p) (x p)))
      rw [show K.mul (ω p) (K.mul (K.mul (n p) (n p)) (K.mul (x p) (x p)))
          = K.mul (K.mul (ω p) (K.mul (n p) (n p))) (K.mul (x p) (x p)) by lib_ring, hn p]
      lib_ring)) l

theorem high_cs (l : List I) (x n ω : I → R) (hn : ∀ p, K.mul (ω p) (K.mul (n p) (n p)) = K.one) :
    Le K O.toCone (K.mul (lsum K x l) (lsum K x l))
      (K.mul (lsum K (fun p => K.mul (ω p) (ω p)) l)
        (lsum K (fun p => K.mul (K.mul (K.mul (n p) (n p)) (K.mul (n p) (n p))) (K.mul (x p) (x p))) l)) :=
  TriCS.cs_ptw K O x _ _ (fun p => O.nn_sq _) (fun p => O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _))
    (fun p => le_of_eq3 K O _ _ (by
      show K.mul (x p) (x p)
        = K.mul (K.mul (ω p) (ω p)) (K.mul (K.mul (K.mul (n p) (n p)) (K.mul (n p) (n p))) (K.mul (x p) (x p)))
      rw [show K.mul (K.mul (ω p) (ω p)) (K.mul (K.mul (K.mul (n p) (n p)) (K.mul (n p) (n p))) (K.mul (x p) (x p)))
          = K.mul (K.mul (K.mul (ω p) (K.mul (n p) (n p))) (K.mul (ω p) (K.mul (n p) (n p)))) (K.mul (x p) (x p)) by lib_ring,
        hn p]
      lib_ring)) l

/-- **(Σ_lo x + Σ_hi x)² ≤ 2(Σ_lo ω)(Σ_lo n²x²) + 2(Σ_hi ω²)(Σ_hi n⁴x²).** -/
theorem agmon_split (lo hi : List I) (x n ω : I → R) (hω : ∀ p, O.nn (ω p))
    (hn : ∀ p, K.mul (ω p) (K.mul (n p) (n p)) = K.one) :
    Le K O.toCone (K.mul (K.add (lsum K x lo) (lsum K x hi)) (K.add (lsum K x lo) (lsum K x hi)))
      (K.add (K.mul (K.add K.one K.one) (K.mul (lsum K ω lo) (lsum K (fun p => K.mul (K.mul (n p) (n p)) (K.mul (x p) (x p))) lo)))
        (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (ω p) (ω p)) hi)
          (lsum K (fun p => K.mul (K.mul (K.mul (n p) (n p)) (K.mul (n p) (n p))) (K.mul (x p) (x p))) hi)))) := by
  have s := le_add' K O.toCone _ _ _ _ (low_cs K O lo x n ω hω hn) (high_cs K O hi x n ω hn)
  have s2 := le_add' K O.toCone _ _ _ _ s s
  exact le_trans' K O.toCone _ _ _ (sq_add2 K O _ _) (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
    (le_trans' K O.toCone _ _ _ s2 (le_of_eq3 K O _ _ (by lib_ring))))

end Ring

end AgmonSplitL

#print axioms AgmonSplitL.sq_add2
#print axioms AgmonSplitL.low_cs
#print axioms AgmonSplitL.high_cs
#print axioms AgmonSplitL.agmon_split
