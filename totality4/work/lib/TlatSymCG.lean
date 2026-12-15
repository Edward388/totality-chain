/-
  lib/TlatSymCG.lean — T46 shared library: the Clebsch–Gordan rule for the Sym^m trace sequences of
  lib/TlatSymTrace (st a d m k = t_{m+1}(v_k, d^k)), over any commutative ring.
    st_zero     st m = 0 is 1                      (the trivial representation)
    st_one      st m = 1 is v_k                    (the standard parameter)
    st_fusion   st(m+1) st(1) = st(m+2) + d^k st(m)        (Sym^m ⊗ std = Sym^{m+1} ⊕ Sym^{m-1} ⊗ det)
    st_cg       st(n+r) st(n) = Σ_{j ≤ n} (d^k)^j st(r + 2(n−j))   (lib/TlatVcomp.tseq_cg at (v_k, d^k))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymTrace

namespace LibTlatSymCG
open DetChain LibRing LibTlatUpClosed LibTlatVseq LibTlatSymTrace

section
variable {V : Type} (K : CRing V)

theorem st_zero (a d : V) (k : Nat) : st K a d 0 k = K.one := rfl

theorem st_one (a d : V) (k : Nat) : st K a d 1 k = vseq K a d k := by
  show tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) 2 = _
  show K.add (K.mul (vseq K a d k) K.one) (K.neg (K.mul (LibTlatUpPow.pw K d k) K.zero)) = _
  lib_ring

/-- **Fusion with the standard parameter.** -/
theorem st_fusion (a d : V) (m k : Nat) :
    K.mul (st K a d (m + 1) k) (st K a d 1 k)
      = K.add (st K a d (m + 2) k) (K.mul (LibTlatUpPow.pw K d k) (st K a d m k)) := by
  show K.mul (tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) (m + 2))
      (tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) 2)
    = K.add (tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) (m + 3))
      (K.mul (LibTlatUpPow.pw K d k) (tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) (m + 1)))
  show K.mul (tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) (m + 2))
      (K.add (K.mul (vseq K a d k) K.one) (K.neg (K.mul (LibTlatUpPow.pw K d k) K.zero)))
    = K.add (K.add (K.mul (vseq K a d k) (tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) (m + 2)))
        (K.neg (K.mul (LibTlatUpPow.pw K d k) (tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) (m + 1)))))
      (K.mul (LibTlatUpPow.pw K d k) (tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) (m + 1)))
  lib_ring

/-- Pointwise congruence for `ssum` (proved by induction, so no `funext` and no axioms). -/
theorem ssum_congr : ∀ (n : Nat) (g h : Nat → V), (∀ j, g j = h j) → LibTlatVcomp.ssum K g n = LibTlatVcomp.ssum K h n
  | 0, g, h, e => e 0
  | n + 1, g, h, e => by
    show K.add (g 0) (LibTlatVcomp.ssum K (fun j => g (j + 1)) n)
      = K.add (h 0) (LibTlatVcomp.ssum K (fun j => h (j + 1)) n)
    rw [e 0, ssum_congr n (fun j => g (j + 1)) (fun j => h (j + 1)) (fun j => e (j + 1))]

/-- **The Clebsch–Gordan sum for the trace sequences.** -/
theorem st_cg (a d : V) (r k n : Nat) :
    K.mul (st K a d (n + r) k) (st K a d n k)
      = LibTlatVcomp.ssum K (fun j => K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K d k) j)
          (st K a d (r + 2 * (n - j)) k)) n := by
  have h := LibTlatVcomp.tseq_cg K (vseq K a d k) (LibTlatUpPow.pw K d k) r n
  refine h.trans (ssum_congr K n _ _ (fun j => ?_))
  rw [show r + 1 + 2 * (n - j) = r + 2 * (n - j) + 1 from by lib_nat]
  rfl
end

end LibTlatSymCG

#print axioms LibTlatSymCG.st_zero
#print axioms LibTlatSymCG.st_one
#print axioms LibTlatSymCG.st_fusion
#print axioms LibTlatSymCG.ssum_congr
#print axioms LibTlatSymCG.st_cg
