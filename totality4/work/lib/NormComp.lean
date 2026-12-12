/-
  lib/NormComp.lean — T46 shared library: norms of linear polynomials at the row-form companion matrix.
  For f = x^(n+1) + Σ_(i ≤ n) a_i x^i and C = lib/DetCompanion.comp (n + 1) a:
    norm_lin_comp     det (x − b)(C) = (−1)^(n+1) f(b)    (lib/NormConst.norm_lin + lib/CompRowChar.char_row)
    norm_lin_comp_root  f(b) = 0 ⇒ det (x − b)(C) = 0
    lgo_eq, evM_one_mul, evM_lmul, norm_lmul      (x − b) p as addP/mulC, and det (x − b)p (M) = det (x − b)(M) · det p(M)
    norm_prodLin      det Π_j (x − b_j)(C) = Π_j (−1)^(n+1) f(b_j)
    fval_ev           x^(n+1) + Σ cf f_i x^i = f(x) for the coefficient list f (length n + 2, monic)
    norm_res          det g(C_f) = ((−1)^(n+1))^k Res(f, g) for g = Π_(j<k)(x − b_j)  (f not assumed split)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CompRowChar
import lib.NormConst
import lib.ResPoisson
import lib.ResDisc
import lib.Fermat

namespace LibNormComp
open DetChain LibRing LibSum LibSemi LibMat LibDet LibDetCompanion LibCompRowChar LibDetEigOps LibDetTrick LibPoly LibNormMul
  LibResRoots LibResPoisson LibSylvRes LibDetPolyList

variable {R : Type} (K : CRing R)

/-- **det (x − b)(C) = (−1)^(n+1) f(b).** -/
theorem norm_lin_comp (n : Nat) (a : Nat → R) (b : R) :
    det K (n + 1) (evM K (n + 1) (comp K (n + 1) a) [K.neg b, K.one])
      = K.mul (sg K (n + 1)) (K.add (pw K b (n + 1)) (sum (toSemi K) (fun i => K.mul (a i) (pw K b i)) (rng (n + 1)))) := by
  rw [LibNormConst.norm_lin K (n + 1)]
  show K.mul (sg K (n + 1)) (det K (n + 1) (chR K n a b)) = _
  rw [char_row]

theorem norm_lin_comp_root (n : Nat) (a : Nat → R) (b : R)
    (hb : K.add (pw K b (n + 1)) (sum (toSemi K) (fun i => K.mul (a i) (pw K b i)) (rng (n + 1))) = K.zero) :
    det K (n + 1) (evM K (n + 1) (comp K (n + 1) a) [K.neg b, K.one]) = K.zero := by
  rw [norm_lin_comp, hb]; lib_ring

theorem lgo_eq (b : R) : ∀ (p : List R) (c : R), lgo K b p c = addP K (mulC K (K.neg b) p) (c :: p)
  | [], _ => rfl
  | d :: p, c => by
    show K.add c (K.neg (K.mul b d)) :: lgo K b p d = K.add (K.mul (K.neg b) d) c :: addP K (mulC K (K.neg b) p) (d :: p)
    rw [lgo_eq b p d, show K.add c (K.neg (K.mul b d)) = K.add (K.mul (K.neg b) d) c by lib_ring]

theorem evM_one_mul (n : Nat) (M : Nat → Nat → R) (p : List R) (i k : Nat) :
    evM K n M (mulP K [K.one] p) i k = evM K n M p i k := by
  show evM K n M (addP K (mulC K K.one p) [K.zero]) i k = _
  rw [evM_add, evM_mulC]
  show K.add (K.mul K.one _) (K.add (K.mul K.zero (idM K i k)) (mmul (toSemi K) n M (fun _ _ => K.zero) i k)) = _
  rw [LibNormConst.mmul_zero_r]; lib_ring

theorem evM_lmul (n : Nat) (M : Nat → Nat → R) (b : R) (p : List R) (i k : Nat) :
    evM K n M (lmul K b p) i k = evM K n M (mulP K [K.neg b, K.one] p) i k := by
  show evM K n M (lgo K b p K.zero) i k = evM K n M (addP K (mulC K (K.neg b) p) (K.zero :: mulP K [K.one] p)) i k
  rw [lgo_eq, evM_add, evM_add]
  show K.add _ (K.add (K.mul K.zero (idM K i k)) (mmul (toSemi K) n M (evM K n M p) i k))
    = K.add _ (K.add (K.mul K.zero (idM K i k)) (mmul (toSemi K) n M (evM K n M (mulP K [K.one] p)) i k))
  rw [show mmul (toSemi K) n M (evM K n M (mulP K [K.one] p)) i k = mmul (toSemi K) n M (evM K n M p) i k from
    sum_ext (toSemi K) _ _ (fun j => by show K.mul (M i j) _ = K.mul (M i j) _; rw [evM_one_mul]) _]

theorem norm_lmul (n : Nat) (M : Nat → Nat → R) (b : R) (p : List R) :
    det K n (evM K n M (lmul K b p)) = K.mul (det K n (evM K n M [K.neg b, K.one])) (det K n (evM K n M p)) := by
  rw [det_ext K n _ _ (fun i k _ _ => evM_lmul K n M b p i k), norm_mul]

/-- f(b) for f = x^(n+1) + Σ a_i x^i. -/
def fval (n : Nat) (a : Nat → R) (b : R) : R :=
  K.add (pw K b (n + 1)) (sum (toSemi K) (fun i => K.mul (a i) (pw K b i)) (rng (n + 1)))

/-- **det Π_j (x − b_j)(C) = Π_j (−1)^(n+1) f(b_j).** -/
theorem norm_prodLin (n : Nat) (a : Nat → R) : ∀ bs : List R,
    det K (n + 1) (evM K (n + 1) (comp K (n + 1) a) (prodLin K bs))
      = LibResDisc.pm K (fun b => K.mul (sg K (n + 1)) (fval K n a b)) bs
  | [] => by
    show det K (n + 1) (evM K (n + 1) (comp K (n + 1) a) [K.one]) = K.one
    rw [LibNormConst.norm_const, LibFermat.pw_one]
  | b :: bs => by
    show det K (n + 1) (evM K (n + 1) (comp K (n + 1) a) (lmul K b (prodLin K bs))) = K.mul _ _
    rw [norm_lmul, norm_prodLin n a bs, norm_lin_comp]; rfl

theorem fval_ev (n : Nat) (f : List R) (hf : f.length = n + 2) (hm : cf K f (n + 1) = K.one) (b : R) :
    fval K n (cf K f) b = ev K f b := by
  rw [← sum_cf K b f (n + 2) (Nat.le_of_eq hf), sum_rng_succ (toSemi K), hm]
  show K.add (pw K b (n + 1)) _ = K.add _ (K.mul K.one (pw K b (n + 1)))
  lib_ring

/-- **det g(C_f) = ((−1)^(n+1))^k Res(f, g)** for monic f of degree n + 1 (coefficient list) and
    g = Π_(j<k)(x − b_j). -/
theorem norm_res (n : Nat) (f : List R) (hf : f.length = n + 2) (hm : cf K f (n + 1) = K.one) (bs : List R) :
    det K (n + 1) (evM K (n + 1) (comp K (n + 1) (cf K f)) (prodLin K bs))
      = K.mul (pw K (sg K (n + 1)) bs.length) (det K (bs.length + (n + 1)) (sylv K bs.length f (prodLin K bs))) := by
  rw [norm_prodLin, res_poisson K (n + 1) f hf bs]
  induction bs with
  | nil => show K.one = K.mul K.one K.one; lib_ring
  | cons b bs ih =>
    show K.mul (K.mul (sg K (n + 1)) (fval K n (cf K f) b)) (LibResDisc.pm K _ bs)
      = K.mul (K.mul (pw K (sg K (n + 1)) bs.length) (sg K (n + 1))) (K.mul (ev K f b) (prodF K f bs))
    rw [ih, fval_ev K n f hf hm b]; lib_ring

end LibNormComp

#print axioms LibNormComp.norm_lin_comp
#print axioms LibNormComp.norm_lin_comp_root
#print axioms LibNormComp.lgo_eq
#print axioms LibNormComp.evM_one_mul
#print axioms LibNormComp.evM_lmul
#print axioms LibNormComp.norm_lmul
#print axioms LibNormComp.norm_prodLin
#print axioms LibNormComp.fval_ev
#print axioms LibNormComp.norm_res
