/-
  lib/ResShiftGen.lean — T46 shared library: translation invariance of the resultant for every monic f
  (no splitting), over any commutative ring:
    Res_n(f(x + t), g(x + t)) = Res_n(f, g)     (f monic, deg g ≤ n; shifts by lib/TaylorShift.taylor)
  Route: P C_f = B P with B = C_(f_t) + t I (lib/CompSim) gives P g(C_f) = g(B) P (evM_intertwine); det P = 1
  (lib/PowShift) and lib/DetMul give det g(C_f) = det g(B); g(B) = g_t(C_(f_t)) (lib/EvMShift); both
  determinants are ± the resultants with the same sign (lib/NormResGen).
    mmul_cI_l, mmul_cI_r    (c I + X) Q and P (c I + X) entrywise
    evM_intertwine          P C = B P ⇒ P g(C) = g(B) P
    det_shift               det g(C_f) = det g_t(C_(f_t))
    res_shift_gen           the theorem
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CompSim
import lib.DetMul

namespace LibResShiftGen
open DetChain LibRing LibSum LibSemi LibMat LibDet LibPoly LibSylvRes LibTaylorShift LibPowShift LibDetCompanion
  LibDetEigOps LibAdj LibResSwap LibNormResGen

variable {R : Type} (K : CRing R) (n : Nat)

theorem mmul_cI_l (c : R) (X Q : Nat → Nat → R) (i k : Nat) (hi : i < n) :
    mmul (toSemi K) n (fun a b => K.add (K.mul c (idM K a b)) (X a b)) Q i k
      = K.add (K.mul c (Q i k)) (mmul (toSemi K) n X Q i k) := by
  refine (sum_ext (toSemi K) _ (fun j => K.add (K.mul c (K.mul (idM K i j) (Q j k))) (K.mul (X i j) (Q j k)))
    (fun j => by show K.mul (K.add (K.mul c (idM K i j)) (X i j)) (Q j k) = _; lib_ring) _).trans ?_
  refine (sum_add (toSemi K) _ _ _).trans ?_
  exact congrArg (fun z => K.add z (mmul (toSemi K) n X Q i k))
    ((mul_sum (toSemi K) c (fun j => K.mul (idM K i j) (Q j k)) (rng n)).symm.trans
      (congrArg (K.mul c) (mmul_ident_l (toSemi K) n Q hi k)))

theorem mmul_cI_r (c : R) (P X : Nat → Nat → R) (i k : Nat) (hk : k < n) :
    mmul (toSemi K) n P (fun a b => K.add (K.mul c (idM K a b)) (X a b)) i k
      = K.add (K.mul c (P i k)) (mmul (toSemi K) n P X i k) := by
  refine (sum_ext (toSemi K) _ (fun j => K.add (K.mul c (K.mul (P i j) (idM K j k))) (K.mul (P i j) (X j k)))
    (fun j => by show K.mul (P i j) (K.add (K.mul c (idM K j k)) (X j k)) = _; lib_ring) _).trans ?_
  refine (sum_add (toSemi K) _ _ _).trans ?_
  exact congrArg (fun z => K.add z (mmul (toSemi K) n P X i k))
    ((mul_sum (toSemi K) c (fun j => K.mul (P i j) (idM K j k)) (rng n)).symm.trans
      (congrArg (K.mul c) (mmul_ident_r (toSemi K) n P i hk)))

theorem mmul_zero_r (P : Nat → Nat → R) (i k : Nat) : mmul (toSemi K) n P (fun _ _ => K.zero) i k = K.zero :=
  LibResMulB.sum_none K _ n (fun j _ => by show K.mul (P i j) K.zero = K.zero; lib_ring)

theorem mmul_zero_l (P : Nat → Nat → R) (i k : Nat) : mmul (toSemi K) n (fun _ _ => K.zero) P i k = K.zero :=
  LibResMulB.sum_none K _ n (fun j _ => by show K.mul K.zero (P j k) = K.zero; lib_ring)

/-- **P C = B P ⇒ P g(C) = g(B) P** (entries < n). -/
theorem evM_intertwine (P C B : Nat → Nat → R)
    (h : ∀ i k, i < n → k < n → mmul (toSemi K) n P C i k = mmul (toSemi K) n B P i k) :
    ∀ (g : List R) (i k : Nat), i < n → k < n →
      mmul (toSemi K) n P (evM K n C g) i k = mmul (toSemi K) n (evM K n B g) P i k
  | [], i, k, _, _ => (mmul_zero_r K n P i k).trans (mmul_zero_l K n P i k).symm
  | c :: g, i, k, hi, hk => by
    show mmul (toSemi K) n P (fun a b => K.add (K.mul c (idM K a b)) (mmul (toSemi K) n C (evM K n C g) a b)) i k
      = mmul (toSemi K) n (fun a b => K.add (K.mul c (idM K a b)) (mmul (toSemi K) n B (evM K n B g) a b)) P i k
    refine (mmul_cI_r K n c P _ i k hk).trans (Eq.trans ?_ (mmul_cI_l K n c _ P i k hi).symm)
    refine congrArg (K.add (K.mul c (P i k))) ?_
    refine (mmul_assoc (toSemi K) (n := n) P C (evM K n C g) i k).symm.trans ?_
    refine (mmul_congr_l K n _ _ _ i k (fun j hj => h i j hi hj)).trans ?_
    refine (mmul_assoc (toSemi K) (n := n) B P (evM K n C g) i k).trans ?_
    refine (mmul_congr_r K n B _ _ i k (fun j hj => evM_intertwine P C B h g j k hj hk)).trans ?_
    exact (mmul_assoc (toSemi K) (n := n) B (evM K n B g) P i k).symm

theorem pw_unit_sq (s : R) (hs : K.mul s s = K.one) : ∀ k : Nat, K.mul (pw K s k) (pw K s k) = K.one
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | k + 1 => by
    have ih := pw_unit_sq s hs k
    show K.mul (K.mul (pw K s k) s) (K.mul (pw K s k) s) = K.one
    calc _ = K.mul (K.mul (pw K s k) (pw K s k)) (K.mul s s) := by lib_ring
      _ = K.one := by rw [ih, hs]; lib_ring

/-- **det g(C_f) = det g_t(C_(f_t) )** for f monic of degree m' + 1. -/
theorem det_shift (m' : Nat) (f : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one) (t : R)
    (g : List R) :
    det K (m' + 1) (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g)
      = det K (m' + 1) (evM K (m' + 1) (comp K (m' + 1) (cf K (taylor K t f))) (taylor K t g)) := by
  have hP := det_powX K (K.neg t) (m' + 1)
  have e1 := LibDetMul.det_mul K (m' + 1) (fun a b => cf K (powX K (K.neg t) a) b)
    (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g)
  have e2 := LibDetMul.det_mul K (m' + 1)
    (evM K (m' + 1) (fun a b => K.add (comp K (m' + 1) (cf K (taylor K t f)) a b) (K.mul t (idM K a b))) g)
    (fun a b => cf K (powX K (K.neg t) a) b)
  have e3 := det_ext K (m' + 1) _ _ (fun i k hi hk =>
    evM_intertwine K (m' + 1) (fun a b => cf K (powX K (K.neg t) a) b) (comp K (m' + 1) (cf K f))
      (fun a b => K.add (comp K (m' + 1) (cf K (taylor K t f)) a b) (K.mul t (idM K a b)))
      (fun i k hi hk => LibCompSim.comp_sim K m' f hf hm t i k hi hk) g i k hi hk)
  have e4 := det_ext K (m' + 1)
    (evM K (m' + 1) (fun a b => K.add (comp K (m' + 1) (cf K (taylor K t f)) a b) (K.mul t (idM K a b))) g)
    (evM K (m' + 1) (comp K (m' + 1) (cf K (taylor K t f))) (taylor K t g)) (fun i k hi _ =>
    (LibEvMShift.evM_taylor K (m' + 1) (comp K (m' + 1) (cf K (taylor K t f))) t g i k hi).symm)
  rw [hP] at e1 e2
  calc _ = K.mul K.one (det K (m' + 1) (evM K (m' + 1) (comp K (m' + 1) (cf K f)) g)) := by lib_ring
    _ = _ := e1.symm
    _ = _ := e3
    _ = K.mul (det K (m' + 1) (evM K (m' + 1)
          (fun a b => K.add (comp K (m' + 1) (cf K (taylor K t f)) a b) (K.mul t (idM K a b))) g)) K.one := e2
    _ = _ := by rw [e4]; lib_ring

/-- **Res_n(f(x + t), g(x + t)) = Res_n(f, g)** for every monic f of degree m' + 1 and deg g ≤ n. -/
theorem res_shift_gen (n m' : Nat) (f g : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (hg : g.length ≤ n + 1) (t : R) :
    det K (n + (m' + 1)) (sylv K n (taylor K t f) (taylor K t g)) = det K (n + (m' + 1)) (sylv K n f g) := by
  have hf' : (taylor K t f).length = m' + 2 := (len_taylor K t f).trans hf
  have hm' : cf K (taylor K t f) (m' + 1) = K.one := (cf_taylor_top K t f (m' + 1) hf).trans hm
  have hg' : (taylor K t g).length ≤ n + 1 := Nat.le_trans (Nat.le_of_eq (len_taylor K t g)) hg
  have a1 := norm_res_gen K n m' f g hf hm hg
  have a2 := norm_res_gen K n m' (taylor K t f) (taylor K t g) hf' hm' hg'
  have hd := det_shift K m' f hf hm t g
  rw [a1, a2] at hd
  have hsq := pw_unit_sq K (sg K (n + m')) (LibResSwap.sg_sq K (n + m')) n
  calc _ = K.mul (K.mul (pw K (sg K (n + m')) n) (pw K (sg K (n + m')) n))
          (det K (n + (m' + 1)) (sylv K n (taylor K t f) (taylor K t g))) := by rw [hsq]; lib_ring
    _ = K.mul (pw K (sg K (n + m')) n) (K.mul (pw K (sg K (n + m')) n) (det K (n + (m' + 1)) (sylv K n (taylor K t f) (taylor K t g)))) := by lib_ring
    _ = K.mul (pw K (sg K (n + m')) n) (K.mul (pw K (sg K (n + m')) n) (det K (n + (m' + 1)) (sylv K n f g))) := by rw [hd]
    _ = K.mul (K.mul (pw K (sg K (n + m')) n) (pw K (sg K (n + m')) n)) (det K (n + (m' + 1)) (sylv K n f g)) := by lib_ring
    _ = _ := by rw [hsq]; lib_ring

end LibResShiftGen

#print axioms LibResShiftGen.mmul_cI_l
#print axioms LibResShiftGen.mmul_cI_r
#print axioms LibResShiftGen.mmul_zero_r
#print axioms LibResShiftGen.mmul_zero_l
#print axioms LibResShiftGen.evM_intertwine
#print axioms LibResShiftGen.pw_unit_sq
#print axioms LibResShiftGen.det_shift
#print axioms LibResShiftGen.res_shift_gen
