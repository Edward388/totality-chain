/-
  lib/RootPsum.lean — T46 shared library, cycle 418 (G82): with distinct roots, tr C^k = Σ r_i^k.

  Field (nonzero elements invertible), C = LibCompanion.comp c n, N = n + 1, r_0, …, r_n distinct roots of p
  (p(x) = x^{n+1} + Σ_{i≤n} c_i x^i):
    W i j = r_i^j                  (Vandermonde; rows = left eigenvectors)
    WC        (W C)_{ij} = r_i W_{ij}               (CompanionEig.eig_T)
    WCk       (W C^k)_{ij} = r_i^k W_{ij}
    tr_roots  tr C^k = Σ_{i≤n} r_i^k
  (W has det ≠ 0 (VandDet.vand_ne), so the adjugate gives a two-sided inverse G; C^k = G (W C^k), tr(G E) = tr(E G).)
  Lean 4 core only, no axioms.
-/
import lib.PsumDetermine

namespace LibRootPsum
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion

variable {R : Type} (K : CRing R)

def W (r : Nat → R) : Nat → Nat → R := fun i j => pw K (r i) j

variable (c : Nat → R) (n : Nat) (r : Nat → R)
  (hroot : ∀ i, i < n + 1 → K.add (pw K (r i) (n + 1)) (sum (toSemi K) (fun l => K.mul (c l) (pw K (r i) l)) (rng (n + 1))) = K.zero)

include hroot in
theorem WC (i j : Nat) (hi : i < n + 1) (hj : j < n + 1) :
    mmul (toSemi K) (n + 1) (W K r) (comp K c n) i j = K.mul (r i) (W K r i j) := by
  show sum (toSemi K) (fun l => K.mul (pw K (r i) l) (comp K c n l j)) (rng (n + 1)) = _
  rw [sum_ext (toSemi K) _ (fun l => K.mul (comp K c n l j) (pw K (r i) l)) (fun l => K.mul_comm _ _)]
  exact LibCompanionEig.eig_T K c n (r i) (hroot i hi) j hj

include hroot in
theorem WCk : ∀ k i j, i < n + 1 → j < n + 1 →
    mmul (toSemi K) (n + 1) (W K r) (mpow (toSemi K) (n + 1) (comp K c n) k) i j = K.mul (pw K (r i) k) (W K r i j)
  | 0, i, j, _, hj => by
    show mmul (toSemi K) (n + 1) (W K r) (ident (toSemi K)) i j = _
    refine Eq.trans (mmul_ident_r (toSemi K) (n + 1) (W K r) i hj) ?_
    show W K r i j = K.mul K.one (W K r i j); lib_ring
  | k + 1, i, j, hi, hj => by
    show mmul (toSemi K) (n + 1) (W K r) (mmul (toSemi K) (n + 1) (mpow (toSemi K) (n + 1) (comp K c n) k) (comp K c n)) i j = _
    refine Eq.trans (mmul_assoc (toSemi K) (n + 1) (W K r) (mpow (toSemi K) (n + 1) (comp K c n) k) (comp K c n) i j).symm ?_
    refine Eq.trans (LibAdj.mmul_congr_l K (n + 1) _ (fun a b => K.mul (pw K (r a) k) (W K r a b)) (comp K c n) i j
      (fun l hl => WCk k i l hi hl)) ?_
    have e : mmul (toSemi K) (n + 1) (fun a b => K.mul (pw K (r a) k) (W K r a b)) (comp K c n) i j
        = K.mul (pw K (r i) k) (mmul (toSemi K) (n + 1) (W K r) (comp K c n) i j) := by
      show sum (toSemi K) (fun l => K.mul (K.mul (pw K (r i) k) (W K r i l)) (comp K c n l j)) (rng (n + 1)) = _
      refine Eq.trans ?_ (mul_sum (toSemi K) (pw K (r i) k) (fun l => K.mul (W K r i l) (comp K c n l j)) (rng (n + 1))).symm
      exact sum_ext (toSemi K) _ _ (fun l => by show K.mul (K.mul _ _) _ = K.mul _ (K.mul _ _); lib_ring) _
    rw [e, WC K c n r hroot i j hi hj]
    show _ = K.mul (K.mul (pw K (r i) k) (r i)) _; lib_ring

theorem scaled (A : Nat → Nat → R) (d' : R) (B : Nat → Nat → R) (i k : Nat) :
    mmul (toSemi K) (n + 1) (fun a b => K.mul d' (A a b)) B i k = K.mul d' (mmul (toSemi K) (n + 1) A B i k) := by
  show sum (toSemi K) (fun l => K.mul (K.mul d' (A i l)) (B l k)) (rng (n + 1)) = _
  refine Eq.trans ?_ (mul_sum (toSemi K) d' (fun l => K.mul (A i l) (B l k)) (rng (n + 1))).symm
  exact sum_ext (toSemi K) _ _ (fun l => by show K.mul (K.mul _ _) _ = K.mul _ (K.mul _ _); lib_ring) _

include hroot in
/-- **Distinct roots r_0, …, r_n ⇒ tr C^k = Σ_i r_i^k.** -/
theorem tr_roots (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (hdist : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → r i ≠ r j) (k : Nat) :
    trace (toSemi K) (n + 1) (mpow (toSemi K) (n + 1) (comp K c n) k)
      = sum (toSemi K) (fun i => pw K (r i) k) (rng (n + 1)) := by
  have ⟨d', hd'⟩ := hinv _ (LibVandDet.vand_ne K hK h10 (n + 1) r hdist)
  have hdW : K.mul (det K (n + 1) (W K r)) d' = K.one := hd'
  let G : Nat → Nat → R := fun a b => K.mul d' (LibAdj.adj K (n + 1) (W K r) a b)
  have hGW : ∀ i l, i < n + 1 → l < n + 1 → mmul (toSemi K) (n + 1) G (W K r) i l = idM K i l := by
    intro i l hi hl
    rw [scaled K n, LibAdj.adj_left K (n + 1) (W K r) d' hdW i l hi hl]
    rw [show K.mul d' (K.mul (idM K i l) (det K (n + 1) (W K r))) = K.mul (idM K i l) (K.mul (det K (n + 1) (W K r)) d') by lib_ring,
      hdW]; lib_ring
  have hWG : ∀ i l, i < n + 1 → l < n + 1 → mmul (toSemi K) (n + 1) (W K r) G i l = idM K i l :=
    fun i l hi hl => LibAdj.inv_right K (n + 1) (W K r) d' hdW i l hi hl
  let E : Nat → Nat → R := fun a b => K.mul (pw K (r a) k) (W K r a b)
  have step1 : trace (toSemi K) (n + 1) (mpow (toSemi K) (n + 1) (comp K c n) k)
      = trace (toSemi K) (n + 1) (mmul (toSemi K) (n + 1) G E) := by
    apply sum_ext_mem (toSemi K); intro i hi
    have hi' := LibBinom.mem_rng hi
    show mpow (toSemi K) (n + 1) (comp K c n) k i i = mmul (toSemi K) (n + 1) G E i i
    refine Eq.trans (mmul_ident_l (toSemi K) (n + 1) _ hi' i).symm ?_
    refine Eq.trans (LibAdj.mmul_congr_l K (n + 1) _ (mmul (toSemi K) (n + 1) G (W K r)) _ i i
      (fun l hl => (hGW i l hi' hl).symm)) ?_
    refine Eq.trans (mmul_assoc (toSemi K) (n + 1) G (W K r) _ i i) ?_
    exact LibAdj.mmul_congr_r K (n + 1) G _ E i i (fun l hl => WCk K c n r hroot k l i hl hi')
  rw [step1]
  refine Eq.trans (trace_comm (toSemi K) (n + 1) G E) ?_
  apply sum_ext_mem (toSemi K); intro i hi
  have hi' := LibBinom.mem_rng hi
  show mmul (toSemi K) (n + 1) E G i i = pw K (r i) k
  have e2 : mmul (toSemi K) (n + 1) E G i i = K.mul (pw K (r i) k) (mmul (toSemi K) (n + 1) (W K r) G i i) := by
    show sum (toSemi K) (fun l => K.mul (K.mul (pw K (r i) k) (W K r i l)) (G l i)) (rng (n + 1)) = _
    refine Eq.trans ?_ (mul_sum (toSemi K) (pw K (r i) k) (fun l => K.mul (W K r i l) (G l i)) (rng (n + 1))).symm
    exact sum_ext (toSemi K) _ _ (fun l => by show K.mul (K.mul _ _) _ = K.mul _ (K.mul _ _); lib_ring) _
  rw [e2, hWG i i hi' hi']
  show K.mul _ (indK (toSemi K) (decide (i = i))) = _
  rw [decide_eq_true rfl]; show K.mul _ K.one = _; lib_ring

end LibRootPsum

#print axioms LibRootPsum.WC
#print axioms LibRootPsum.WCk
#print axioms LibRootPsum.tr_roots

#print axioms LibRootPsum.scaled
