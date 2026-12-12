/-
  lib/SymCharSum.lean — T46 shared library (G1815–G1819): character sums of the ℓ-th power residue symbol
  over a finite field (LibKumTower.FFData, |K^×| = ℓE, ℓ = n + 2).  χ(x)^k = (x^E)^k.

    units_pred       |K^×| = N′ + 1 and x ≠ 0 ⇒ x^(N′+1) = 1   (FFSum's Fermat hypothesis)
    sym_char_gen     ℓ ∤ k ⇒ Σ_x (x^E)^k = 0
    sym_char_sum     0 < k < ℓ ⇒ Σ_x (x^E)^k = 0
    sym_char_prod    ℓ ∤ i + j ⇒ Σ_x (x^E)^i (x^E)^j = 0
    sym_char_twist   c ≠ 0 ⇒ Σ_x ((cx)^E)^k = Σ_x (x^E)^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymSurj
import lib.SymExp
import lib.FFSum
import lib.SymFiber

namespace LibSymCharSum
open DetChain LibRing LibMod LibKumTower LibKumUnits LibSum

variable {T : Type} (G : FFData T) (n E : Nat) (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E)

include hU in
theorem units_pred : ∃ N, (erase G.dec G.K.zero G.els).length = N + 1 ∧ ∀ x, x ≠ G.K.zero → pw G.K x (N + 1) = G.K.one := by
  cases E with
  | zero =>
    exfalso
    letI := G.dec
    have hm := mem_erase G.dec G.K.zero G.one_ne (G.comp G.K.one)
    obtain ⟨L, hL⟩ := LibSymFiber.len_pos hm
    rw [hL] at hU; exact Nat.noConfusion hU
  | succ e =>
    refine ⟨(n + 2) * e + (n + 1), by rw [hU]; lib_nat, fun x hx => ?_⟩
    have := LibSymCrit.fer' G x hx
    rwa [hU, show (n + 2) * (e + 1) = (n + 2) * e + (n + 1) + 1 by lib_nat] at this

include hU in
/-- **ℓ ∤ k ⇒ Σ_x χ(x)^k = 0.** -/
theorem sym_char_gen (k : Nat) (hk : ¬ ∃ c, k = (n + 2) * c) :
    sum (toSemi G.K) (fun x => pw G.K (pw G.K x E) k) G.els = G.K.zero := by
  letI := G.dec
  obtain ⟨g, hg, ho, _⟩ := LibSymCrit.ff_prim_root G
  obtain ⟨h1, h2⟩ := LibSymSurj.gen_sym_ord G n E hU g ho
  obtain ⟨N, _, hfer⟩ := units_pred G n E hU
  have hne : pw G.K (pw G.K g E) k ≠ G.K.one := fun e => hk ((LibSymExp.zeta_triv G.K n _ h1 h2 k).1 e)
  have e : sum (toSemi G.K) (fun x => pw G.K (pw G.K x E) k) G.els = sum (toSemi G.K) (fun x => pw G.K x (E * k)) G.els :=
    sum_ext_mem (toSemi G.K) _ _ G.els (fun x _ => (LibEuler.pw_mul_r G.K x E k).symm)
  rw [e]
  refine LibFFSum.powsum_nontriv G.K G.nozd G.els G.dist G.comp N hfer (E * k) g hg ?_
  rw [LibEuler.pw_mul_r]; exact hne

include hU in
theorem sym_char_sum (k : Nat) (hk0 : 0 < k) (hk : k < n + 2) :
    sum (toSemi G.K) (fun x => pw G.K (pw G.K x E) k) G.els = G.K.zero := by
  refine sym_char_gen G n E hU k (fun ⟨c, hc⟩ => ?_)
  cases c with
  | zero => rw [hc] at hk0; exact Nat.lt_irrefl 0 hk0
  | succ c' =>
    rw [hc] at hk
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_left (n + 2) ((n + 2) * c')) hk)

include hU in
/-- **Orthogonality.** -/
theorem sym_char_prod (i j : Nat) (hk : ¬ ∃ c, i + j = (n + 2) * c) :
    sum (toSemi G.K) (fun x => G.K.mul (pw G.K (pw G.K x E) i) (pw G.K (pw G.K x E) j)) G.els = G.K.zero := by
  have e : sum (toSemi G.K) (fun x => G.K.mul (pw G.K (pw G.K x E) i) (pw G.K (pw G.K x E) j)) G.els
      = sum (toSemi G.K) (fun x => pw G.K (pw G.K x E) (i + j)) G.els :=
    sum_ext_mem (toSemi G.K) _ _ G.els (fun x _ => (LibEuler.pw_add_r G.K _ i j).symm)
  rw [e]; exact sym_char_gen G n E hU (i + j) hk

include hU in
/-- **Multiplicative shift invariance.** -/
theorem sym_char_twist (c : T) (hc : c ≠ G.K.zero) (k : Nat) :
    sum (toSemi G.K) (fun x => pw G.K (pw G.K (G.K.mul c x) E) k) G.els
      = sum (toSemi G.K) (fun x => pw G.K (pw G.K x E) k) G.els := by
  letI := G.dec
  obtain ⟨N, _, hfer⟩ := units_pred G n E hU
  exact LibFFSum.sum_unit G.K G.els G.dist G.comp N hfer c hc (fun y => pw G.K (pw G.K y E) k)

end LibSymCharSum

#print axioms LibSymCharSum.units_pred
#print axioms LibSymCharSum.sym_char_gen
#print axioms LibSymCharSum.sym_char_sum
#print axioms LibSymCharSum.sym_char_prod
#print axioms LibSymCharSum.sym_char_twist
