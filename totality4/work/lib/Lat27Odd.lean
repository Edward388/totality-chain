/-
  lib/Lat27Odd.lean — T46 shared library (G1093d): the 27a lattice sum regrouped (agent1 OPEN 27a-eta, lattice side).

  q^e = 0 for e > r, r < n, x = 3s+1, y = 3w:
    odd_part   Σ_{|v|≤n}Σ_{|s|≤n} (3s+1) q^{e27(s,2v+1)} = q⁷ · Σ_{|s|≤2n}(6s−1)q^{3s(3s−1)} · Σ_{i<n} q^{27i(i+1)}
    lat27      Σ_{|s|≤n} Σ_{|w|≤2n} x·q^{x²−xy+y²} = A1·Σ_v q^{27v²} + q⁷·Σ_s(6s−1)q^{3s(3s−1)}·Σ_{i<n} q^{27i(i+1)}
  i.e. Σ_{x≡1, y≡0 (3)} x q^{x²−xy+y²} = A1(q)·θ(q²⁷) + T₂ with T₂ = q⁷·Σ(6s−1)q^{9s²−3s}·ψ(q⁵⁴) (agent1's decomposition, exact, no ½).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Lat27Split

namespace LibLat27Odd
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibZMod2 LibQuintTerm LibQuintSplit LibCastZ LibLat27Term LibLat27Split

variable {R : Type} (K : CRing R) (q : R) (r : Nat) (hP : ∀ e, r < e → pw K q e = K.zero)

include hP in
theorem odd_part (n : Nat) (hn : r < n) :
    zs K (fun v => zs K (fun s => L27 K q s (2 * v + 1)) n) n = K.mul (pw K q 7) (K.mul (S6m K q n) (psi27 K q n)) := by
  have hz : pw K q (27 * prN (Int.ofNat n)) = K.zero :=
    hP _ (Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_mul_of_pos_right n (Nat.succ_pos n)) (Nat.le_mul_of_pos_left _ (by decide))))
  have step1 : zs K (fun v => zs K (fun s => L27 K q s (2 * v + 1)) n) n
      = zs K (fun v => zs K (fun s => K.mul (castZ K (3 * s + 3 * v + 1)) (K.mul (pw K q (od27 s)) (K.mul (pw K q (27 * prN v)) (pw K q 7)))) (n + n)) n := by
    unfold zs
    refine sum_ext_mem (toSemi K) _ _ _ (fun i hi => ?_)
    have h := shift_t K (fun s => L27 K q s (2 * (Int.ofNat i - Int.ofNat n) + 1)) n (suppS K q r hP n hn _) i (Nat.le_of_lt_succ (LibBinom.mem_rng hi))
    unfold zs at h
    exact h.trans (sum_ext (toSemi K) _ _ (fun x => L27_odd K q _ _) _)
  rw [step1, zs_swap K (fun v s => K.mul (castZ K (3 * s + 3 * v + 1)) (K.mul (pw K q (od27 s)) (K.mul (pw K q (27 * prN v)) (pw K q 7)))) n (n + n)]
  unfold S6m psi27
  unfold zs
  refine Eq.trans (sum_ext (toSemi K) _ _ (fun x => ?_) _) ((mul_sum (toSemi K) _ _ _).symm.trans (congrArg (K.mul (pw K q 7)) (sum_mul (toSemi K) _ _ _).symm))
  have ho := odd_inner K q n hz (Int.ofNat x - Int.ofNat (n + n))
  unfold zs psi27 at ho
  show sum (toSemi K) (fun i => K.mul (castZ K (3 * (Int.ofNat x - Int.ofNat (n + n)) + 3 * (Int.ofNat i - Int.ofNat n) + 1))
      (K.mul (pw K q (od27 (Int.ofNat x - Int.ofNat (n + n)))) (K.mul (pw K q (27 * prN (Int.ofNat i - Int.ofNat n))) (pw K q 7)))) (rng (n + n + 1))
    = K.mul (pw K q 7) (K.mul (K.mul (castZ K (6 * (Int.ofNat x - Int.ofNat (n + n)) - 1)) (pw K q (od27 (Int.ofNat x - Int.ofNat (n + n)))))
        (sum (toSemi K) (fun i => pw K q (27 * prN (Int.ofNat i))) (rng n)))
  have e1 : sum (toSemi K) (fun i => K.mul (castZ K (3 * (Int.ofNat x - Int.ofNat (n + n)) + 3 * (Int.ofNat i - Int.ofNat n) + 1))
      (K.mul (pw K q (od27 (Int.ofNat x - Int.ofNat (n + n)))) (K.mul (pw K q (27 * prN (Int.ofNat i - Int.ofNat n))) (pw K q 7)))) (rng (n + n + 1))
      = K.mul (K.mul (pw K q (od27 (Int.ofNat x - Int.ofNat (n + n)))) (pw K q 7))
          (sum (toSemi K) (fun i => K.mul (castZ K (3 * (Int.ofNat x - Int.ofNat (n + n)) + 3 * (Int.ofNat i - Int.ofNat n) + 1)) (pw K q (27 * prN (Int.ofNat i - Int.ofNat n)))) (rng (n + n + 1))) :=
    Eq.trans (sum_ext (toSemi K) _ _ (fun i => by show K.mul _ (K.mul _ (K.mul _ _)) = K.mul (K.mul _ _) (K.mul _ _); lib_ring) _) (mul_sum (toSemi K) _ _ _).symm
  rw [e1, ho]
  lib_ring

include hP in
/-- **The 27a lattice sum regrouped** (agent1's decomposition, exact). -/
theorem lat27 (n : Nat) (hn : r < n) :
    zs K (fun s => zs K (fun w => L27 K q s w) (2 * n)) n
      = K.add (K.mul (A1w K q n) (th27 K q n)) (K.mul (pw K q 7) (K.mul (S6m K q n) (psi27 K q n))) := by
  rw [zs_swap K (fun s w => L27 K q s w) n (2 * n), zs_mod2 K _ n (suppW K q r hP n hn), even_part K q r hP n hn, odd_part K q r hP n hn]

end LibLat27Odd

#print axioms LibLat27Odd.odd_part
#print axioms LibLat27Odd.lat27
