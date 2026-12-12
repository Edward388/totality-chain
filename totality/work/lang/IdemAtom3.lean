/-
  lang/IdemAtom3 — T49 (Kummer step, abstract): **a nonzero idempotent orthogonal to its φ-conjugates**. Let φ be a ring
  endomorphism of E with φ^n = id, n = j' + 2 prime, whose only fixed idempotents are 0 and 1. If e is an idempotent,
  e ≠ 0, 1, then the greedy atom u of lang/IdemAtom1 satisfies u·φ^k(u) = 0 for 0 < k < n: otherwise the pattern
  i ↦ [u φ^i(e) = u] is invariant under the shift by k, hence constant (k is invertible mod n), and lang/IdemAtom2
  gives e = 1 or 1 − e = 1.
    it_period, it_md, transport, transport0, shift_iff, shift_n, reach, atom_orth
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.IdemAtom2
import lang.ZMod
import lib.Semi

namespace IdemAtom3

open FTAChain ZMod DetChain FiniteRecChain IdemAtom1 IdemAtom2

variable {S : Type} (E : CRing S) (phi : S → S)

theorem it_period (j' : Nat) (hper : ∀ a, it phi (j' + 1 + 1) a = a) (a : Nat) (x : S) :
    ∀ q, it phi (a + q * (j' + 1 + 1)) x = it phi a x
  | 0 => by rw [Nat.zero_mul, Nat.add_zero]
  | q + 1 => by
    rw [show a + (q + 1) * (j' + 1 + 1) = (j' + 1 + 1) + (a + q * (j' + 1 + 1)) by lib_nat, it_comp, hper,
      it_period j' hper a x q]

theorem it_md (j' : Nat) (hper : ∀ a, it phi (j' + 1 + 1) a = a) (n : Nat) (x : S) :
    it phi n x = it phi (md (j' + 1) n) x := by
  match md_spec (j' + 1) n with
  | ⟨q, hq⟩ =>
    calc it phi n x = it phi (md (j' + 1) n + q * (j' + 1 + 1)) x := by rw [← hq]
      _ = it phi (md (j' + 1) n) x := it_period phi j' hper _ x q

theorem transport (H : Endo E phi) (j' : Nat) (hper : ∀ a, it phi (j' + 1 + 1) a = a) (u g : S) (i jj : Zp (j' + 1))
    (h : E.mul u (it phi i.val g) = u) :
    E.mul (it phi jj.val u) (it phi ((ring (j' + 1)).add i jj).val g) = it phi jj.val u := by
  have h2 := congrArg (it phi jj.val) h
  rw [it_mul E phi H, ← it_comp, it_md phi j' hper (i.val + jj.val)] at h2
  exact h2

theorem transport0 (H : Endo E phi) (j' : Nat) (hper : ∀ a, it phi (j' + 1 + 1) a = a) (u g : S) (i jj : Zp (j' + 1))
    (h : E.mul u (it phi i.val g) = E.zero) :
    E.mul (it phi jj.val u) (it phi ((ring (j' + 1)).add i jj).val g) = E.zero := by
  have h2 := congrArg (it phi jj.val) h
  rw [it_mul E phi H, ← it_comp, it_md phi j' hper (i.val + jj.val), it_zero E phi H] at h2
  exact h2

variable [DecidableEq S]

theorem shift_iff (H : Endo E phi) (j' : Nat) (hper : ∀ a, it phi (j' + 1 + 1) a = a) (e u : S)
    (hat : ∀ i, i < j' + 1 + 1 → (E.mul u (it phi i e) = u ∨ E.mul u (it phi i e) = E.zero))
    (jj : Zp (j' + 1)) (hne : E.mul u (it phi jj.val u) ≠ E.zero) (i : Zp (j' + 1)) :
    (E.mul u (it phi i.val e) = u) ↔ (E.mul u (it phi ((ring (j' + 1)).add i jj).val e) = u) := by
  constructor
  · intro hi
    by_cases h2 : E.mul u (it phi ((ring (j' + 1)).add i jj).val e) = u
    · exact h2
    · exfalso
      have hz := (hat _ ((ring (j' + 1)).add i jj).property).resolve_left h2
      have ht := transport E phi H j' hper u e i jj hi
      apply hne
      calc E.mul u (it phi jj.val u)
          = E.mul u (E.mul (it phi jj.val u) (it phi ((ring (j' + 1)).add i jj).val e)) := by rw [ht]
        _ = E.mul (E.mul u (it phi ((ring (j' + 1)).add i jj).val e)) (it phi jj.val u) := by lib_ring
        _ = E.zero := by rw [hz]; lib_ring
  · intro hi2
    by_cases h1 : E.mul u (it phi i.val e) = u
    · exact h1
    · exfalso
      have hz := (hat _ i.property).resolve_left h1
      have ht := transport0 E phi H j' hper u e i jj hz
      apply hne
      calc E.mul u (it phi jj.val u)
          = E.mul (E.mul u (it phi ((ring (j' + 1)).add i jj).val e)) (it phi jj.val u) := by rw [hi2]
        _ = E.mul u (E.mul (it phi jj.val u) (it phi ((ring (j' + 1)).add i jj).val e)) := by lib_ring
        _ = E.zero := by rw [ht]; lib_ring

theorem shift_n (H : Endo E phi) (j' : Nat) (hper : ∀ a, it phi (j' + 1 + 1) a = a) (e u : S)
    (hat : ∀ i, i < j' + 1 + 1 → (E.mul u (it phi i e) = u ∨ E.mul u (it phi i e) = E.zero))
    (jj : Zp (j' + 1)) (hne : E.mul u (it phi jj.val u) ≠ E.zero) (i : Zp (j' + 1)) :
    ∀ n, (E.mul u (it phi i.val e) = u) ↔
      (E.mul u (it phi ((ring (j' + 1)).add i (Frobenius.nsm (ring (j' + 1)) n jj)).val e) = u)
  | 0 => by
    have e0 : (ring (j' + 1)).add i (ring (j' + 1)).zero = i := by lib_ring
    exact Iff.of_eq (congrArg (fun z : Zp (j' + 1) => E.mul u (it phi z.val e) = u) e0.symm)
  | n + 1 => by
    have h := shift_iff E phi H j' hper e u hat jj hne ((ring (j' + 1)).add i (Frobenius.nsm (ring (j' + 1)) n jj))
    have e1 : (ring (j' + 1)).add ((ring (j' + 1)).add i (Frobenius.nsm (ring (j' + 1)) n jj)) jj
        = (ring (j' + 1)).add i ((ring (j' + 1)).add (Frobenius.nsm (ring (j' + 1)) n jj) jj) := by lib_ring
    exact (shift_n H j' hper e u hat jj hne i n).trans
      (h.trans (Iff.of_eq (congrArg (fun z : Zp (j' + 1) => E.mul u (it phi z.val e) = u) e1)))

theorem reach (j' : Nat) (hpr : ∀ d, Dv d (j' + 1 + 1) → d = 1 ∨ d = j' + 1 + 1) (jj : Zp (j' + 1))
    (hjj : jj ≠ (ring (j' + 1)).zero) (tgt : Zp (j' + 1)) :
    ∃ n, (ring (j' + 1)).add (ring (j' + 1)).zero (Frobenius.nsm (ring (j' + 1)) n jj) = tgt := by
  have hinv := ZMod.inv_exists j' hpr jj hjj
  refine ⟨((ring (j' + 1)).mul tgt (Frobenius.pw (ring (j' + 1)) jj j')).val, ?_⟩
  rw [Frobenius.nsm_eq_mul (ring (j' + 1)), every_elem]
  calc (ring (j' + 1)).add (ring (j' + 1)).zero
        ((ring (j' + 1)).mul ((ring (j' + 1)).mul tgt (Frobenius.pw (ring (j' + 1)) jj j')) jj)
      = (ring (j' + 1)).mul tgt ((ring (j' + 1)).mul (Frobenius.pw (ring (j' + 1)) jj j') jj) := by lib_ring
    _ = (ring (j' + 1)).mul tgt (ring (j' + 1)).one := by rw [hinv]
    _ = tgt := by lib_ring

/-- **A nonzero idempotent orthogonal to its conjugates.** -/
theorem atom_orth (H : Endo E phi) (h10 : E.one ≠ E.zero) (j' : Nat) (hper : ∀ a, it phi (j' + 1 + 1) a = a)
    (hfixid : ∀ f, phi f = f → E.mul f f = f → f = E.zero ∨ f = E.one)
    (hpr : ∀ d, Dv d (j' + 1 + 1) → d = 1 ∨ d = j' + 1 + 1)
    (e : S) (he : E.mul e e = e) (he0 : e ≠ E.zero) (he1 : e ≠ E.one) :
    ∃ u, u ≠ E.zero ∧ E.mul u u = u ∧ ∀ k, 0 < k → k < j' + 1 + 1 → E.mul u (it phi k u) = E.zero := by
  match gr_spec E phi H h10 e he (j' + 1 + 1) with
  | ⟨hu0, huu, hat⟩ =>
    refine ⟨gr E phi e (j' + 1 + 1), hu0, huu, fun k hk0 hk => ?_⟩
    by_cases hne : E.mul (gr E phi e (j' + 1 + 1)) (it phi k (gr E phi e (j' + 1 + 1))) = E.zero
    · exact hne
    · exfalso
      have hkv : (mk (j' + 1) k).val = k := md_small (j' + 1) k hk
      have hne' : E.mul (gr E phi e (j' + 1 + 1)) (it phi (mk (j' + 1) k).val (gr E phi e (j' + 1 + 1))) ≠ E.zero := by
        rw [hkv]; exact hne
      have hjj : mk (j' + 1) k ≠ (ring (j' + 1)).zero := fun h => by
        have h0 : (mk (j' + 1) k).val = 0 := congrArg Subtype.val h
        rw [hkv] at h0
        rw [h0] at hk0
        exact Nat.lt_irrefl 0 hk0
      have key : ∀ tgt : Zp (j' + 1),
          (E.mul (gr E phi e (j' + 1 + 1)) (it phi ((ring (j' + 1)).zero).val e) = gr E phi e (j' + 1 + 1)) ↔
          (E.mul (gr E phi e (j' + 1 + 1)) (it phi tgt.val e) = gr E phi e (j' + 1 + 1)) := fun tgt =>
        match reach j' hpr (mk (j' + 1) k) hjj tgt with
        | ⟨n, hn⟩ => by
          have h := shift_n E phi H j' hper e _ hat (mk (j' + 1) k) hne' (ring (j' + 1)).zero n
          rw [hn] at h
          exact h
      by_cases h0 : E.mul (gr E phi e (j' + 1 + 1)) (it phi ((ring (j' + 1)).zero).val e) = gr E phi e (j' + 1 + 1)
      · have hall : ∀ i, i < j' + 1 + 1 → E.mul (gr E phi e (j' + 1 + 1)) (it phi i e) = gr E phi e (j' + 1 + 1) :=
          fun i hi => by
            have h1 := (key (mk (j' + 1) i)).mp h0
            rw [show (mk (j' + 1) i).val = i from md_small (j' + 1) i hi] at h1
            exact h1
        exact he1 (g_one E phi H j' hper hfixid e he _ hu0 hall)
      · have hidem : E.mul (E.add E.one (E.neg e)) (E.add E.one (E.neg e)) = E.add E.one (E.neg e) := by
          calc E.mul (E.add E.one (E.neg e)) (E.add E.one (E.neg e))
              = E.add (E.add E.one (E.neg (E.add e e))) (E.mul e e) := by lib_ring
            _ = E.add (E.add E.one (E.neg (E.add e e))) e := by rw [he]
            _ = E.add E.one (E.neg e) := by lib_ring
        have hall : ∀ i, i < j' + 1 + 1 →
            E.mul (gr E phi e (j' + 1 + 1)) (it phi i (E.add E.one (E.neg e))) = gr E phi e (j' + 1 + 1) := fun i hi => by
          have hnf : ¬ (E.mul (gr E phi e (j' + 1 + 1)) (it phi i e) = gr E phi e (j' + 1 + 1)) := fun hf =>
            h0 ((key (mk (j' + 1) i)).mpr (by
              rw [show (mk (j' + 1) i).val = i from md_small (j' + 1) i hi]
              exact hf))
          have hz := (hat i hi).resolve_left hnf
          rw [it_add E phi H, it_one E phi H, it_neg E phi H]
          calc E.mul (gr E phi e (j' + 1 + 1)) (E.add E.one (E.neg (it phi i e)))
              = E.add (gr E phi e (j' + 1 + 1)) (E.neg (E.mul (gr E phi e (j' + 1 + 1)) (it phi i e))) := by lib_ring
            _ = gr E phi e (j' + 1 + 1) := by rw [hz]; lib_ring
        have hg1 := g_one E phi H j' hper hfixid (E.add E.one (E.neg e)) hidem _ hu0 hall
        apply he0
        calc e = E.add E.one (E.neg (E.add E.one (E.neg e))) := by lib_ring
          _ = E.add E.one (E.neg E.one) := by rw [hg1]
          _ = E.zero := by lib_ring

end IdemAtom3

#print axioms IdemAtom3.it_period
#print axioms IdemAtom3.it_md
#print axioms IdemAtom3.transport
#print axioms IdemAtom3.transport0
#print axioms IdemAtom3.shift_iff
#print axioms IdemAtom3.shift_n
#print axioms IdemAtom3.reach
#print axioms IdemAtom3.atom_orth
