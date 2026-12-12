/-
  lang/CMult — T51 / G4 (b1) at all n, sw1b: **the conic count C(N) = #{(a, b) ∈ (ℤ/N)² : a² + ab + 3b² + 1 ≡ 0} is
  multiplicative**: C(pq) = C(p) C(q) for coprime p = m + 1, q = n + 1 (M + 1 = pq), through the Chinese remainder
  bijection of lang/CRTZp on pairs and lang/Reindex2.
    complete_pairs   the product of complete lists is complete
    md_nf            the norm form is compatible with reduction
    ind_split        [pq | z] = [p | z] [q | z]
    c_mult           C(pq) = C(p) C(q)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CRTZp
import lang.ConvMult
import lang.Reindex2
import lang.CMInert
import lib.IntRing

namespace CMult

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain ZMod DivSplit CRTZp
open ConvMult (dpos dneg delta_pair pairs sumK_pairs)

local notation "Z" => LibInt.intR

/-- Product of complete lists is complete. -/
theorem complete_pairs {A B : Type} [DecidableEq A] [DecidableEq B] (gs : List A) (hs : List B)
    (hg : Complete Z gs) (hh : Complete Z hs) : Complete Z (pairs gs hs) := fun z => by
  rw [sumK_pairs]
  have e : sumK Z (fun a => sumK Z (fun b => delta Z (a, b) z) hs) gs
      = sumK Z (fun a => (Z).mul (delta Z a z.1) (sumK Z (fun b => delta Z b z.2) hs)) gs :=
    sumK_ext Z _ _ (fun a => by rw [mul_sumK]; exact sumK_ext Z _ _ (fun b => delta_pair (a, b) z) _) _
  rw [e, sumK_ext Z _ _ (fun a => by rw [hh z.2]), ← sumK_mul, hg z.1]; lib_ring

def nf (a b : Nat) : Nat := a * a + a * b + 3 * (b * b) + 1

theorem cong_add (k a a' b b' : Nat) (ha : md k a = md k a') (hb : md k b = md k b') : md k (a + b) = md k (a' + b') := by
  rw [md_add2, ha, hb, ← md_add2]

theorem cong_mul (k a a' b b' : Nat) (ha : md k a = md k a') (hb : md k b = md k b') : md k (a * b) = md k (a' * b') := by
  rw [md_mul2, ha, hb, ← md_mul2]

theorem md_nf (k a b : Nat) : md k (nf a b) = md k (nf (md k a) (md k b)) := by
  have ha : md k a = md k (md k a) := (md_idem k a).symm
  have hb : md k b = md k (md k b) := (md_idem k b).symm
  unfold nf
  apply cong_add k _ _ 1 1 _ rfl
  apply cong_add k _ _ _ _ _ (cong_mul k 3 3 _ _ rfl (cong_mul k _ _ _ _ hb hb))
  exact cong_add k _ _ _ _ (cong_mul k _ _ _ _ ha ha) (cong_mul k _ _ _ _ ha hb)

def ind (k x : Nat) : Int := if md k x = 0 then 1 else 0

theorem ind_split (m n M : Nat) (hM : M + 1 = (m + 1) * (n + 1)) (hc : Cop (m + 1) (n + 1)) (z : Nat) :
    ind M z = (Z).mul (ind m z) (ind n z) := by
  unfold ind
  by_cases h : md M z = 0
  · have h1 : md m z = 0 := by rw [← md_md m n M hM z, h] <;> rfl
    have h2 : md n z = 0 := by rw [← md_md' m n M hM z, h] <;> rfl
    rw [ite_pos' _ _ h, ite_pos' _ _ h1, ite_pos' _ _ h2] <;> rfl
  · have hn : ¬ (md m z = 0 ∧ md n z = 0) := fun ⟨h1, h2⟩ => h (by
      apply inj m n M hM hc (md M z) 0 (md_lt M z) (Nat.zero_lt_succ M)
      · rw [md_md m n M hM, h1] <;> rfl
      · rw [md_md' m n M hM, h2] <;> rfl)
    rw [ite_neg' _ _ h]
    by_cases h1 : md m z = 0
    · have h2 : ¬ md n z = 0 := fun h2 => hn ⟨h1, h2⟩
      rw [ite_neg' _ _ h2]
      show (0 : Int) = (if md m z = 0 then (1 : Int) else 0) * 0
      lib_int
    · rw [ite_neg' _ _ h1]
      show (0 : Int) = 0 * (if md n z = 0 then (1 : Int) else 0)
      lib_int

/-- C(N), N = k + 1, over the complete list of pairs of ℤ/N. -/
def C (k : Nat) : Int :=
  sumK Z (fun w : Zp k × Zp k => ind k (nf w.1.val w.2.val)) (pairs (CMInert.allZ k (k + 1)) (CMInert.allZ k (k + 1)))

theorem complete_Z (k : Nat) : Complete Z (CMInert.allZ k (k + 1)) := CMInert.complete_allZ k Z

/-- **C is multiplicative.** -/
theorem c_mult (m n M : Nat) (hM : M + 1 = (m + 1) * (n + 1)) (hc : Cop (m + 1) (n + 1)) : C M = (Z).mul (C m) (C n) := by
  obtain ⟨B, hB⟩ := inv_nat m n hc
  obtain ⟨B', hB'⟩ := inv_nat n m (fun d d1 d2 => hc d d2 d1)
  -- the bijection on pairs
  let Φ : Zp M × Zp M → (Zp m × Zp m) × (Zp n × Zp n) := fun w =>
    (((phi m n M w.1).1, (phi m n M w.2).1), ((phi m n M w.1).2, (phi m n M w.2).2))
  let Ψ : (Zp m × Zp m) × (Zp n × Zp n) → Zp M × Zp M := fun v =>
    (psi m n M B B' (v.1.1, v.2.1), psi m n M B B' (v.1.2, v.2.2))
  have hΨΦ : ∀ w, Ψ (Φ w) = w := fun w => by
    apply Prod.ext
    · exact psi_phi m n M B B' hM hB hB' hc w.1
    · exact psi_phi m n M B B' hM hB hB' hc w.2
  have hΦΨ : ∀ v, Φ (Ψ v) = v := fun v => by
    have e1 := phi_psi m n M B B' hM hB hB' (v.1.1, v.2.1)
    have e2 := phi_psi m n M B B' hM hB hB' (v.1.2, v.2.2)
    calc Φ (Ψ v)
        = (((phi m n M (psi m n M B B' (v.1.1, v.2.1))).1, (phi m n M (psi m n M B B' (v.1.2, v.2.2))).1),
            ((phi m n M (psi m n M B B' (v.1.1, v.2.1))).2, (phi m n M (psi m n M B B' (v.1.2, v.2.2))).2)) := rfl
      _ = (((v.1.1, v.2.1).1, (v.1.2, v.2.2).1), ((v.1.1, v.2.1).2, (v.1.2, v.2.2).2)) := by rw [e1, e2]
      _ = v := rfl
  let F : (Zp m × Zp m) × (Zp n × Zp n) → Int := fun v =>
    (Z).mul (ind m (nf v.1.1.val v.1.2.val)) (ind n (nf v.2.1.val v.2.2.val))
  have pt : ∀ w : Zp M × Zp M, ind M (nf w.1.val w.2.val) = F (Φ w) := fun w => by
    show ind M (nf w.1.val w.2.val)
      = (Z).mul (ind m (nf (md m w.1.val) (md m w.2.val))) (ind n (nf (md n w.1.val) (md n w.2.val)))
    rw [ind_split m n M hM hc]
    unfold ind
    rw [← md_nf m, ← md_nf n]
  have hre := Reindex2.reindex2 Z
    (pairs (CMInert.allZ M (M + 1)) (CMInert.allZ M (M + 1)))
    (pairs (pairs (CMInert.allZ m (m + 1)) (CMInert.allZ m (m + 1))) (pairs (CMInert.allZ n (n + 1)) (CMInert.allZ n (n + 1))))
    (complete_pairs _ _ (complete_Z M) (complete_Z M))
    (complete_pairs _ _ (complete_pairs _ _ (complete_Z m) (complete_Z m)) (complete_pairs _ _ (complete_Z n) (complete_Z n)))
    Φ Ψ hΨΦ hΦΨ F
  unfold C
  rw [sumK_ext Z _ _ pt, hre, sumK_pairs, sumK_mul]
  exact sumK_ext Z _ _ (fun (a : Zp m × Zp m) => (mul_sumK Z (ind m (nf a.1.val a.2.val)) (fun (w : Zp n × Zp n) => ind n (nf w.1.val w.2.val)) _).symm) _

end CMult

#print axioms CMult.complete_pairs
#print axioms CMult.nf
#print axioms CMult.cong_add
#print axioms CMult.cong_mul
#print axioms CMult.md_nf
#print axioms CMult.ind
#print axioms CMult.ind_split
#print axioms CMult.C
#print axioms CMult.complete_Z
#print axioms CMult.c_mult
