/-
  lib/acc/AccDomTop.lean — T46 shared library, P vs NP cell 5' (round 748). **Top-degree partners on a domain, counted
  inside the largest gate.** For an XOR of count gates computing the second count bit on a domain A (DomC), a gate g0
  whose set S0 lies in A, with a nonzero top coefficient and the other conditions of AccTopPartners, has q distinct
  partners each with at least k + 3 wires inside S0 (top_partnersA). For MOD_6 gates with pairwise different sets,
  g0 non-affine of maximal size m >= 9 among non-affine gates: some d >= m - 3 has (m / 3) * d <= the number of wires
  of all gates inside S0 (top_boundA). These wires disappear when the inputs of S0 are set to 0 (peeling).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDomPair
namespace LibAccDomTop
set_option autoImplicit false
open LibAccDep2Sep (gsum)
open LibAccSubXor (sub cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd)
open LibAccMod3Gates (sz)
open LibAccDegCancel (allB allB_mem)
open LibAccSelSum (sub_eq len_le_sz inj_sum)
open LibAccChunk (rm rm_mem rm_nd rm_len rm_cover)
open LibAccOneFacet (exB exB_t exB_f)
open LibAccTopPartners (allB_of fnd fnd_spec)
open LibAccSubPeriod (Fm affine window)
open LibAccAffPair (elems elems_lt elems_nd elems_in elems_all elems_len)
open LibAccB2Wires43 (nonaff_of le3_of)
open LibAccDomCancel (DomC partnerA)

theorem sz_and (P Q : Nat → Bool) : ∀ n, sz (fun j => P j && Q j) n = cntS P Q n
  | 0 => rfl
  | n + 1 => by
    show sz (fun j => P j && Q j) n + cond ((P n && Q n) && true) 1 0 = cntS P Q n + cond (P n && Q n) 1 0
    rw [sz_and P Q n, Bool.and_true]

theorem exB_ofA (p : Nat → Bool) (r g : Nat) (hg : g < r) (hp : p g = true) : exB p r = true := by
  cases e : exB p r
  · rw [exB_f p r e g hg] at hp; exact Bool.noConfusion hp
  · rfl

/-- **Top-degree partners on a domain, counted by their wires inside the set of g0.** -/
theorem top_partnersA (n r k t q : Nat) (A : Nat → Bool) (S F : Nat → Nat → Bool) (hC : DomC n r A S F)
    (g0 : Nat) (hg0 : g0 < r) (hco : sub (k + 3) (F g0) = true)
    (E : List Nat) (hnd : nd E = true) (hm : ∀ j, memB E j = true → j < n)
    (hEA : allB E A = true) (hEin : allB E (S g0) = true) (hEall : ∀ j, j < n → S g0 j = true → memB E j = true)
    (hlen : E.length = k + 3 + t) (hq : q * t ≤ k + 3 + t)
    (hmax : ∀ g, g < r → sub (k + 3) (F g) = true → sz (S g) n ≤ k + 3 + t)
    (hdist : ∀ g, g < r → g ≠ g0 → ∃ j, j < n ∧ S g j ≠ S g0 j) :
    q * (k + 3) ≤ gsum (fun g => cntS (S g0) (S g) n) r := by
  let L : Nat → List Nat := fun i => rm E (i * t) t
  have Lnd : ∀ i, nd (L i) = true := fun i => rm_nd E (i * t) t hnd
  have Lm : ∀ i j, memB (L i) j = true → j < n := fun i j h => hm j (rm_mem j E (i * t) t h)
  have Llen : ∀ i, i < q → (L i).length = k + 3 := by
    intro i hi
    have pre : i * t + t ≤ E.length := by
      rw [hlen, ← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right t hi) hq
    have e := rm_len E (i * t) t pre
    rw [hlen] at e
    exact LibInt.nadd_right_cancel t e
  have Lin : ∀ i, allB (L i) (S g0) = true := fun i =>
    allB_of (S g0) (L i) (fun j hj => allB_mem (S g0) E hEin j (rm_mem j E (i * t) t hj))
  have LA : ∀ i, allB (L i) A = true := fun i =>
    allB_of A (L i) (fun j hj => allB_mem A E hEA j (rm_mem j E (i * t) t hj))
  let p : Nat → Nat → Bool := fun i g => (!Nat.beq g g0) && allB (L i) (S g) && sub (k + 3) (F g)
  have ex : ∀ i, i < q → exB (p i) r = true := by
    intro i hi
    obtain ⟨g, hg, hne, hin, hc⟩ := partnerA n r k A S F hC (L i) (Lnd i) (Lm i) (LA i) (Llen i hi) g0 hg0 (Lin i) hco
    refine exB_ofA (p i) r g hg ?_
    show ((!Nat.beq g g0) && allB (L i) (S g) && sub (k + 3) (F g)) = true
    rw [LibAccMod2Affine.beq_ne hne, hin, hc]; rfl
  let G : Nat → Nat := fun i => fnd (p i) r
  have Gs : ∀ i, i < q → G i < r ∧ p i (G i) = true := fun i hi => fnd_spec (p i) r (ex i hi)
  have pparts : ∀ i, i < q → G i ≠ g0 ∧ allB (L i) (S (G i)) = true ∧ sub (k + 3) (F (G i)) = true := by
    intro i hi
    have h := (Gs i hi).2
    have h' : ((!Nat.beq (G i) g0) && allB (L i) (S (G i)) && sub (k + 3) (F (G i))) = true := h
    cases a : Nat.beq (G i) g0
    · cases b : allB (L i) (S (G i))
      · rw [a, b] at h'; exact Bool.noConfusion h'
      · cases c : sub (k + 3) (F (G i))
        · rw [a, b, c] at h'; exact Bool.noConfusion h'
        · exact ⟨fun e => by rw [e, LibMod.beq_self] at a; exact Bool.noConfusion a, rfl, rfl⟩
    · rw [a] at h'; exact Bool.noConfusion h'
  -- partners of two different chunks differ
  have dif : ∀ i j, i < j → j < q → G i ≠ G j := by
    intro i j hij hj e
    have hi : i < q := Nat.lt_trans hij hj
    have Pi := pparts i hi
    have Pj := pparts j hj
    have cov : ∀ y, y < n → S g0 y = true → S (G i) y = true := by
      intro y _ hy
      have c := rm_cover y E (i * t) t (j * t) t (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right t hij)
        (hEall y (by assumption) hy)
      cases a : memB (rm E (i * t) t) y
      · rw [a, Bool.false_or] at c
        have Pj2 := Pj.2.1
        rw [← e] at Pj2
        exact allB_mem (S (G i)) (L j) Pj2 y c
      · exact allB_mem (S (G i)) (L i) Pi.2.1 y a
    have szle : sz (S (G i)) n ≤ sz (S g0) n := by
      have a := hmax (G i) (Gs i hi).1 Pi.2.2
      have b : k + 3 + t ≤ sz (S g0) n := by
        rw [← hlen]; exact len_le_sz (S g0) n E hnd hm hEin
      exact Nat.le_trans a b
    have eq := sub_eq (S g0) (S (G i)) n cov szle
    obtain ⟨jj, hjj, hne⟩ := hdist (G i) (Gs i hi).1 Pi.1
    exact hne (eq jj hjj).symm
  refine inj_sum r (k + 3) G q (fun g => cntS (S g0) (S g) n) (fun i hi => (Gs i hi).1) ?_ ?_
  · intro i j hi hj e
    cases Nat.lt_or_ge i j with
    | inl l => exact absurd e (dif i j l hj)
    | inr g =>
      cases Nat.lt_or_ge j i with
      | inl l2 => exact absurd e.symm (dif j i l2 hi)
      | inr g2 => exact Nat.le_antisymm g2 g
  · intro i hi
    have P := pparts i hi
    rw [← Llen i hi, ← sz_and]
    exact len_le_sz (fun j => S g0 j && S (G i) j) n (L i) (Lnd i) (Lm i)
      (allB_of _ (L i) (fun j hj => by
        show (S g0 j && S (G i) j) = true
        rw [allB_mem (S g0) (L i) (Lin i) j hj, allB_mem (S (G i)) (L i) P.2.1 j hj]; rfl))

/-- **The top-degree bound on a domain, counted inside the largest gate.** -/
theorem top_boundA (n r m g0 : Nat) (A : Nat → Bool) (S : Nat → Nat → Bool) (fm : Nat → Nat)
    (hC : DomC n r A S (fun g => Fm (fm g)))
    (hfm : ∀ g, g < r → fm g < 64)
    (hsz : ∀ g, g < r → affine (fm g) = false → sz (S g) n ≤ m)
    (hdist : ∀ g g', g < r → g' < r → g ≠ g' → ∃ j, j < n ∧ S g j ≠ S g' j)
    (hg0 : g0 < r) (ha0 : affine (fm g0) = false) (hm0 : sz (S g0) n = m) (h9 : 9 ≤ m)
    (hS0A : ∀ j, j < n → S g0 j = true → A j = true) :
    ∃ d, m ≤ d + 3 ∧ LibMod.dv 3 m * d ≤ gsum (fun g => cntS (S g0) (S g) n) r := by
  obtain ⟨d, hd1, hd2, hco⟩ := window (fm g0) (hfm g0 hg0) ha0 m h9
  have d3 : 3 ≤ d := Nat.le_trans (by decide : 3 ≤ 6)
    (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_trans h9 hd1))))
  obtain ⟨k, hk⟩ := Nat.le.dest d3
  have dk : d = k + 3 := by rw [← hk, Nat.add_comm]
  obtain ⟨t, ht⟩ := Nat.le.dest hd2
  rw [dk] at hco ht hd1
  let E := elems (S g0) n
  have Elen : E.length = k + 3 + t := by rw [elems_len, hm0, ← ht]
  have hmax : ∀ g, g < r → sub (k + 3) (Fm (fm g)) = true → sz (S g) n ≤ k + 3 + t := fun g hg h => by
    rw [ht]; exact hsz g hg (nonaff_of (fm g) (k + 1) h)
  have hd' : ∀ g, g < r → g ≠ g0 → ∃ j, j < n ∧ S g j ≠ S g0 j := fun g hg hne => hdist g g0 hg hg0 hne
  have hEA : allB E A = true :=
    allB_of A E (fun j hj => hS0A j (elems_lt _ n j hj) (elems_in _ n j hj))
  have TP := fun q hq => top_partnersA n r k t q A S (fun g => Fm (fm g)) hC g0 hg0 hco E (elems_nd _ n)
    (elems_lt _ n) hEA (allB_of _ E (elems_in _ n)) (elems_all _ n) Elen hq hmax hd'
  cases t with
  | zero =>
    exfalso
    have c := TP (gsum (fun g => cntS (S g0) (S g) n) r + 1) (by rw [Nat.mul_zero]; exact Nat.zero_le _)
    have c2 : gsum (fun g => cntS (S g0) (S g) n) r + 1 ≤ (gsum (fun g => cntS (S g0) (S g) n) r + 1) * (k + 3) := by
      rw [Nat.mul_succ]; exact Nat.le_add_left _ _
    exact Nat.not_succ_le_self _ (Nat.le_trans c2 c)
  | succ t =>
    have t3 : t + 1 ≤ 3 := le3_of (k + 3) (t + 1) (by rw [ht]; exact hd1)
    have q3 : LibMod.dv 3 m * 3 ≤ m := by
      have s := LibMod.spec 3 m
      rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq s.symm)
    have hq : LibMod.dv 3 m * (t + 1) ≤ k + 3 + (t + 1) := by
      rw [ht]; exact Nat.le_trans (Nat.mul_le_mul_left _ t3) q3
    exact ⟨k + 3, hd1, TP (LibMod.dv 3 m) hq⟩

end LibAccDomTop

#print axioms LibAccDomTop.sz_and
#print axioms LibAccDomTop.exB_ofA
#print axioms LibAccDomTop.top_partnersA
#print axioms LibAccDomTop.top_boundA
