/-
  lib/acc/AccTopPartners.lean — T46 shared library, P vs NP cell 5' (round 740). **The top-degree coefficient of a
  gate forces many large partner gates.** In an XOR of count gates computing the second count bit, let gate g0 have
  set S0 listed by a duplicate-free list E of length k + 3 + t, with nonzero degree-(k+3) coefficient. Suppose every
  gate with nonzero degree-(k+3) coefficient has at most |E| inputs and no other gate has the same set as g0. Cutting
  E into q chunks of t consecutive entries (q t <= |E|), each remainder needs a partner gate (AccDegPartner), the
  partners of different chunks are different gates (rm_cover, sub_eq), and each has at least k + 3 inputs: so the
  circuit has at least q (k + 3) wires (top_partners). The partner search is a bounded search (fnd), no choice.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccChunk
namespace LibAccTopPartners
set_option autoImplicit false
open LibAccDep2Sep (gsum)
open LibAccSubXor (sub cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd)
open LibAccMod3Gates (sz)
open LibAccDegCancel (allB allB_mem)
open LibAccDegPartner (partner)
open LibAccSelSum (sub_eq len_le_sz inj_sum)
open LibAccChunk (rm rm_mem rm_nd rm_len rm_cover)
open LibAccOneFacet (exB exB_t exB_f)

theorem allB_of (P : Nat → Bool) : ∀ L : List Nat, (∀ j, memB L j = true → P j = true) → allB L P = true
  | [], _ => rfl
  | i :: R, h => by
    show (P i && allB R P) = true
    rw [h i (by show (Nat.beq i i || memB R i) = true; rw [LibMod.beq_self]; rfl),
      allB_of P R (fun j hj => h j (by show (Nat.beq j i || memB R j) = true; rw [hj, Bool.or_true]))]
    rfl

/-- The first index below r satisfying p (r if none). -/
def fnd (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | r + 1 => cond (exB p r) (fnd p r) r

theorem fnd_spec (p : Nat → Bool) : ∀ r, exB p r = true → fnd p r < r ∧ p (fnd p r) = true
  | 0, h => Bool.noConfusion h
  | r + 1, h => by
    show cond (exB p r) (fnd p r) r < r + 1 ∧ p (cond (exB p r) (fnd p r) r) = true
    cases e : exB p r
    · have h' : (exB p r || p r) = true := h
      rw [e, Bool.false_or] at h'
      exact ⟨Nat.lt_succ_self r, h'⟩
    · have s := fnd_spec p r e
      exact ⟨Nat.lt_succ_of_lt s.1, s.2⟩

theorem exB_of (p : Nat → Bool) (r g : Nat) (hg : g < r) (hp : p g = true) : exB p r = true := by
  cases e : exB p r
  · rw [exB_f p r e g hg] at hp; exact Bool.noConfusion hp
  · rfl

/-- **Top-degree partners.** -/
theorem top_partners (n r k t q : Nat) (S F : Nat → Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => F g (cntS (S g) y n)) r y = b2f (cntB y n))
    (g0 : Nat) (hg0 : g0 < r) (hco : sub (k + 3) (F g0) = true)
    (E : List Nat) (hnd : nd E = true) (hm : ∀ j, memB E j = true → j < n)
    (hEin : allB E (S g0) = true) (hEall : ∀ j, j < n → S g0 j = true → memB E j = true)
    (hlen : E.length = k + 3 + t) (hq : q * t ≤ k + 3 + t)
    (hmax : ∀ g, g < r → sub (k + 3) (F g) = true → sz (S g) n ≤ k + 3 + t)
    (hdist : ∀ g, g < r → g ≠ g0 → ∃ j, j < n ∧ S g j ≠ S g0 j) :
    q * (k + 3) ≤ gsum (fun g => sz (S g) n) r := by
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
  let p : Nat → Nat → Bool := fun i g => (!Nat.beq g g0) && allB (L i) (S g) && sub (k + 3) (F g)
  have ex : ∀ i, i < q → exB (p i) r = true := by
    intro i hi
    obtain ⟨g, hg, hne, hin, hc⟩ := partner n r k S F hC (L i) (Lnd i) (Lm i) (Llen i hi) g0 hg0 (Lin i) hco
    refine exB_of (p i) r g hg ?_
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
  refine inj_sum r (k + 3) G q (fun g => sz (S g) n) (fun i hi => (Gs i hi).1) ?_ ?_
  · intro i j hi hj e
    cases Nat.lt_or_ge i j with
    | inl l => exact absurd e (dif i j l hj)
    | inr g =>
      cases Nat.lt_or_ge j i with
      | inl l2 => exact absurd e.symm (dif j i l2 hi)
      | inr g2 => exact Nat.le_antisymm g2 g
  · intro i hi
    have P := pparts i hi
    rw [← Llen i hi]
    exact len_le_sz (S (G i)) n (L i) (Lnd i) (Lm i) P.2.1

end LibAccTopPartners

#print axioms LibAccTopPartners.allB_of
#print axioms LibAccTopPartners.fnd
#print axioms LibAccTopPartners.fnd_spec
#print axioms LibAccTopPartners.exB_of
#print axioms LibAccTopPartners.top_partners
